/-
Copyright (c) 2026 Pierre Tholoniat. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Tholoniat
-/

module
-- upstream: candidate

public import CslibFrontier.MachineLearning.PACLearning.UniformConvergence
public import CslibFrontier.MachineLearning.PACLearning.VCUniformConvergence
public import CslibFrontier.Privacy.DifferentialPrivacy.ExponentialMechanism
public import CslibFrontier.Privacy.DifferentialPrivacy.Hamming

import CslibFrontier.Tactic.ENNRealToReal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Private PAC learning and the generic exponential-mechanism learner

This module formalizes information-theoretic private PAC learning ([Vadhan2016, §8.1, Definition
8.2, p. 67]) and the generic proper private learner via the exponential mechanism due to
Kasiviswanathan, Lee, Nissim, Raskhodnikova, and Smith ([Vadhan2016, §8.1, Theorem 8.3,
pp. 67–68]).

* **Private PAC learners (`IsPrivatePACLearner`):** a randomized learner
  `L : LabeledSample α β m → PMF (α → β)` is `(α_err, β_conf)`-accurate and `(ε_dp, δ_dp)`-private
  for a concept class `C` over a distribution family `𝒟` if:
  1. `L` is `(ε_dp, δ_dp)`-differentially private under `HammingAdjacent` over *all* pairs of
     neighboring labeled samples (even unrealizable or non-i.i.d. samples), and
  2. for every probability measure `D ∈ 𝒟`, the expected probability over `S ∼ D^m` and `h ∼ L S`
     that `error D h > optimalError D C + α_err` is at most `β_conf`.
* **Generic proper private learner (`privateERM`):** given a finite nonempty concept class
  `H : Finset (α → β)`, sample size `m`, and privacy budget `ε`, score each hypothesis `h ∈ H` by
  its negated empirical miscount `-empiricalMiscount h S` (`privateERMUtility`), which has
  `HammingAdjacent` sensitivity at most `1` (`pointwiseSensitivity_privateERMUtility`), and sample
  from `H` via `exponentialMechanism` at sensitivity `1` and budget `ε`. This always outputs a
  hypothesis in `H` (`privateERM_support_subset`) and achieves exact `(ε, 0)`-differential privacy
  (`differentiallyPrivate_privateERM`).
* **Agnostic and realizable sample complexity:** combining an internal exponential-mechanism utility
  bound on representative samples with finite-class uniform convergence
  (`measure_pi_not_isRepresentative_le_of_log_le`) yields `isPrivatePACLearner_privateERM_of_finite`
  with sample size `max (8 log (4 |H| / β) / α², 4 (log |H| + log (2 / β)) / (ε α))` over all
  distributions (and hence all realizable distributions, where `optimalError D H = 0`). On countable
  domains, VC uniform convergence
  (`measure_pi_not_isRepresentative_le_of_uniformConvergenceSampleSize_le`) gives
  `isPrivatePACLearner_privateERM_of_vcDim` (the `log |H|` bound in [Vadhan2016, §8.1, Theorem 8.3
  proof]), and on finite domains Sauer–Shelah (`ncard_le_add_one_pow_of_shatters`,
  `|H| ≤ (|α| + 1) ^ d`) eliminates `|H|` in favor of `d · log (|α| + 1)`
  (`isPrivatePACLearner_privateERM_of_fintype_vcDim`).

### Source-correspondence notes ([Vadhan2016, §8.1, Definitions 8.1–8.2 & Theorem 8.3])

* **Hypothesis error vs. challenge-point prediction:** Definitions 8.1 and 8.2 ask that the learned
  hypothesis predict a fresh sample `x_{n+1} ∼ D` correctly (`h(x_{n+1}) = c(x_{n+1})`) with high
  probability. `IsPrivatePACLearner` instead bounds the expected probability (over `S ∼ D^m` and
  `h ∼ L S`) that `error D h > optimalError D C + α_err` (matching Theorem 8.3's proof).
* **Fixed parameters vs. asymptotic families:** Definition 8.2 is stated for a concept-class family
  `C = (C_d)` with sample complexity `n = poly(d)`, constant `ε`, and `δ` negligible in `n` and `d`.
  `IsPrivatePACLearner` describes a single learner at fixed `(m, α_err, β_conf, ε_dp, δ_dp)`.
* **Agnostic vs. realizable:** The learner theorems quantify over `𝒟 = Set.univ`, strictly
  strengthening Vadhan's realizable setting (`optimalError D H = 0`).
* **Shattering bound vs. PAC-learnability equivalence:** Theorem 8.3 assumes "`C` is (non-privately)
  PAC-learnable (equivalently, `VC(C) ≤ poly(d)`)" and concludes asymptotic sample complexity
  `O(log |C|) ≤ O(d · VC(C)) = poly(d)`. Here we start directly from a finite shattering bound
  `∀ W : Finset α, SetShatters H ↑W → W.card ≤ d` and give explicit non-asymptotic sample bounds,
  without formalizing the non-private equivalence `PAC-learnable ↔ VC(C) ≤ poly(d)` or the
  asymptotic `poly(d)` corollary.
* **Properness:** `IsPrivatePACLearner` bundles differential privacy and accuracy; properness of
  `privateERM` (`support ⊆ H`) is proved separately in `privateERM_support_subset`.
* **Exponential-mechanism normalization and semantic model:** `exponentialMechanism` divides the
  exponent by `2 * Δ = 2` (Dwork–Roth normalization), giving exact `(ε, 0)`-DP at parameter `ε`
  rather than Vadhan's `2ε`-DP (accounting for the factor `4` in `hm_dp`). Learners are modelled as
  semantic Markov kernels `LabeledSample α β m → PMF (α → β)` on a nonempty finite class `H` under
  `HammingAdjacent`; computational efficiency and exact sampling cost are not modelled.

## Main definitions

* `Cslib.Privacy.IsPrivatePACLearner`: `(α, β)`-accurate, `(ε, δ)`-differentially private PAC
  learner predicate ([Vadhan2016, §8.1, Definition 8.2]).
* `Cslib.Privacy.privateERMUtility`: negated empirical miscount utility score.
* `Cslib.Privacy.privateERM`: generic proper private learner via `exponentialMechanism`.

## Main results

* `Cslib.Privacy.pointwiseSensitivity_privateERMUtility`: `HammingAdjacent` sensitivity `1` of
  `privateERMUtility`.
* `Cslib.Privacy.privateERM_support_subset`: `privateERM` is a proper learner (`support ⊆ H`).
* `Cslib.Privacy.differentiallyPrivate_privateERM`: `(ε, 0)`-differential privacy of `privateERM`.
* `Cslib.Privacy.isPrivatePACLearner_privateERM_of_finite`: agnostic private PAC learning of finite
  classes on arbitrary measurable spaces.
* `Cslib.Privacy.isPrivatePACLearner_privateERM_of_vcDim`: VC-dimension uniform-convergence rate
  with `log |H|` privacy term ([Vadhan2016, §8.1, Theorem 8.3]).
* `Cslib.Privacy.isPrivatePACLearner_privateERM_of_fintype_vcDim`: finite-domain VC-dimension rate
  with `d · log (|α| + 1)` privacy term ([Vadhan2016, §8.1, Theorem 8.3]).

## References

* [S. Vadhan, *The Complexity of Differential Privacy*][Vadhan2016], §8.1 Definition 8.2 and
  Theorem 8.3 (printed pp. 67–68 / PDF pp. 68–69 of the August 9, 2016 tutorial manuscript).
-/

open MeasureTheory Set
open Cslib.MachineLearning.PACLearning
open scoped ENNReal

public section

namespace Cslib.Privacy

/-- A randomized learner `L : LabeledSample α β m → PMF (α → β)` is an `(α_err, β_conf)`-accurate,
`(ε_dp, δ_dp)`-differentially private PAC learner for concept class `C` over distribution family
`𝒟` ([Vadhan2016, §8.1, Definition 8.2, p. 67], semantic / information-theoretic model):
1. `L` is `(ε_dp, δ_dp)`-differentially private under `HammingAdjacent` over all pairs of
   neighboring labeled samples;
2. for every probability measure `D ∈ 𝒟`, the conditional excess-error probability
   `S ↦ (L S).toOuterMeasure {h | optimalError D C + α_err < error D h}` is `AEMeasurable` under
   `D^m` and has expectation at most `β_conf`.

Deviations from [Vadhan2016, §8.1, Definitions 8.1–8.2]:
* Rather than asking that the learned hypothesis predict a single fresh point `x_{n+1} ∼ D`
  correctly (`h(x_{n+1}) = c(x_{n+1})`) with high probability, this predicate bounds the expected
  probability that `error D h > optimalError D C + α_err` (matching Theorem 8.3's proof).
* Rather than an asymptotic concept-class family `C = (C_d)` with sample complexity `n = poly(d)`,
  constant `ε`, and `δ` negligible in `n` and `d`, this predicate describes a single learner at
  fixed parameters `(m, α_err, β_conf, ε_dp, δ_dp)`.
* Properness (`(L S).support ⊆ C`) is not bundled here (for `privateERM`, see
  `privateERM_support_subset`), and computational efficiency / sampling cost are not modelled.
* Unlike `IsRPACLearnerFor`, which averages over random seeds the probability of a bad sample,
  `IsPrivatePACLearner` averages over samples the probability of a bad output hypothesis.

As with `DifferentiallyPrivate`, non-vacuity requires `0 < α_err < 1`, `0 < β_conf < 1`,
`0 ≤ ε_dp`, and `δ_dp < 1`. -/
@[expose] def IsPrivatePACLearner {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {m : ℕ} (L : LabeledSample α β m → PMF (α → β))
    (C : ConceptClass α β) (𝒟 : Set (Measure (α × β)))
    (α_err β_conf ε_dp : ℝ) (δ_dp : ℝ≥0∞) : Prop :=
  DifferentiallyPrivate HammingAdjacent L ε_dp δ_dp ∧
    ∀ (D : Measure (α × β)) [IsProbabilityMeasure D], D ∈ 𝒟 →
      AEMeasurable
        (fun S => (L S).toOuterMeasure
          {h | optimalError D C + ENNReal.ofReal α_err < error D h})
        (Measure.pi fun _ : Fin m => D) ∧
      ∫⁻ S, (L S).toOuterMeasure
          {h | optimalError D C + ENNReal.ofReal α_err < error D h}
        ∂(Measure.pi fun _ : Fin m => D) ≤ ENNReal.ofReal β_conf

/-- Negated empirical miscount utility score `-empiricalMiscount h S` for the exponential-mechanism
private learner ([Vadhan2016, §8.1, Theorem 8.3 proof, p. 67]). -/
noncomputable def privateERMUtility {α β : Type*} [DecidableEq β] {m : ℕ}
    (S : LabeledSample α β m) (h : α → β) : ℝ :=
  -(empiricalMiscount h S : ℝ)

/-- Specification equation for `privateERMUtility`. -/
theorem privateERMUtility_apply {α β : Type*} [DecidableEq β] {m : ℕ}
    (S : LabeledSample α β m) (h : α → β) :
    privateERMUtility S h = -(empiricalMiscount h S : ℝ) := by
  rfl

private theorem empiricalMiscount_eq_sum_ite {α β : Type*} [DecidableEq β] {m : ℕ}
    (h : α → β) (S : LabeledSample α β m) :
    (empiricalMiscount h S : ℝ) = ∑ j : Fin m, if h (S j).1 ≠ (S j).2 then (1 : ℝ) else 0 := by
  rw [empiricalMiscount, ← Finset.sum_boole]

/-- Changing at most one labeled example changes `privateERMUtility` by at most `1`. -/
theorem pointwiseSensitivity_privateERMUtility {α β : Type*} [DecidableEq β] {m : ℕ} :
    PointwiseSensitivity HammingAdjacent (privateERMUtility (α := α) (β := β) (m := m)) 1 := by
  intro S₁ S₂ hS h
  rw [privateERMUtility_apply, privateERMUtility_apply, neg_sub_neg, abs_sub_comm]
  by_cases heq : S₁ = S₂
  · subst heq; simp
  obtain ⟨i, hi⟩ := Function.ne_iff.mp heq
  rw [empiricalMiscount_eq_sum_ite h S₁, empiricalMiscount_eq_sum_ite h S₂,
    ← Finset.sum_sub_distrib, Finset.sum_eq_single i]
  · split_ifs <;> norm_num
  · intro j _ hj
    rw [hS.eq_of_ne hi hj, sub_self]
  · simp

/-- **Generic proper private learner via the exponential mechanism** ([Vadhan2016, §8.1,
Theorem 8.3, pp. 67–68]): given a finite nonempty concept class `H : Finset (α → β)`, sample size
`m`, and privacy budget `ε`, samples `h ∈ H` with probability proportional to
`exp (-ε · empiricalMiscount h S / 2)`, matching `exponentialMechanism` at sensitivity `Δ = 1`. -/
noncomputable def privateERM {α β : Type*} [DecidableEq β]
    (H : Finset (α → β)) (hH : H.Nonempty) (m : ℕ) (ε : ℝ)
    (S : LabeledSample α β m) : PMF (α → β) :=
  haveI : Nonempty H := hH.to_subtype
  (exponentialMechanism (fun S (h : H) => privateERMUtility S h.val) 1 ε S).map Subtype.val

/-- Specification equation for `privateERM` in terms of `exponentialMechanism`. -/
theorem privateERM_eq_map_exponentialMechanism {α β : Type*} [DecidableEq β]
    (H : Finset (α → β)) (hH : H.Nonempty) (m : ℕ) (ε : ℝ) (S : LabeledSample α β m) :
    haveI : Nonempty H := hH.to_subtype
    privateERM H hH m ε S =
      (exponentialMechanism (fun S (h : H) => privateERMUtility S h.val) 1 ε S).map
        Subtype.val := by
  rfl

/-- `privateERM` is a proper learner: every hypothesis in its support belongs to `H`. -/
theorem privateERM_support_subset {α β : Type*} [DecidableEq β]
    (H : Finset (α → β)) (hH : H.Nonempty) (m : ℕ) (ε : ℝ) (S : LabeledSample α β m) :
    (privateERM H hH m ε S).support ⊆ (H : Set (α → β)) := by
  intro h hh
  rw [privateERM_eq_map_exponentialMechanism, PMF.mem_support_map_iff] at hh
  obtain ⟨⟨h', hh'⟩, _, rfl⟩ := hh
  exact hh'

/-- **Pure differential privacy of `privateERM`** ([Vadhan2016, §8.1, Theorem 8.3, p. 67]): for
every `ε ≥ 0`, `privateERM H hH m ε` is `(ε, 0)`-differentially private under `HammingAdjacent`
across all worst-case neighboring labeled samples. -/
theorem differentiallyPrivate_privateERM {α β : Type*} [DecidableEq β]
    (H : Finset (α → β)) (hH : H.Nonempty) (m : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    DifferentiallyPrivate HammingAdjacent (privateERM H hH m ε) ε 0 := by
  have : Nonempty H := hH.to_subtype
  have hu : PointwiseSensitivity HammingAdjacent
      (fun (S : LabeledSample α β m) (h : H) => privateERMUtility S h.val) 1 :=
    fun _ _ hS h => pointwiseSensitivity_privateERMUtility hS h.val
  exact (differentiallyPrivate_exponentialMechanism one_pos hε hu).map Subtype.val

private theorem measurable_privateERMUtility {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [DecidableEq β] {m : ℕ} {h : α → β}
    (hmeas : MeasurableSet {p : α × β | h p.1 ≠ p.2}) :
    Measurable (fun S : LabeledSample α β m => privateERMUtility S h) := by
  have heq : (fun S : LabeledSample α β m => privateERMUtility S h) =
      fun S => -(∑ i : Fin m, if h (S i).1 ≠ (S i).2 then (1 : ℝ) else 0) := by
    ext S
    rw [privateERMUtility_apply, empiricalMiscount_eq_sum_ite]
  rw [heq]
  exact (Finset.measurable_sum Finset.univ fun i _ =>
    Measurable.ite (hmeas.preimage (measurable_pi_apply i))
      measurable_const measurable_const).neg

private theorem measurable_privateERM_toOuterMeasure {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [DecidableEq β] {H : Finset (α → β)} (hH : H.Nonempty)
    (m : ℕ) (ε : ℝ) (hmeas : ∀ h ∈ H, MeasurableSet {p : α × β | h p.1 ≠ p.2})
    (E : Set (α → β)) :
    Measurable (fun S : LabeledSample α β m => (privateERM H hH m ε S).toOuterMeasure E) := by
  have : Nonempty H := hH.to_subtype
  have hpoint (h : H) :
      Measurable (fun S : LabeledSample α β m =>
        exponentialMechanism (fun S (h : H) => privateERMUtility S h.val) 1 ε S h) := by
    have heq : (fun S : LabeledSample α β m =>
        exponentialMechanism (fun S (h : H) => privateERMUtility S h.val) 1 ε S h) =
        fun S => ENNReal.ofReal (Real.exp (ε * privateERMUtility S h.val / (2 * 1)) /
          ∑ h' : H, Real.exp (ε * privateERMUtility S h'.val / (2 * 1))) := by
      ext S
      exact exponentialMechanism_apply _ 1 ε S h
    rw [heq]
    have hw (h' : H) :
        Measurable (fun S : LabeledSample α β m =>
          Real.exp (ε * privateERMUtility S h'.val / (2 * 1))) :=
      Real.measurable_exp.comp
        (((measurable_privateERMUtility (hmeas h'.val h'.property)).const_mul ε).div_const _)
    exact ENNReal.measurable_ofReal.comp
      ((hw h).div (Finset.measurable_sum Finset.univ fun h' _ => hw h'))
  have hsum : (fun S : LabeledSample α β m => (privateERM H hH m ε S).toOuterMeasure E) =
      fun S => ∑ h : H,
        (Subtype.val ⁻¹' E).indicator
          (exponentialMechanism (fun S (h : H) => privateERMUtility S h.val) 1 ε S) h := by
    ext S
    rw [privateERM_eq_map_exponentialMechanism, PMF.toOuterMeasure_map_apply,
      PMF.toOuterMeasure_apply, tsum_fintype]
  rw [hsum]
  refine Finset.measurable_sum Finset.univ fun h _ => ?_
  by_cases hh : h.val ∈ E
  · simpa [Set.indicator_of_mem (show h ∈ Subtype.val ⁻¹' E from hh)] using hpoint h
  · simp [Set.indicator_of_notMem (show h ∉ Subtype.val ⁻¹' E from hh)]

/-- Conditional accuracy of `privateERM` on a representative sample: on any `α₁`-representative
sample `S` of size `m > 0` for `H` under `D`, whenever `2 (log |H| + log (1 / β_m)) ≤ ε α₂ m`,
`privateERM H hH m ε S` outputs a hypothesis with error exceeding `optimalError D H + 2 α₁ + α₂`
with probability at most `β_m`. -/
private theorem privateERM_toOuterMeasure_gt_error_le_of_isRepresentative
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] [DecidableEq β]
    (D : Measure (α × β)) [IsProbabilityMeasure D]
    {H : Finset (α → β)} (hH : H.Nonempty)
    {m : ℕ} (hm : 0 < m) {ε α₁ α₂ β_m : ℝ} (hε : 0 < ε) (hα₂ : 0 ≤ α₂) (hβ : 0 < β_m)
    {S : LabeledSample α β m} (hS : IsRepresentative D (H : Set (α → β)) α₁ S)
    (hbudget : 2 * (Real.log H.card + Real.log (1 / β_m)) ≤ ε * α₂ * m) :
    (privateERM H hH m ε S).toOuterMeasure
        {h | optimalError D (H : Set (α → β)) + ENNReal.ofReal (2 * α₁ + α₂) < error D h} ≤
      ENNReal.ofReal β_m := by
  have : Nonempty H := hH.to_subtype
  obtain ⟨hstar, hhstarH, hhstar_min⟩ := H.exists_min_image (error D) hH
  have hopt_eq : optimalError D (H : Set (α → β)) = error D hstar :=
    le_antisymm (iInf₂_le hstar hhstarH) (le_iInf₂ hhstar_min)
  have hfin (g : α → β) : error D g ≠ ⊤ := measure_ne_top D _
  have hα₁ : 0 ≤ α₁ := (abs_nonneg _).trans (hS hstar hhstarH)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hexp_bound := exponentialMechanism_toOuterMeasure_utility_le_opt_sub_log_card
    (u := fun (S : LabeledSample α β m) (h : H) => privateERMUtility S h.val)
    one_pos hε S (Real.log (1 / β_m))
  have hrhs : Real.exp (-Real.log (1 / β_m)) = β_m := by
    rw [Real.exp_neg, Real.exp_log (div_pos one_pos hβ), one_div, inv_inv]
  rw [privateERM_eq_map_exponentialMechanism, PMF.toOuterMeasure_map_apply]
  refine ((exponentialMechanism (fun S (h : H) => privateERMUtility S h.val) 1 ε S).toOuterMeasure
    |>.mono fun h hh => ?_).trans (hrhs ▸ hexp_bound)
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, hopt_eq] at hh ⊢
  have herr_lt : (error D hstar).toReal + (2 * α₁ + α₂) < (error D h.val).toReal := by
    have hfin_h : error D h.val ≠ ⊤ := hfin h.val
    have hfin_star : error D hstar ≠ ⊤ := hfin hstar
    have hnonneg : 0 ≤ 2 * α₁ + α₂ := by linarith
    ennreal_to_real at hh
    linarith
  have hrep_h := (abs_le.mp (hS h.val h.property)).1
  have hrep_star := (abs_le.mp (hS hstar hhstarH)).2
  have hgap_div :
      α₂ < (empiricalMiscount h.val S : ℝ) / m - (empiricalMiscount hstar S : ℝ) / m := by
    linarith
  have hgap : α₂ * m < (empiricalMiscount h.val S : ℝ) - (empiricalMiscount hstar S : ℝ) := by
    have := mul_lt_mul_of_pos_right hgap_div hm_pos
    rwa [sub_mul, div_mul_cancel₀ _ hm_pos.ne', div_mul_cancel₀ _ hm_pos.ne'] at this
  have hpen : 2 * 1 / ε * (Real.log (Fintype.card H : ℝ) + Real.log (1 / β_m)) ≤ α₂ * m := by
    rw [Fintype.card_coe]
    have h1 : 2 * (Real.log H.card + Real.log (1 / β_m)) / ε ≤ α₂ * m := by
      rw [div_le_iff₀ hε]
      linarith
    linarith [show 2 * 1 / ε * (Real.log H.card + Real.log (1 / β_m)) =
      2 * (Real.log H.card + Real.log (1 / β_m)) / ε by ring]
  have hopt_u : privateERMUtility S hstar ≤
      optUtility (fun (S : LabeledSample α β m) (h : H) => privateERMUtility S h.val) S :=
    le_optUtility (fun S (h : H) => privateERMUtility S h.val) S ⟨hstar, hhstarH⟩
  rw [privateERMUtility_apply] at hopt_u ⊢
  linarith

/-- Boundary helper: when `1 ≤ β_conf` or `1 ≤ α_err`, the expected failure probability of
`privateERM` is trivially at most `ENNReal.ofReal β_conf`. -/
private theorem lintegral_privateERM_error_le_of_one_le
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] [DecidableEq β]
    (D : Measure (α × β)) [IsProbabilityMeasure D]
    {H : Finset (α → β)} (hH : H.Nonempty) {m : ℕ} {ε α_err β_conf : ℝ}
    (h : 1 ≤ β_conf ∨ 1 ≤ α_err) :
    ∫⁻ S, (privateERM H hH m ε S).toOuterMeasure
        {h | optimalError D (H : Set (α → β)) + ENNReal.ofReal α_err < error D h}
      ∂(Measure.pi fun _ : Fin m => D) ≤ ENNReal.ofReal β_conf := by
  rcases h with hβ1 | hα1
  · calc ∫⁻ S, (privateERM H hH m ε S).toOuterMeasure
            {h | optimalError D (H : Set (α → β)) + ENNReal.ofReal α_err < error D h}
          ∂(Measure.pi fun _ : Fin m => D)
        ≤ ∫⁻ _S, (1 : ℝ≥0∞) ∂(Measure.pi fun _ : Fin m => D) :=
          lintegral_mono fun S => Probability.PMF.toOuterMeasure_le_one _ _
      _ = 1 := by simp
      _ ≤ ENNReal.ofReal β_conf := ENNReal.one_le_ofReal.mpr hβ1
  · have hempty :
        {h : α → β | optimalError D (H : Set (α → β)) + ENNReal.ofReal α_err < error D h} = ∅ := by
      ext h
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      exact (prob_le_one (μ := D)).trans
        ((ENNReal.one_le_ofReal.mpr hα1).trans le_add_self)
    simp [hempty]

/-- Shared expectation bound combining any `α_err / 4`-representativeness tail bound `≤ β_conf / 2`
with the exponential-mechanism budget `4 (log |H| + log (2 / β_conf)) ≤ ε α_err m`. -/
private theorem lintegral_privateERM_error_le_of_representative_bound
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] [DecidableEq β]
    (D : Measure (α × β)) [IsProbabilityMeasure D]
    {H : Finset (α → β)} (hH : H.Nonempty)
    {m : ℕ} (hm : 0 < m) {ε α_err β_conf : ℝ} (hα : 0 < α_err) (hβ : 0 < β_conf) (hε : 0 < ε)
    (huc : Measure.pi (fun _ : Fin m => D)
      {S | ¬ IsRepresentative D (H : Set (α → β)) (α_err / 4) S} ≤ ENNReal.ofReal (β_conf / 2))
    (hm_dp : 4 * (Real.log H.card + Real.log (2 / β_conf)) ≤ ε * α_err * m) :
    ∫⁻ S, (privateERM H hH m ε S).toOuterMeasure
        {h | optimalError D (H : Set (α → β)) + ENNReal.ofReal α_err < error D h}
      ∂(Measure.pi fun _ : Fin m => D) ≤ ENNReal.ofReal β_conf := by
  set μ := Measure.pi fun _ : Fin m => D
  set Bad : Set (LabeledSample α β m) := {S | ¬ IsRepresentative D (H : Set (α → β)) (α_err / 4) S}
  have hpt : ∀ S, (privateERM H hH m ε S).toOuterMeasure
        {h | optimalError D (H : Set (α → β)) + ENNReal.ofReal α_err < error D h} ≤
      (toMeasurable μ Bad).indicator (1 : LabeledSample α β m → ℝ≥0∞) S +
        ENNReal.ofReal (β_conf / 2) := by
    intro S
    by_cases hS : IsRepresentative D (H : Set (α → β)) (α_err / 4) S
    · have hcond := privateERM_toOuterMeasure_gt_error_le_of_isRepresentative D hH hm hε
        (α₁ := α_err / 4) (α₂ := α_err / 2) (β_m := β_conf / 2)
        (by positivity) (by positivity) hS (by
          rw [show (1 : ℝ) / (β_conf / 2) = 2 / β_conf by field_simp [hβ.ne']]
          linarith)
      rw [show 2 * (α_err / 4) + α_err / 2 = α_err by ring] at hcond
      exact hcond.trans le_add_self
    · have hmem : S ∈ toMeasurable μ Bad := subset_toMeasurable μ Bad hS
      rw [Set.indicator_of_mem hmem, Pi.one_apply]
      exact (Probability.PMF.toOuterMeasure_le_one _ _).trans le_self_add
  calc ∫⁻ S, (privateERM H hH m ε S).toOuterMeasure
          {h | optimalError D (H : Set (α → β)) + ENNReal.ofReal α_err < error D h} ∂μ
      ≤ ∫⁻ S, ((toMeasurable μ Bad).indicator (1 : LabeledSample α β m → ℝ≥0∞) S +
          ENNReal.ofReal (β_conf / 2)) ∂μ := lintegral_mono hpt
    _ = ∫⁻ S, (toMeasurable μ Bad).indicator (1 : LabeledSample α β m → ℝ≥0∞) S ∂μ +
          ∫⁻ _S, ENNReal.ofReal (β_conf / 2) ∂μ := lintegral_add_right _ measurable_const
    _ = μ (toMeasurable μ Bad) + ENNReal.ofReal (β_conf / 2) := by
        rw [lintegral_indicator_one (measurableSet_toMeasurable μ Bad), lintegral_const,
          measure_univ, mul_one]
    _ = μ Bad + ENNReal.ofReal (β_conf / 2) := by rw [measure_toMeasurable]
    _ ≤ ENNReal.ofReal (β_conf / 2) + ENNReal.ofReal (β_conf / 2) := add_le_add_left huc _
    _ = ENNReal.ofReal β_conf := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

/-- In the non-trivial confidence regime `0 < β_conf < 1`, the DP sample-size bound with `0 ≤ ε`
forces positive `m`, `α_err`, and `ε`. -/
private theorem pos_of_dp_budget {α β : Type*} {H : Finset (α → β)} (hH : H.Nonempty)
    {m : ℕ} {α_err β_conf ε : ℝ} (hβ : 0 < β_conf) (hβ1 : β_conf < 1) (hε : 0 ≤ ε)
    (hm_dp : 4 * (Real.log H.card + Real.log (2 / β_conf)) ≤ ε * α_err * m) :
    0 < m ∧ 0 < α_err ∧ 0 < ε := by
  have hlog2 : 0 < Real.log (2 / β_conf) := Real.log_pos (by rw [one_lt_div hβ]; linarith)
  have hlogH : 0 ≤ Real.log H.card := Real.log_nonneg (by exact_mod_cast hH.card_pos)
  have hprod : 0 < ε * α_err * m := by linarith
  have hm : 0 < m := by
    by_contra hm0
    rw [Nat.eq_zero_of_not_pos hm0, Nat.cast_zero, mul_zero] at hprod
    linarith
  have hε_pos : 0 < ε := lt_of_le_of_ne hε fun h0 => by
    rw [← h0, zero_mul, zero_mul] at hprod
    linarith
  have hα_pos : 0 < α_err := by
    by_contra hα
    push Not at hα
    have hle : ε * α_err * m ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hε hα) (Nat.cast_nonneg m)
    linarith
  exact ⟨hm, hα_pos, hε_pos⟩

/-- **Agnostic private PAC learning of finite classes**: on arbitrary measurable spaces `α`, `β`,
a finite nonempty class `H` with measurable misclassification sets is `(α_err, β_conf)`-accurate
and `(ε, 0)`-differentially privately learned over all distributions by `privateERM H hH m ε`
whenever `8 log (4 |H| / β_conf) ≤ α_err² m` and
`4 (log |H| + log (2 / β_conf)) ≤ ε α_err m`. Properness of `privateERM H hH m ε` (`support ⊆ H`)
is proved separately in `privateERM_support_subset`. -/
theorem isPrivatePACLearner_privateERM_of_finite
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] [DecidableEq β]
    {H : Finset (α → β)} (hH : H.Nonempty)
    (hmeas : ∀ h ∈ H, MeasurableSet {p : α × β | h p.1 ≠ p.2})
    {m : ℕ} {α_err β_conf ε : ℝ} (hβ : 0 < β_conf) (hε : 0 ≤ ε)
    (hm_uc : 8 * Real.log (4 * H.card / β_conf) ≤ α_err ^ 2 * m)
    (hm_dp : 4 * (Real.log H.card + Real.log (2 / β_conf)) ≤ ε * α_err * m) :
    IsPrivatePACLearner (privateERM H hH m ε) (H : Set (α → β)) Set.univ α_err β_conf ε 0 := by
  refine ⟨differentiallyPrivate_privateERM H hH m hε, fun D _ _ =>
    ⟨(measurable_privateERM_toOuterMeasure hH m ε hmeas _).aemeasurable, ?_⟩⟩
  by_cases htriv : 1 ≤ β_conf ∨ 1 ≤ α_err
  · exact lintegral_privateERM_error_le_of_one_le D hH htriv
  push Not at htriv
  obtain ⟨hβ1, _⟩ := htriv
  obtain ⟨hm, hα, hε_pos⟩ := pos_of_dp_budget hH hβ hβ1 hε hm_dp
  have huc := measure_pi_not_isRepresentative_le_of_log_le D hmeas
    (m := m) (ε := α_err / 4) (δ := β_conf / 2) (by positivity) (by positivity) (by
      rw [show 2 * (H.card : ℝ) / (β_conf / 2) = 4 * H.card / β_conf by
        field_simp [hβ.ne']; ring]
      linarith [show 2 * (m : ℝ) * (α_err / 4) ^ 2 = α_err ^ 2 * m / 8 by ring])
  exact lintegral_privateERM_error_le_of_representative_bound D hH hm hα hβ hε_pos huc hm_dp

/-- **Generic private PAC learner with VC uniform convergence** ([Vadhan2016, §8.1, Theorem 8.3,
pp. 67–68], `log |H|` bound): on a countable domain with measurable singletons, if every finite set
shattered by the finite nonempty binary concept class `H` has at most `d` points, then
`privateERM H hH m ε` is an `(α_err, β_conf)`-accurate, `(ε, 0)`-differentially private agnostic
PAC learner over all distributions once
`m ≥ uniformConvergenceSampleSize d (α_err / 4) (β_conf / 2)` and
`4 (log |H| + log (2 / β_conf)) ≤ ε α_err m`. Properness (`support ⊆ H`) is proved separately
in `privateERM_support_subset`.

Deviations from [Vadhan2016, §8.1, Theorem 8.3]: starts from a finite shattering bound rather than
non-private PAC-learnability (neither `PAC-learnable ↔ VC(C) ≤ poly(d)` nor the asymptotic `poly(d)`
corollary is formalized here), proves explicit non-asymptotic agnostic excess-error bounds in
`IsPrivatePACLearner` rather than single-point realizable prediction, and uses Dwork–Roth `2Δ`
exponential-mechanism normalization (`(ε, 0)`-DP rather than `2ε`-DP, yielding factor `4` in
`hm_dp`). -/
theorem isPrivatePACLearner_privateERM_of_vcDim
    {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] [Countable α]
    {H : Finset (α → Bool)} (hH : H.Nonempty) {d : ℕ}
    (hvc : ∀ W : Finset α, SetShatters (H : Set (α → Bool)) ↑W → W.card ≤ d)
    {m : ℕ} {α_err β_conf ε : ℝ} (hβ : 0 < β_conf) (hε : 0 ≤ ε)
    (hm_uc : uniformConvergenceSampleSize d (α_err / 4) (β_conf / 2) ≤ m)
    (hm_dp : 4 * (Real.log H.card + Real.log (2 / β_conf)) ≤ ε * α_err * m) :
    IsPrivatePACLearner (privateERM H hH m ε) (H : Set (α → Bool)) Set.univ α_err β_conf ε 0 := by
  refine ⟨differentiallyPrivate_privateERM H hH m hε, fun D _ _ =>
    ⟨(measurable_privateERM_toOuterMeasure hH m ε (fun _ _ => .of_discrete) _).aemeasurable, ?_⟩⟩
  by_cases htriv : 1 ≤ β_conf ∨ 1 ≤ α_err
  · exact lintegral_privateERM_error_le_of_one_le D hH htriv
  push Not at htriv
  obtain ⟨hβ1, hα1⟩ := htriv
  obtain ⟨hm, hα, hε_pos⟩ := pos_of_dp_budget hH hβ hβ1 hε hm_dp
  have huc := measure_pi_not_isRepresentative_le_of_uniformConvergenceSampleSize_le D hvc
    (m := m) (ε := α_err / 4) (δ := β_conf / 2) (by positivity) (by linarith) (by positivity) hm_uc
  exact lintegral_privateERM_error_le_of_representative_bound D hH hm hα hβ hε_pos huc hm_dp

/-- **Generic private PAC learner on finite domains** ([Vadhan2016, §8.1, Theorem 8.3, pp. 67–68],
Perles–Sauer–Shelah form): for any finite domain `α` with measurable singletons and any finite
nonempty binary concept class `H` whose shattered subsets have size at most `d`,
`privateERM H hH m ε` is an `(α_err, β_conf)`-accurate, `(ε, 0)`-differentially private agnostic
PAC learner over all distributions once
`m ≥ uniformConvergenceSampleSize d (α_err / 4) (β_conf / 2)` and
`4 (d log (|α| + 1) + log (2 / β_conf)) ≤ ε α_err m`. Properness (`support ⊆ H`) is proved
separately in `privateERM_support_subset`. In particular, for `α = Fin k → Bool` (`|α| = 2 ^ k`),
the sample complexity is `O(max((d k + log (1 / β)) / (ε α), (d log (1 / α) + log (1 / β)) / α²))`.

Deviations from [Vadhan2016, §8.1, Theorem 8.3]: starts from a finite shattering bound rather than
non-private PAC-learnability (neither `PAC-learnable ↔ VC(C) ≤ poly(d)` nor the asymptotic `poly(d)`
corollary is formalized here), uses `|H| ≤ (|α| + 1) ^ d` (`ncard_le_add_one_pow_of_shatters`),
proves explicit non-asymptotic agnostic excess-error bounds in `IsPrivatePACLearner` rather than
single-point realizable prediction, and uses Dwork–Roth `2Δ` exponential-mechanism normalization
(`(ε, 0)`-DP rather than `2ε`-DP, yielding factor `4` in `hm_dp`). -/
theorem isPrivatePACLearner_privateERM_of_fintype_vcDim
    {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {H : Finset (α → Bool)} (hH : H.Nonempty) {d : ℕ}
    (hvc : ∀ W : Finset α, SetShatters (H : Set (α → Bool)) ↑W → W.card ≤ d)
    {m : ℕ} {α_err β_conf ε : ℝ} (hβ : 0 < β_conf) (hε : 0 ≤ ε)
    (hm_uc : uniformConvergenceSampleSize d (α_err / 4) (β_conf / 2) ≤ m)
    (hm_dp : 4 * (d * Real.log (Fintype.card α + 1) + Real.log (2 / β_conf)) ≤ ε * α_err * m) :
    IsPrivatePACLearner (privateERM H hH m ε) (H : Set (α → Bool)) Set.univ α_err β_conf ε 0 := by
  have hcard_pos : (0 : ℝ) < H.card := by exact_mod_cast hH.card_pos
  have hlog_le : Real.log (H.card : ℝ) ≤ d * Real.log (Fintype.card α + 1) := by
    have hpow : (H.card : ℝ) ≤ ((Fintype.card α : ℝ) + 1) ^ d := by
      exact_mod_cast (Set.ncard_coe_finset H).symm.trans_le (ncard_le_add_one_pow_of_shatters hvc)
    calc Real.log (H.card : ℝ)
        ≤ Real.log (((Fintype.card α : ℝ) + 1) ^ d) := Real.log_le_log hcard_pos hpow
      _ = d * Real.log ((Fintype.card α : ℝ) + 1) := Real.log_pow _ _
  exact isPrivatePACLearner_privateERM_of_vcDim hH hvc hβ hε hm_uc (by linarith)

end Cslib.Privacy
