/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.MachineLearning.PACLearning.Realizable
public import CslibFrontier.MachineLearning.PACLearning.SRM
public import CslibFrontier.MachineLearning.PACLearning.UniformConvergenceProperty
public import Cslib.MachineLearning.PACLearning.VCDimension
import CslibFrontier.MachineLearning.PACLearning.AgnosticVC
import CslibFrontier.MachineLearning.PACLearning.FundamentalTheorem
import CslibFrontier.MachineLearning.PACLearning.VCDimension
import CslibFrontier.MachineLearning.PACLearning.VCLowerBound
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.LinarithCast

/-! # Nonuniform learnability

A class `C` is *nonuniformly learnable* if the sample size needed to compete with a hypothesis
`h ∈ C` may depend on `h` [ShalevShwartzBenDavid2014, Definition 7.1]: for every accuracy `ε` and
confidence `δ` there is a learner, one for each sample size, such that for every `h ∈ C` and every
distribution `D` of the family, from some sample size `m₀(ε, δ, h)` on the learner's error exceeds
`L_D(h) + ε` with probability at most `δ`. PAC learnability asks for one sample size that works for
every `h` simultaneously, measured against `optimalError D C`.

A countable union `⋃ i, H i` of classes with uniform convergence rates `ε i m δ → 0` is
nonuniformly learnable by structural risk minimization [ShalevShwartzBenDavid2014, Theorems 7.3
and 7.5]. In particular every countable class whose hypotheses have measurable misclassification
sets is nonuniformly learnable, as the union of its singletons with Hoeffding rates
[ShalevShwartzBenDavid2014, Section 7.3], even when it has infinite VC dimension and is not PAC
learnable. Conversely, on any domain with measurable singletons, nonuniform learnability over a
family containing the realizable distributions forces the class to be a countable union of
finite-VC classes (`IsNonuniformLearnable.exists_hasFiniteVCDim_iUnion`), yielding the full
characterization [ShalevShwartzBenDavid2014, Theorem 7.2] on countable domains
(`isNonuniformLearnable_univ_iff`, `isNonuniformLearnable_univ_iff_iUnion_isPACLearnable`).
Any class shattering an infinite set fails to be a countable union of finite-VC classes and is
therefore not nonuniformly learnable [ShalevShwartzBenDavid2014, Exercise 7.5.3]
(`not_isNonuniformLearnable_of_setShatters_infinite`, `not_isNonuniformLearnable_univ`).

Section 7.4 of [ShalevShwartzBenDavid2014] further relaxes nonuniform learnability to *consistency*
of a learning rule `A : (m : ℕ) → Learner α β m` (`IsConsistentRule`, Definition 7.8), where the
sample threshold `m₀` may also depend on the distribution `D`. Every rule-level nonuniform learner
(`IsNonuniformLearnerFor`) is consistent (`IsNonuniformLearnerFor.isConsistentRule`), and on
countable domains with finite labels the `memorize` rule is universally consistent over all
functions and all distributions [ShalevShwartzBenDavid2014, Example 7.4, Exercise 7.6]
(`isConsistentRule_memorize`).

The definition follows the upstream `IsPACLearnable` conventions: accuracy and confidence range
over `Set.Ioo (0 : ℝ≥0) 1`, the distribution family is a parameter, and the learner may depend on
`ε` and `δ` (the SRM learner depends only on `δ`). The source fixes one algorithm for all `(ε, δ)`
in Definition 7.1 (captured here by `IsNonuniformLearnerFor`) but runs SRM with confidence `δ` as
an input. `IsConsistentRule` is named to distinguish statistical consistency of a learning rule
from `IsConsistent` in `VersionSpace` (zero empirical error on realizable samples).

## Main definitions

- `IsNonuniformLearnable C 𝒟`: `C` is nonuniformly learnable over the family `𝒟`.
- `IsNonuniformLearnerFor A C 𝒟`: the learning rule `A` nonuniformly learns `C` over `𝒟`.
- `IsConsistentRule A C 𝒟`: the learning rule `A` is statistically consistent for `C` over `𝒟`
  [ShalevShwartzBenDavid2014, Definition 7.8].
- `memorize`: the Memorize learning rule returning an empirically most frequent label at each
  point [ShalevShwartzBenDavid2014, Example 7.4].

## Main results

- `IsNonuniformLearnable.antitone_family`, `IsNonuniformLearnable.antitone_C`: monotonicity.
- `IsPACLearnable.isNonuniformLearnable`: every PAC learnable class is nonuniformly learnable.
- `HasUniformConvergence.exists_hasUniformConvergenceRate`: every class with the uniform
  convergence property admits a vanishing uniform convergence rate.
- `isNonuniformLearnable_iUnion`, `isNonuniformLearnable_iUnion_of_hasUniformConvergence`: a
  countable union of uniformly convergent classes is nonuniformly learnable by SRM.
- `isNonuniformLearnable_of_countable`: every countable class with measurable misclassification
  sets is nonuniformly learnable over all distributions.
- `IsNonuniformLearnable.exists_hasFiniteVCDim_iUnion`: nonuniform learnability over a family
  containing the realizable distributions forces a countable union of finite-VC classes.
- `isNonuniformLearnable_univ_iff`, `isNonuniformLearnable_univ_iff_iUnion_isPACLearnable`:
  **characterization of nonuniform learnability** on countable domains
  [ShalevShwartzBenDavid2014, Theorem 7.2].
- `not_exists_hasFiniteVCDim_iUnion_of_setShatters_infinite`,
  `not_isNonuniformLearnable_of_setShatters_infinite`, `not_isNonuniformLearnable_univ`:
  **nonuniform no-free-lunch** for classes shattering an infinite set
  [ShalevShwartzBenDavid2014, Exercise 7.5.3].
- `IsNonuniformLearnerFor.isConsistentRule`, `IsERMLearnable.isNonuniformLearnerFor`: rule-level
  nonuniform learners (including ERM rules for ERM-learnable classes) are consistent.
- `measure_pi_memorize_error_le`, `isConsistentRule_memorize`: finite-sample excess-risk bound and
  **universal consistency of Memorize** on countable domains with finite labels
  [ShalevShwartzBenDavid2014, Example 7.4, Exercise 7.6].

## References

* [S. Shalev-Shwartz, S. Ben-David, *Understanding Machine Learning: From Theory to
  Algorithms*][ShalevShwartzBenDavid2014]
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace Cslib.MachineLearning.PACLearning

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- The class `C` is *nonuniformly learnable* over the family `𝒟` [ShalevShwartzBenDavid2014,
Definition 7.1]: for every accuracy `ε` and confidence `δ` there are learners `A m`, one for each
sample size, such that for every `h ∈ C` there is a sample size `m₀` from which on, for every
probability measure `D ∈ 𝒟`, the error of `A m` exceeds `error D h + ε` with probability at most
`δ`. -/
@[expose] def IsNonuniformLearnable (C : ConceptClass α β) (𝒟 : Set (Measure (α × β))) : Prop :=
  ∀ ε δ : Set.Ioo (0 : ℝ≥0) 1, ∃ A : (m : ℕ) → Learner α β m, ∀ h ∈ C, ∃ m₀, ∀ m ≥ m₀,
    ∀ (D : Measure (α × β)) [IsProbabilityMeasure D], D ∈ 𝒟 →
      Measure.pi (fun _ : Fin m => D) {S | error D h + ↑ε.val < error D (A m S)} ≤ ↑δ.val

/-- Nonuniform learnability is antitone in the distribution family. -/
theorem IsNonuniformLearnable.antitone_family {C : ConceptClass α β}
    {𝒟 𝒟' : Set (Measure (α × β))} (h𝒟 : 𝒟 ⊆ 𝒟') (hC : IsNonuniformLearnable C 𝒟') :
    IsNonuniformLearnable C 𝒟 := fun ε δ =>
  let ⟨A, hA⟩ := hC ε δ
  ⟨A, fun h hh =>
    let ⟨m₀, hm₀⟩ := hA h hh
    ⟨m₀, fun m hm D _ hD => hm₀ m hm D (h𝒟 hD)⟩⟩

/-- Nonuniform learnability is antitone in the class. -/
theorem IsNonuniformLearnable.antitone_C {C C' : ConceptClass α β}
    {𝒟 : Set (Measure (α × β))} (hCC' : C ⊆ C') (hC : IsNonuniformLearnable C' 𝒟) :
    IsNonuniformLearnable C 𝒟 := fun ε δ =>
  let ⟨A, hA⟩ := hC ε δ
  ⟨A, fun h hh => hA h (hCC' hh)⟩

/-- **Countable unions of uniformly convergent classes are nonuniformly learnable**
[ShalevShwartzBenDavid2014, Theorems 7.3 and 7.5]: if each class `H i` of a countable family has
uniform convergence rate `ε i` over `𝒟` with `ε i m δ → 0` as `m → ∞` for every `δ > 0`, then
`⋃ i, H i` is nonuniformly learnable over `𝒟`, by structural risk minimization. The rate plays the
role of the source's `ε_n(m, δ)` (Equation (7.1)), defined there from the uniform convergence
sample complexity. The learner charges class `i` the penalty `max (ε i m (w i · δ)) 0 + e i / m`
for an injection `e : ι → ℕ`; the second term makes the penalties tend to infinity along the
indices, so that an SRM minimizer exists on every sample, and vanishes as `m → ∞`. The instance
`Nonempty (α → β)` supplies a learner when every class is empty. Theorem 7.5 fixes the weighting
`w(n) = 6 / (π n)²` and states the explicit sample complexity
`m^UC_{H n(h)}(ε / 2, 6 δ / (π n(h))²)` (more generally `m^UC_{H n(h)}(ε / 2, w(n(h)) δ)` for any
weighting `w`); that explicit sample complexity is not stated here: the proof only produces some
sample size, through the excess-risk guarantee `IsSRM.measure_pi_exists_lt_error_le`. -/
theorem isNonuniformLearnable_iUnion [DecidableEq β] [Nonempty (α → β)] {ι : Type*}
    [Countable ι] {H : ι → ConceptClass α β} {𝒟 : Set (Measure (α × β))}
    {ε : ι → ℕ → ℝ → ℝ}
    (hH : ∀ i, HasUniformConvergenceRate (H i) 𝒟 (ε i))
    (hε : ∀ i, ∀ δ : ℝ, 0 < δ → Tendsto (fun m => ε i m δ) atTop (𝓝 0)) :
    IsNonuniformLearnable (⋃ i, H i) 𝒟 := by
  classical
  obtain ⟨e, he⟩ := exists_injective_nat ι
  obtain ⟨w⟩ := Weighting.nonempty (ι := ι)
  intro ε₀ δ₀
  have hδ : (0 : ℝ) < δ₀.val := by exact_mod_cast δ₀.property.1
  set pen : ℕ → ι → ℝ := fun m i => max (ε i m (w i * δ₀.val)) 0 + (e i : ℝ) / m
  have hSRM : ∀ m, 0 < m → (∃ i, (H i).Nonempty) → ∃ A : Learner α β m, IsSRM A H (pen m) :=
    fun m hm hne => exists_isSRM hne <| Tendsto.nonneg_add_atTop (fun i => le_max_right _ _)
      (Tendsto.atTop_div_const (by exact_mod_cast hm)
        (tendsto_natCast_atTop_atTop.comp (Nat.cofinite_eq_atTop ▸ he.tendsto_cofinite)))
  let A : (m : ℕ) → Learner α β m := fun m =>
    if h : 0 < m ∧ ∃ i, (H i).Nonempty then Classical.choose (hSRM m h.1 h.2)
    else fun _ => Classical.arbitrary _
  refine ⟨A, fun h hh => ?_⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 hh
  have hne : ∃ i, (H i).Nonempty := ⟨i, h, hi⟩
  have hlim : Tendsto (fun m => 2 * pen m i) atTop (𝓝 0) := by
    have h1 : Tendsto (fun m => max (ε i m (w i * δ₀.val)) 0) atTop (𝓝 0) := by
      simpa using (hε i _ (mul_pos (w.pos i) hδ)).max (tendsto_const_nhds (x := (0 : ℝ)))
    simpa using (h1.add (tendsto_const_div_atTop_nhds_zero_nat (e i : ℝ))).const_mul 2
  obtain ⟨m₀, hm₀⟩ :=
    eventually_atTop.1 (hlim.eventually_lt_const (by exact_mod_cast ε₀.property.1))
  refine ⟨max m₀ 1, fun m hmm D _ hD => ?_⟩
  have hm : 0 < m := lt_of_lt_of_le one_pos (le_of_max_le_right hmm)
  have hAm : IsSRM (A m) H (pen m) := by
    simpa only [A, dite_eq_left (And.intro hm hne)] using Classical.choose_spec (hSRM m hm hne)
  refine (measure_mono fun S hS => ?_).trans
    ((hAm.measure_pi_exists_lt_error_le hH w hm hδ
      (fun j => (le_max_left _ _).trans (le_add_of_nonneg_right (by positivity))) D hD).trans_eq
      ENNReal.ofReal_coe_nnreal)
  replace hS : error D h + ↑ε₀.val < error D (A m S) := hS
  rw [← ENNReal.ofReal_coe_nnreal] at hS
  have hfin : ∀ g : α → β, error D g ≠ ⊤ := fun _ => measure_ne_top _ _
  ennreal_to_real at hS
  exact ⟨i, h, hi, lt_trans (add_lt_add_of_le_of_lt le_rfl (hm₀ m (le_of_max_le_left hmm))) hS⟩

/-- **Countable classes are nonuniformly learnable** [ShalevShwartzBenDavid2014, Section 7.3]:
every countable class whose hypotheses have measurable misclassification sets is nonuniformly
learnable over all distributions, by SRM over its singletons with Hoeffding rates. -/
theorem isNonuniformLearnable_of_countable [Nonempty (α → β)] {C : ConceptClass α β}
    (hC : C.Countable) (hmeas : ∀ h ∈ C, MeasurableSet {p : α × β | h p.1 ≠ p.2}) :
    IsNonuniformLearnable C Set.univ := by
  classical
  have : Countable C := hC.to_subtype
  have hU : C = ⋃ h : C, ({(h : α → β)} : ConceptClass α β) := by
    ext g
    simp
  rw [hU]
  exact isNonuniformLearnable_iUnion
    (fun h => hasUniformConvergenceRate_singleton (hmeas h h.property))
    fun _ δ _ => tendsto_sqrt_log_div_two_mul_atTop (2 / δ)

/-! ### PAC learnability implies nonuniform learnability -/

/-- Projecting a product probability measure onto its first `m₀` coordinates is measure
preserving. -/
private theorem measurePreserving_samplePrefix {Z : Type*} [MeasurableSpace Z]
    (D : Measure Z) [IsProbabilityMeasure D] {m₀ m : ℕ} (hm : m₀ ≤ m) :
    MeasurePreserving (fun (S : Fin m → Z) (i : Fin m₀) => S (Fin.castLE hm i))
      (Measure.pi fun _ : Fin m => D) (Measure.pi fun _ : Fin m₀ => D) := by
  let eqv : {j : Fin m // j.val < m₀} ≃ Fin m₀ :=
    { toFun := fun j => ⟨j.val.val, j.property⟩
      invFun := fun i => ⟨Fin.castLE hm i, i.isLt⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (measurePreserving_piCongrLeft (fun _ : Fin m₀ => D) eqv).comp
    (measurePreserving_fst.comp
      (measurePreserving_piEquivPiSubtypeProd (fun _ : Fin m => D) (·.val < m₀)))

/-- **PAC learnability implies nonuniform learnability** [ShalevShwartzBenDavid2014, Section 7.1]:
a PAC learner for sample size `m₀` yields a nonuniform learner by ignoring coordinates beyond `m₀`
on samples of size `m ≥ m₀`. -/
theorem IsPACLearnable.isNonuniformLearnable [Nonempty (α → β)] {C : ConceptClass α β}
    {𝒟 : Set (Measure (α × β))} (h : IsPACLearnable C 𝒟) :
    IsNonuniformLearnable C 𝒟 := by
  intro ε δ
  obtain ⟨m₀, A₀, hA₀⟩ := h ε δ
  let A : (m : ℕ) → Learner α β m := fun m S =>
    if hm : m₀ ≤ m then A₀ (fun i => S (Fin.castLE hm i)) else Classical.arbitrary _
  refine ⟨A, fun c hc => ⟨m₀, fun m hm D _ hD => ?_⟩⟩
  have hmp := measurePreserving_samplePrefix D hm
  let B : Set (LabeledSample α β m₀) := {S₀ | optimalError D C + ↑ε.val < error D (A₀ S₀)}
  have hsub : {S : LabeledSample α β m | error D c + ↑ε.val < error D (A m S)} ⊆
      (fun (S : LabeledSample α β m) (i : Fin m₀) => S (Fin.castLE hm i)) ⁻¹' B := fun S hS => by
    simp only [Set.mem_ofPred_eq, A, dite_eq_left hm] at hS
    have hopt : optimalError D C ≤ error D c := iInf₂_le c hc
    exact lt_of_le_of_lt (add_le_add hopt le_rfl) hS
  exact (measure_mono hsub).trans
    ((Measure.le_map_apply hmp.measurable.aemeasurable B).trans <| by
      rw [hmp.map_eq]
      exact hA₀ D hD)

/-! ### Characterization of nonuniform learnability (Theorem 7.2) -/

/-- **Uniform convergence property gives a vanishing rate**: every class with
`HasUniformConvergence H 𝒟` [ShalevShwartzBenDavid2014, Definition 4.3] admits a rate
`ε : ℕ → ℝ → ℝ` satisfying `HasUniformConvergenceRate H 𝒟 ε` with `ε m δ → 0` as `m → ∞` for every
`δ > 0`. -/
theorem HasUniformConvergence.exists_hasUniformConvergenceRate [DecidableEq β]
    {H : ConceptClass α β} {𝒟 : Set (Measure (α × β))} (hH : HasUniformConvergence H 𝒟) :
    ∃ ε : ℕ → ℝ → ℝ, HasUniformConvergenceRate H 𝒟 ε ∧
      ∀ δ : ℝ, 0 < δ → Tendsto (fun m => ε m δ) atTop (𝓝 0) := by
  let good (m : ℕ) (δ : ℝ) (k : ℕ) : Prop :=
    ∀ (D : Measure (α × β)) [IsProbabilityMeasure D], D ∈ 𝒟 →
      Measure.pi (fun _ : Fin m => D) {S | ¬ IsRepresentative D H (1 / (k + 1 : ℝ)) S} ≤
        ENNReal.ofReal δ
  have hSbdd (m : ℕ) (δ : ℝ) : BddAbove {k : ℕ | k ≤ m ∧ good m δ k} := ⟨m, fun _ hk => hk.1⟩
  let K (m : ℕ) (δ : ℝ) : ℕ := sSup {k : ℕ | k ≤ m ∧ good m δ k}
  let ε (m : ℕ) (δ : ℝ) : ℝ := 1 / (K m δ + 1 : ℝ)
  have hgood0 : ∀ m, 0 < m → ∀ δ : ℝ, 0 < δ → good m δ 0 := fun m hm _ _ D _ _ => by
    have hemp : {S : LabeledSample α β m | ¬ IsRepresentative D H 1 S} = ∅ :=
      Set.eq_empty_of_forall_notMem fun s hs => hs fun h _ => by
        have h1 : (empiricalMiscount h s : ℝ) / m ≤ 1 :=
          (div_le_one (by exact_mod_cast hm : (0 : ℝ) < m)).2
            (by exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_fin m))
        have h2 : (error D h).toReal ≤ 1 := by
          simpa only [error, ENNReal.toReal_one] using
            ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := D) (s := {p | h p.1 ≠ p.2}))
        exact abs_sub_le_iff.mpr
          ⟨by linarith [ENNReal.toReal_nonneg (a := error D h)],
           by linarith [show (0 : ℝ) ≤ (empiricalMiscount h s : ℝ) / m by positivity]⟩
    simp only [Nat.cast_zero, zero_add, div_one, hemp, measure_empty, zero_le]
  refine ⟨ε, fun D _ hD m hm δ hδ =>
    (Nat.sSup_mem (s := {k : ℕ | k ≤ m ∧ good m δ k})
      ⟨0, Nat.zero_le m, hgood0 m hm δ hδ⟩ (hSbdd m δ)).2 D hD, fun δ hδ => ?_⟩
  rw [Metric.tendsto_atTop]
  intro η hη
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hη
  have hdist (m k : ℕ) (hk : k ≤ K m δ) (hkn : n ≤ k) : dist (ε m δ) 0 < η := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity : 0 < ε m δ)]
    exact (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right (hkn.trans hk) 1)).trans_lt hn
  by_cases hδ1 : 1 ≤ δ
  · exact ⟨n, fun m hm => hdist m m (le_csSup (hSbdd m δ) ⟨le_rfl, fun D _ _ =>
      prob_le_one.trans (ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hδ1)⟩) hm⟩
  · push Not at hδ1
    obtain ⟨m₀, hm₀⟩ := hH (1 / (max n 1 + 1 : ℝ)) δ (by positivity)
      ((div_lt_one (by positivity)).2 (by cast_linarith [le_max_right n 1])) hδ hδ1
    exact ⟨max m₀ (max n 1), fun m hm => hdist m (max n 1) (le_csSup (hSbdd m δ)
      ⟨le_of_max_le_right hm, fun D _ hD => hm₀ m (le_of_max_le_left hm) D hD⟩) (le_max_left n 1)⟩

/-- A countable union of classes with the uniform convergence property over `𝒟` is nonuniformly
learnable over `𝒟`. -/
theorem isNonuniformLearnable_iUnion_of_hasUniformConvergence [DecidableEq β] [Nonempty (α → β)]
    {ι : Type*} [Countable ι] {H : ι → ConceptClass α β} {𝒟 : Set (Measure (α × β))}
    (hH : ∀ i, HasUniformConvergence (H i) 𝒟) :
    IsNonuniformLearnable (⋃ i, H i) 𝒟 := by
  choose ε hrate hlim using fun i => (hH i).exists_hasUniformConvergenceRate
  exact isNonuniformLearnable_iUnion hrate hlim

private noncomputable def nonuniformEighth : Set.Ioo (0 : ℝ≥0) 1 :=
  ⟨1 / 8, by norm_num, by norm_num⟩

private noncomputable def nonuniformFifteenth : Set.Ioo (0 : ℝ≥0) 1 :=
  ⟨1 / 15, by norm_num, by norm_num⟩

/-- **Converse of Theorem 7.2** [ShalevShwartzBenDavid2014, Theorem 7.2, pp. 84–85]: on any domain
with measurable singletons, if a binary concept class `C` is nonuniformly learnable over a family
containing its realizable distributions, then `C` is a countable union of classes of finite VC
dimension. Following SSBD p. 85 (with `δ = 1 / 15 < 1 / 14` to match `card_le_of_isPACLearnerFor`),
`H n` collects the hypotheses `h ∈ C` for which sample size `n` suffices at `(1/8, 1/15)`. -/
theorem IsNonuniformLearnable.exists_hasFiniteVCDim_iUnion [MeasurableSingletonClass α]
    {C : ConceptClass α Bool} {𝒟 : Set (Measure (α × Bool))}
    (hC : IsNonuniformLearnable C 𝒟) (h𝒟 : realizableDistributions C ⊆ 𝒟) :
    ∃ H : ℕ → ConceptClass α Bool, C = ⋃ n, H n ∧ ∀ n, HasFiniteVCDim (H n) := by
  obtain ⟨A, hA⟩ := hC nonuniformEighth nonuniformFifteenth
  let H : ℕ → ConceptClass α Bool := fun n =>
    {h ∈ C | ∀ (D : Measure (α × Bool)) [IsProbabilityMeasure D], D ∈ 𝒟 →
      Measure.pi (fun _ : Fin n => D)
        {S | error D h + ↑nonuniformEighth.val < error D (A n S)} ≤ ↑nonuniformFifteenth.val}
  refine ⟨H, Set.ext fun h => ?_, fun n => hasFiniteVCDim_iff.mpr ⟨4 * n + 1, fun W hW => ?_⟩⟩
  · simp only [Set.mem_iUnion, H, Set.mem_ofPred_eq]
    refine ⟨fun hh => ?_, fun ⟨_, hh, _⟩ => hh⟩
    obtain ⟨m₀, hm₀⟩ := hA h hh
    exact ⟨m₀, hh, fun D _ hD => hm₀ m₀ le_rfl D hD⟩
  · have hPAC : IsPACLearnerFor n nonuniformEighth nonuniformFifteenth (H n)
        (realizableDistributions (H n)) := ⟨A n, fun D _ ⟨h, hh, herr0⟩ => by
      rw [IsRealizableBy.optimalError_eq_zero ⟨h, hh, herr0⟩, ← herr0]
      exact hh.2 D (h𝒟 (IsRealizableBy.mono (C := H n) (C' := C) (fun _ hx => hx.1)
        ⟨h, hh, herr0⟩))⟩
    have hle := card_le_of_isPACLearnerFor hW (by norm_num [nonuniformEighth])
      (by norm_num [nonuniformFifteenth]) subset_rfl hPAC
    have hnum : (32 : ℝ) * (nonuniformEighth : ℝ) * n + 1 = ((4 * n + 1 : ℕ) : ℝ) := by
      simp only [nonuniformEighth, Set.Ioo, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
      push_cast
      ring
    exact_mod_cast hnum ▸ hle

/-- **Characterization of nonuniform learnability** [ShalevShwartzBenDavid2014, Theorem 7.2,
pp. 84–85]: on a countable domain with measurable singletons, a binary concept class is
nonuniformly learnable over all distributions iff it is a countable union of classes of finite VC
dimension. -/
theorem isNonuniformLearnable_univ_iff [Countable α] [MeasurableSingletonClass α]
    {C : ConceptClass α Bool} :
    IsNonuniformLearnable C Set.univ ↔
      ∃ H : ℕ → ConceptClass α Bool, C = ⋃ n, H n ∧ ∀ n, HasFiniteVCDim (H n) :=
  ⟨fun h => h.exists_hasFiniteVCDim_iUnion (Set.subset_univ _),
    fun ⟨_, hC, hH⟩ => hC ▸ isNonuniformLearnable_iUnion_of_hasUniformConvergence fun n =>
      hasUniformConvergence_univ_of_hasFiniteVCDim (hH n)⟩

/-- **Characterization of nonuniform learnability via PAC learnability**
[ShalevShwartzBenDavid2014, Theorem 7.2, pp. 84–85]: on a countable domain with measurable
singletons, a binary concept class is nonuniformly learnable over all distributions iff it is a
countable union of agnostically PAC learnable classes. -/
theorem isNonuniformLearnable_univ_iff_iUnion_isPACLearnable [Countable α]
    [MeasurableSingletonClass α] {C : ConceptClass α Bool} :
    IsNonuniformLearnable C Set.univ ↔
      ∃ H : ℕ → ConceptClass α Bool, C = ⋃ n, H n ∧ ∀ n, IsPACLearnable (H n) Set.univ := by
  rw [isNonuniformLearnable_univ_iff]
  simp only [isPACLearnable_univ_iff_hasFiniteVCDim]

/-! ### Nonuniform no-free-lunch (Exercise 7.5.3) -/

/-- **Diagonalization against finite-VC unions** [ShalevShwartzBenDavid2014, Exercise 7.5.3, p. 98]:
a binary concept class that shatters an infinite set cannot be written as a countable union of
classes of finite VC dimension. -/
theorem not_exists_hasFiniteVCDim_iUnion_of_setShatters_infinite {γ : Type*}
    {C : ConceptClass γ Bool} {S : Set γ} (hinf : S.Infinite) (hS : SetShatters C S) :
    ¬ ∃ H : ℕ → ConceptClass γ Bool, C = ⋃ n, H n ∧ ∀ n, HasFiniteVCDim (H n) := by
  rintro ⟨H, hC, hH⟩
  have : Infinite S := hinf.to_subtype
  let e : ℕ ↪ γ := (Infinite.natEmbedding S).trans ⟨Subtype.val, Subtype.val_injective⟩
  let offset : ℕ → ℕ := Nat.rec 0 fun n acc => acc + (vcDim (H n) + 1)
  have hoffset_mono : StrictMono offset := strictMono_nat_of_lt_succ fun n => by
    change offset n < offset n + (vcDim (H n) + 1)
    omega
  let W : ℕ → Finset γ := fun n => (Finset.Ico (offset n) (offset (n + 1))).map e
  have hW_sub (n : ℕ) : (W n : Set γ) ⊆ S := fun _ hx => by
    obtain ⟨k, _, rfl⟩ := by simpa only [W, Finset.mem_coe, Finset.mem_map] using hx
    exact (Infinite.natEmbedding S k).property
  have hW_disj {n m : ℕ} (hnm : n ≠ m) : Disjoint (W n : Set γ) (W m : Set γ) :=
    Set.disjoint_left.2 fun _ hxn hxm => by
      obtain ⟨k₁, ⟨hk₁l, hk₁r⟩, rfl⟩ := by
        simpa only [W, Finset.mem_coe, Finset.mem_map, Finset.mem_Ico] using hxn
      obtain ⟨k₂, ⟨hk₂l, hk₂r⟩, heq⟩ := by
        simpa only [W, Finset.mem_coe, Finset.mem_map, Finset.mem_Ico] using hxm
      have hk12 := e.injective heq
      rcases lt_or_gt_of_ne hnm with hlt | hgt
      · have hoff := hoffset_mono.monotone (by omega : n + 1 ≤ m)
        omega
      · have hoff := hoffset_mono.monotone (by omega : m + 1 ≤ n)
        omega
  have hbad (n : ℕ) : ∃ T ⊆ (W n : Set γ), ∀ h ∈ H n, h ⁻¹' {true} ∩ (W n : Set γ) ≠ T := by
    by_contra hno
    push Not at hno
    have hle := SetShatters.card_le_vcDim (hH n) hno
    simp only [W, Finset.card_map, Nat.card_Ico] at hle
    change offset n + (vcDim (H n) + 1) - offset n ≤ vcDim (H n) at hle
    omega
  choose T hTsub hTbad using hbad
  obtain ⟨h, hh, hhS⟩ := hS (⋃ n, T n) (Set.iUnion_subset fun n => (hTsub n).trans (hW_sub n))
  obtain ⟨n, hn⟩ := Set.mem_iUnion.1 (hC ▸ hh)
  refine hTbad n h hn ?_
  rw [← Set.inter_eq_right.mpr (hW_sub n), ← Set.inter_assoc, hhS, Set.iUnion_inter]
  exact Set.ext fun x =>
    ⟨fun ⟨_, ⟨m, rfl⟩, hxmT, hxmW⟩ => by
      by_cases hmn : m = n
      · exact hmn ▸ hxmT
      · exact absurd (hTsub m hxmT) (Set.disjoint_left.mp (hW_disj (Ne.symm hmn)) hxmW),
     fun hx => Set.mem_iUnion.2 ⟨n, hx, hTsub n hx⟩⟩

/-- **Nonuniform no-free-lunch** [ShalevShwartzBenDavid2014, Exercise 7.5.3, p. 98]: on any domain
with measurable singletons, a binary concept class shattering an infinite set is not nonuniformly
learnable over any family containing its realizable distributions. -/
theorem not_isNonuniformLearnable_of_setShatters_infinite [MeasurableSingletonClass α]
    {C : ConceptClass α Bool} {𝒟 : Set (Measure (α × Bool))} {S : Set α}
    (hinf : S.Infinite) (hS : SetShatters C S) (h𝒟 : realizableDistributions C ⊆ 𝒟) :
    ¬ IsNonuniformLearnable C 𝒟 := fun h =>
  not_exists_hasFiniteVCDim_iUnion_of_setShatters_infinite hinf hS
    (h.exists_hasFiniteVCDim_iUnion h𝒟)

/-- On any infinite domain with measurable singletons, the class of all Boolean functions is not
nonuniformly learnable over any family containing its realizable distributions. -/
theorem not_isNonuniformLearnable_univ [Infinite α] [MeasurableSingletonClass α]
    {𝒟 : Set (Measure (α × Bool))}
    (h𝒟 : realizableDistributions (Set.univ : ConceptClass α Bool) ⊆ 𝒟) :
    ¬ IsNonuniformLearnable (Set.univ : ConceptClass α Bool) 𝒟 := by
  classical
  refine not_isNonuniformLearnable_of_setShatters_infinite Set.infinite_univ (fun W _ => ?_) h𝒟
  refine ⟨fun x => decide (x ∈ W), Set.mem_univ _, ?_⟩
  ext x
  simp

/-! ### Consistency and Memorize (§7.4, Definition 7.8, Example 7.4, Exercise 7.6) -/

/-- The learning rule `A` *nonuniformly learns* `C` over `𝒟` [ShalevShwartzBenDavid2014,
Definition 7.1]: a single rule `(m : ℕ) → Learner α β m`, independent of `(ε, δ)`, achieves the
nonuniform sample-size guarantee for every `ε, δ ∈ (0, 1)` and `h ∈ C`. -/
@[expose] def IsNonuniformLearnerFor (A : (m : ℕ) → Learner α β m)
    (C : ConceptClass α β) (𝒟 : Set (Measure (α × β))) : Prop :=
  ∀ ε δ : Set.Ioo (0 : ℝ≥0) 1, ∀ h ∈ C, ∃ m₀ : ℕ, ∀ m ≥ m₀,
    ∀ (D : Measure (α × β)) [IsProbabilityMeasure D], D ∈ 𝒟 →
      Measure.pi (fun _ : Fin m => D) {S | error D h + ↑ε.val < error D (A m S)} ≤ ↑δ.val

/-- The learning rule `A` is *statistically consistent* with respect to `C` and `𝒟`
[ShalevShwartzBenDavid2014, Definition 7.8, p. 92]: for every `ε, δ ∈ (0, 1)`, every `h ∈ C`, and
every probability measure `D ∈ 𝒟`, from some sample size `m₀(ε, δ, h, D)` on, the learner's error
exceeds `error D h + ε` with probability at most `δ`. Unlike `IsNonuniformLearnerFor`, the sample
threshold may depend on the distribution `D`. Named `IsConsistentRule` to distinguish it from
`IsConsistent` in `VersionSpace` (empirical zero-error consistency on realizable samples). -/
@[expose] def IsConsistentRule (A : (m : ℕ) → Learner α β m)
    (C : ConceptClass α β) (𝒟 : Set (Measure (α × β))) : Prop :=
  ∀ ε δ : Set.Ioo (0 : ℝ≥0) 1, ∀ h ∈ C,
    ∀ (D : Measure (α × β)) [IsProbabilityMeasure D], D ∈ 𝒟 →
      ∃ m₀ : ℕ, ∀ m ≥ m₀,
        Measure.pi (fun _ : Fin m => D) {S | error D h + ↑ε.val < error D (A m S)} ≤ ↑δ.val

/-- A class with a rule-level nonuniform learner is nonuniformly learnable. -/
theorem IsNonuniformLearnerFor.isNonuniformLearnable {A : (m : ℕ) → Learner α β m}
    {C : ConceptClass α β} {𝒟 : Set (Measure (α × β))} (h : IsNonuniformLearnerFor A C 𝒟) :
    IsNonuniformLearnable C 𝒟 :=
  fun ε δ => ⟨A, h ε δ⟩

/-- **Nonuniform learnability implies consistency** [ShalevShwartzBenDavid2014, Section 7.4,
p. 92]: every rule-level nonuniform learner for `C` over `𝒟` is statistically consistent for `C`
over `𝒟`. -/
theorem IsNonuniformLearnerFor.isConsistentRule {A : (m : ℕ) → Learner α β m}
    {C : ConceptClass α β} {𝒟 : Set (Measure (α × β))} (h : IsNonuniformLearnerFor A C 𝒟) :
    IsConsistentRule A C 𝒟 := by
  intro ε δ c hc D _ hD
  obtain ⟨m₀, hm₀⟩ := h ε δ c hc
  exact ⟨m₀, fun m hm => hm₀ m hm D hD⟩

/-- Every ERM rule for an ERM-learnable class is a rule-level nonuniform learner (and hence
statistically consistent). -/
theorem IsERMLearnable.isNonuniformLearnerFor [DecidableEq β] {C : ConceptClass α β}
    {𝒟 : Set (Measure (α × β))} (hC : IsERMLearnable C 𝒟) {A : (m : ℕ) → Learner α β m}
    (hA : ∀ m, IsERM (A m) C) : IsNonuniformLearnerFor A C 𝒟 := by
  intro ε δ c hc
  obtain ⟨m₀, hm₀⟩ := hC ε δ
  refine ⟨m₀, fun m hm D _ hD => (measure_mono fun S hS => ?_).trans (hm₀ m hm (A m) (hA m) D hD)⟩
  have hopt : optimalError D C ≤ error D c := iInf₂_le c hc
  exact lt_of_le_of_lt (add_le_add hopt le_rfl) hS

/-- Statistical consistency is antitone in the distribution family. -/
theorem IsConsistentRule.antitone_family {A : (m : ℕ) → Learner α β m} {C : ConceptClass α β}
    {𝒟 𝒟' : Set (Measure (α × β))} (h𝒟 : 𝒟 ⊆ 𝒟') (h : IsConsistentRule A C 𝒟') :
    IsConsistentRule A C 𝒟 :=
  fun ε δ c hc D _ hD => h ε δ c hc D (h𝒟 hD)

/-- Statistical consistency is antitone in the concept class. -/
theorem IsConsistentRule.antitone_C {A : (m : ℕ) → Learner α β m} {C C' : ConceptClass α β}
    {𝒟 : Set (Measure (α × β))} (hCC' : C ⊆ C') (h : IsConsistentRule A C' 𝒟) :
    IsConsistentRule A C 𝒟 :=
  fun ε δ c hc D _ hD => h ε δ c (hCC' hc) D hD

/-- **The Memorize learning rule** [ShalevShwartzBenDavid2014, Example 7.4, p. 92]: given a sample
`S` and an input point `x`, outputs a label `y ∈ β` maximizing the empirical count of `(x, y)` in
`S`. -/
noncomputable def memorize [DecidableEq α] [Fintype β] [Nonempty β] [DecidableEq β] (m : ℕ) :
    Learner α β m := fun S x =>
  Classical.choose
    (Finset.univ.exists_max_image
      (fun y : β => (Finset.univ.filter fun i : Fin m => S i = (x, y)).card)
      Finset.univ_nonempty)

omit [MeasurableSpace α] [MeasurableSpace β] in
/-- On every sample `S` and point `x`, `memorize m S x` achieves the maximum empirical count among
all labels `y : β`. -/
theorem card_filter_le_memorize [DecidableEq α] [Fintype β] [Nonempty β] [DecidableEq β]
    {m : ℕ} (S : LabeledSample α β m) (x : α) (y : β) :
    (Finset.univ.filter fun i : Fin m => S i = (x, y)).card ≤
      (Finset.univ.filter fun i : Fin m => S i = (x, memorize m S x)).card :=
  (Classical.choose_spec
    (Finset.univ.exists_max_image
      (fun b : β => (Finset.univ.filter fun i : Fin m => S i = (x, b)).card)
      Finset.univ_nonempty)).2 y (Finset.mem_univ y)

/-- On a countable probability space with measurable singletons, the real atom masses sum to `1`. -/
private theorem hasSum_measure_singleton_toReal {γ : Type*} [Countable γ] [MeasurableSpace γ]
    [MeasurableSingletonClass γ] (μ : Measure γ) [IsProbabilityMeasure μ] :
    HasSum (fun q : γ => (μ {q}).toReal) 1 := by
  have hμ_univ : (∑' q : γ, μ {q}) = 1 := by
    simpa only [Set.indicator_univ, measure_univ] using
      μ.tsum_indicator_apply_singleton Set.univ MeasurableSet.univ
  have hsum : Summable (fun q : γ => (μ {q}).toReal) :=
    ENNReal.summable_toReal (hμ_univ ▸ ENNReal.one_ne_top)
  have hfin : (∑' q : γ, μ {q}) ≠ ⊤ := hμ_univ ▸ ENNReal.one_ne_top
  ennreal_to_real at hμ_univ
  exact hμ_univ ▸ hsum.hasSum

/-- On a countable domain with finite labels, for any finite `F : Finset α`, the excess risk of `g`
over `h` is at most the `F`-sum `∑ x ∈ F, (D {(x, h x)} - D {(x, g x)})` plus the tail mass outside
`F ×ˢ univ`. -/
private theorem error_toReal_sub_le_finset_sum_add_tail [Countable α] [MeasurableSingletonClass α]
    [Fintype β] [MeasurableSingletonClass β] (D : Measure (α × β)) [IsProbabilityMeasure D]
    (F : Finset α) (g h : α → β) :
    (error D g).toReal - (error D h).toReal ≤
      (∑ x ∈ F, ((D {(x, h x)}).toReal - (D {(x, g x)}).toReal)) +
        ∑' q : ↥(((F ×ˢ (Finset.univ : Finset β) : Finset (α × β)) : Set (α × β))ᶜ),
          (D {q.val}).toReal := by
  classical
  let p : α × β → ℝ := fun q => (D {q}).toReal
  have hp_summable : Summable p := (hasSum_measure_singleton_toReal D).summable
  have herr_tsum (f : α → β) :
      (error D f).toReal = ∑' q : α × β, if f q.1 ≠ q.2 then p q else 0 := by
    have hD_eq : error D f = ∑' q : α × β, if f q.1 ≠ q.2 then D {q} else 0 := by
      simpa only [error, Set.indicator, Set.mem_ofPred_eq] using
        (D.tsum_indicator_apply_singleton {q | f q.1 ≠ q.2} (Set.to_countable _).measurableSet).symm
    rw [hD_eq, ENNReal.tsum_toReal_eq fun _ => by split_ifs <;> simp [measure_ne_top]]
    exact tsum_congr fun _ => by split_ifs <;> simp [p]
  have hsum_f (f : α → β) : Summable (fun q : α × β => if f q.1 ≠ q.2 then p q else 0) :=
    hp_summable.of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
      (fun _ => by split_ifs <;> simp [p, ENNReal.toReal_nonneg])
  rw [herr_tsum g, herr_tsum h, ← (hsum_f g).tsum_sub (hsum_f h),
    ← ((hsum_f g).sub (hsum_f h)).sum_add_tsum_compl (s := F ×ˢ Finset.univ),
    show (∑ q ∈ F ×ˢ (Finset.univ : Finset β),
        ((if g q.1 ≠ q.2 then p q else 0) - (if h q.1 ≠ q.2 then p q else 0))) =
      ∑ x ∈ F, (p (x, h x) - p (x, g x)) by
        rw [Finset.sum_product]
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [show ∀ y : β, (if g x ≠ y then p (x, y) else 0) -
            (if h x ≠ y then p (x, y) else 0) = (if h x = y then p (x, y) else 0) -
              (if g x = y then p (x, y) else 0) from fun y => by
            by_cases hg : g x = y <;> by_cases hh : h x = y <;> simp [hg, hh],
          Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]]
  exact add_le_add le_rfl ((((hsum_f g).sub (hsum_f h)).subtype _).tsum_le_tsum
    (fun q => by split_ifs <;> linarith [ENNReal.toReal_nonneg (a := D {q.val})])
    (hp_summable.subtype _))

/-- **Finite-sample excess-risk bound for Memorize** [ShalevShwartzBenDavid2014, Exercise 7.6,
pp. 98–99]: for any finite subset `F : Finset α`, accuracy margin `η ≥ 0`, and `m > 0` i.i.d.
examples from `D`, the probability that `memorize m S` has error exceeding
`error D h + 2 * F.card * η + tailMass(F)` is at most
`2 * |F| * |β| * exp (-2 m η²)`. -/
theorem measure_pi_memorize_error_le [Countable α] [MeasurableSingletonClass α] [DecidableEq α]
    [Fintype β] [Nonempty β] [MeasurableSingletonClass β] [DecidableEq β]
    (D : Measure (α × β)) [IsProbabilityMeasure D] (F : Finset α) (h : α → β) {m : ℕ}
    (hm : 0 < m) {η : ℝ} (hη : 0 ≤ η) :
    Measure.pi (fun _ : Fin m => D)
        {S | (error D h).toReal + (F.card : ℝ) * (2 * η) +
            ∑' q : ↥(((F ×ˢ (Finset.univ : Finset β) : Finset (α × β)) : Set (α × β))ᶜ),
              (D {q.val}).toReal < (error D (memorize m S)).toReal} ≤
      ENNReal.ofReal ((F.card * Fintype.card β : ℕ) * (2 * Real.exp (-2 * m * η ^ 2))) := by
  let p : α × β → ℝ := fun q => (D {q}).toReal
  let K : Finset (α × β) := F ×ˢ Finset.univ
  have hsub : {S : LabeledSample α β m | (error D h).toReal + (F.card : ℝ) * (2 * η) +
        ∑' q : ↥((K : Set (α × β))ᶜ), p q.val < (error D (memorize m S)).toReal} ⊆
      ⋃ q ∈ K, {S : LabeledSample α β m |
        η ≤ |((Finset.univ.filter fun i : Fin m => S i = q).card : ℝ) / m - p q|} := by
    intro S hS
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    by_contra! hall
    have hsum_F : (∑ x ∈ F, (p (x, h x) - p (x, memorize m S x))) ≤ (F.card : ℝ) * (2 * η) := by
      rw [← nsmul_eq_mul]
      refine Finset.sum_le_card_nsmul _ _ _ fun x hx => ?_
      have h1 := (abs_le.1 (hall (x, h x) (Finset.mem_product.2 ⟨hx, Finset.mem_univ _⟩)).le).1
      have h2 := (abs_le.1
        (hall (x, memorize m S x) (Finset.mem_product.2 ⟨hx, Finset.mem_univ _⟩)).le).2
      have hmem := div_le_div_of_nonneg_right
        ((Nat.cast_le (α := ℝ)).2 (card_filter_le_memorize S x (h x))) (Nat.cast_pos.2 hm).le
      linarith
    linarith [error_toReal_sub_le_finset_sum_add_tail D F (memorize m S) h, hS.out]
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  refine (Finset.sum_le_sum fun q _ => by
    simpa only [decide_eq_true_eq, Set.ofPred_eq_eq_singleton, p] using
      measure_pi_le_abs_card_filter_div_sub_measure D
        (measurable_of_countable fun r : α × β => decide (r = q)) m hη).trans_eq ?_
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _), Finset.card_product, Finset.card_univ]

/-- **Memorize is universally consistent** [ShalevShwartzBenDavid2014, Example 7.4, p. 92; Exercise
7.6, pp. 98–99]: on any countable domain with measurable singletons and any finite nonempty label
space with measurable singletons, `memorize` is statistically consistent with respect to the class
of all functions and the family of all probability distributions. -/
theorem isConsistentRule_memorize [Countable α] [MeasurableSingletonClass α] [DecidableEq α]
    [Fintype β] [Nonempty β] [MeasurableSingletonClass β] [DecidableEq β] :
    IsConsistentRule (memorize (α := α) (β := β)) Set.univ Set.univ := by
  intro ε δ h _ D _ _
  let p : α × β → ℝ := fun q => (D {q}).toReal
  have hhasSum : HasSum p 1 := hasSum_measure_singleton_toReal D
  have hε_pos : (0 : ℝ) < ε.val := NNReal.coe_pos.2 ε.property.1
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.1
    (hhasSum.eventually (Ioi_mem_nhds (by linarith : 1 - (ε.val : ℝ) / 2 < 1)))
  let F : Finset α := K₀.image Prod.fst
  let K : Finset (α × β) := F ×ˢ Finset.univ
  have htail : ∑' q : ↥((K : Set (α × β))ᶜ), p q.val ≤ (ε.val : ℝ) / 2 := by
    have hsum_le : ∑ q ∈ K₀, p q ≤ ∑ q ∈ K, p q := Finset.sum_le_sum_of_subset_of_nonneg
      (fun q hq => Finset.mem_product.2 ⟨Finset.mem_image.2 ⟨q, hq, rfl⟩, Finset.mem_univ _⟩)
      fun _ _ _ => ENNReal.toReal_nonneg
    linarith [hhasSum.tsum_eq ▸ hhasSum.summable.sum_add_tsum_compl (s := K), hK₀ K₀ subset_rfl]
  let η : ℝ := (ε.val : ℝ) / (4 * (F.card + 1 : ℕ))
  have hlim : Tendsto (fun m : ℕ =>
      ((F.card * Fintype.card β : ℕ) : ℝ) * (2 * Real.exp (-2 * m * η ^ 2))) atTop (𝓝 0) := by
    have hexp : Tendsto (fun m : ℕ => Real.exp (-2 * (m : ℝ) * η ^ 2)) atTop (𝓝 0) :=
      (Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg
        (neg_lt_zero.2 (by positivity : 0 < 2 * η ^ 2)) tendsto_natCast_atTop_atTop)).congr
        fun _ => congrArg Real.exp (by ring)
    simpa only [mul_zero] using (hexp.const_mul 2).const_mul ((F.card * Fintype.card β : ℕ) : ℝ)
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.1 (hlim.eventually_lt_const (NNReal.coe_pos.2 δ.property.1))
  refine ⟨max m₀ 1, fun m hm => (measure_mono fun S hS => ?_).trans
    ((measure_pi_memorize_error_le D F h (lt_of_lt_of_le one_pos (le_of_max_le_right hm))
      (η := η) (by positivity)).trans <| by
        rw [← ENNReal.ofReal_coe_nnreal]
        exact ENNReal.ofReal_le_ofReal (hm₀ m (le_of_max_le_left hm)).le)⟩
  have hFη : (F.card : ℝ) * (2 * η) ≤ (ε.val : ℝ) / 2 := by
    rw [show η = (ε.val : ℝ) / (4 * (F.card + 1 : ℕ)) from rfl, mul_div_assoc', mul_div_assoc',
      div_le_div_iff₀ (by positivity) (by norm_num)]
    cast_nlinarith
  have hfin : ∀ g : α → β, error D g ≠ ⊤ := fun _ => measure_ne_top _ _
  simp only [Set.mem_ofPred_eq] at hS ⊢
  rw [← ENNReal.ofReal_coe_nnreal] at hS
  ennreal_to_real at hS
  linarith

end Cslib.MachineLearning.PACLearning
