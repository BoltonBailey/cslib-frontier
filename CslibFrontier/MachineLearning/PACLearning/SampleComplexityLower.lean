/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: vendored SamuelSchlesinger:feat/pac-learning-ehkv-headline @a9fb889df4 (unsubmitted)

public import Cslib.MachineLearning.PACLearning.VCDimension
public import CslibFrontier.MachineLearning.PACLearning.SampleComplexityLower.EHKVProof
import CslibFrontier.Tactic.ENNRealToReal

-- vendored: the Theorem 1 entry below records the source's `δ ≤ 1/100` against this proof's
-- `δ < 1/14`.
/-! # Sample Complexity Lower Bound

We use the prefix `ehkv` for Ehrenfeucht–Haussler–Kearns–Valiant throughout.

This module formalizes the main result of [EHKV1989]: a lower bound on the
number of examples required for PAC learning of a binary concept class, in
terms of its Vapnik-Chervonenkis dimension.

The headline theorem is parameterized by an arbitrary distribution family
`𝒟 : Set (Measure (α × Bool))`. We require that `𝒟` contains all *realizable
distributions* for `C`, i.e. pushforwards `P.map (x ↦ (x, c x))` for any
probability measure `P : Measure α` and concept `c ∈ C`. The tight agnostic
bound `Ω((d + log (1 / δ)) / ε²)` is proved separately in
`CslibFrontier.MachineLearning.PACLearning.AgnosticLowerBound`.

The argument uses a marginal-sample-space EHKV witness lemma (in
`SampleComplexityLower.EHKVProof`) and bridges to the joint-sample-space
failure event of `IsPACLearnerFor` / `IsRPACLearnerFor` via the
change-of-variables `pi_map_sampleOf` below.

## Main statements

- `pi_map_sampleOf`, `error_realizable_self_eq_zero`,
  `optimalError_realizable_eq_zero`: joint↔marginal bridge lemmas.
- `sample_complexity_lower_bound_randomized`: **Theorem 1** of [EHKV1989] for
  randomized learners, family-parametric, with the confidence range `δ < 1/14`
  in place of the source's `δ ≤ 1/100`.
- `sample_complexity_lower_bound`: deterministic corollary via
  `IsPACLearnerFor.toIsRPACLearnerFor`.
- `sample_complexity_lower_bound_vcDim`: randomized bound stated in terms of
  `vcDim`.
- `sampleComplexity_lower_bound_vcDim`,
  `rsampleComplexity_lower_bound_vcDim`: lower bounds on deterministic and
  randomized sample complexities phrased via `vcDim`.

## References

* [A. Ehrenfeucht, D. Haussler, M. Kearns, L. Valiant,
  *A General Lower Bound on the Number of Examples Needed
  for Learning*][EHKV1989]
-/

-- vendored: plain `public section`; the section exposes no definition (local changed-file lint).
public section

open MeasureTheory Set Finset
open scoped ENNReal NNReal

noncomputable section

namespace Cslib.MachineLearning.PACLearning

variable {α : Type*} [MeasurableSpace α]

/-! ### Bridge lemmas: joint sample space ↔ marginal sample space -/

open Classical in
private lemma measurable_decide_mem {c : Set α} (hc : MeasurableSet c) :
    Measurable (fun x : α => decide (x ∈ c)) := by
  have h : (fun x : α => decide (x ∈ c)) ⁻¹' {true} = c := Set.ext fun _ => by simp
  exact measurable_to_bool (h.symm ▸ hc)

private lemma measurable_graph_of_bool {c : α → Bool} (hc : Measurable c) :
    Measurable (fun x : α => (x, c x)) :=
  Measurable.prodMk measurable_id hc

private lemma measurableSet_ne_bool (h : α → Bool) (hh : Measurable h) :
    MeasurableSet {p : α × Bool | h p.1 ≠ p.2} :=
  (measurableSet_eq_fun (hh.comp measurable_fst) measurable_snd).compl

open Classical in
/-- The pi-product of pushforwards along `(x ↦ (x, decide (x ∈ c)))` equals the
pushforward of the pi-product along `sampleOf c`. -/
theorem pi_map_sampleOf
    {m : ℕ} (P : Measure α) [IsProbabilityMeasure P]
    {c : Set α} (hc : MeasurableSet c) :
    Measure.pi (fun _ : Fin m => P.map (fun x : α => (x, decide (x ∈ c)))) =
      (Measure.pi (fun _ : Fin m => P)).map (sampleOf c) := by
  have hmeasf : Measurable (fun x : α => (x, decide (x ∈ c))) :=
    Measurable.prodMk measurable_id (measurable_decide_mem hc)
  -- vendored: the pinned Mathlib makes `IsProbabilityMeasure (P.map f)` a global instance and
  -- removes `Measure.isProbabilityMeasure_map`, so the local instances are dropped.
  exact (Measure.pi_map_pi (f := fun _ (x : α) => (x, decide (x ∈ c)))
    (fun _ => hmeasf.aemeasurable)).symm

open Classical in
/-- The realizable joint distribution `P.map (x ↦ (x, c x))` has zero error
against `c` itself. -/
theorem error_realizable_self_eq_zero
    (P : Measure α) {c : α → Bool} (hc_meas : Measurable c) :
    error (P.map (fun x : α => (x, c x))) c = 0 := by
  have hpre : (fun x : α => (x, c x)) ⁻¹' {p : α × Bool | c p.1 ≠ p.2} = ∅ :=
    Set.ext fun _ => by simp
  simp only [error,
    Measure.map_apply (measurable_graph_of_bool hc_meas) (measurableSet_ne_bool c hc_meas),
    hpre, measure_empty]

open Classical in
/-- For a concept `c ∈ C`, the realizable distribution `P.map (x ↦ (x, c x))`
has `optimalError = 0`. -/
theorem optimalError_realizable_eq_zero
    (P : Measure α) {C : ConceptClass α Bool}
    {c : α → Bool} (hc : c ∈ C) (hc_meas : Measurable c) :
    optimalError (P.map (fun x : α => (x, c x))) C = 0 :=
  nonpos_iff_eq_zero.mp <|
    (iInf₂_le c hc).trans (error_realizable_self_eq_zero P hc_meas).le

/-! ### Bridge: finite-support equality of joint and marginal failure events -/

variable [MeasurableSingletonClass α]

open Classical in
/-- For a probability measure `P` supported on the finite set `↑W` and a
measurable concept `c`, the realizable pushforward `D = P.map (x ↦ (x, c x))`
is supported on the finite image `↑(W.image (graph c))`. -/
private lemma map_graph_supportedOn_image
    {P : Measure α} {W : Finset α} (hP_supp : P (↑W : Set α)ᶜ = 0)
    {c : α → Bool} (hc_meas : Measurable c) :
    (P.map (fun x : α => (x, c x)))
        (↑(W.image (fun x : α => (x, c x))) : Set (α × Bool))ᶜ = 0 := by
  set V : Finset (α × Bool) := W.image (fun x : α => (x, c x))
  rw [Measure.map_apply (measurable_graph_of_bool hc_meas) V.finite_toSet.measurableSet.compl]
  convert hP_supp using 2
  ext x
  simp [V]

open Classical in
/-- **Key bridge lemma**: when `P` is supported on the finite set `↑W` and `c`
is measurable, the 0-1 `error` of *any* (possibly non-measurable) hypothesis
`h : α → Bool` under the realizable distribution `D = P.map (x ↦ (x, c x))`
collapses to the marginal-space `hypothesisError P (h ⁻¹' {true}) (c ⁻¹' {true})`.

The hypothesis `h` need not be measurable: since `D` is supported on a finite
set, every set in `α × Bool` is null-measurable w.r.t. `D`, and
`Measure.map_apply₀` applies. -/
-- vendored: the unused `[IsProbabilityMeasure P]` argument is dropped (`unusedArguments` linter).
private lemma error_map_eq_hypothesisError_set_finite_supp
    {P : Measure α}
    {W : Finset α} (hP_supp : P (↑W : Set α)ᶜ = 0)
    {c : α → Bool} (hc_meas : Measurable c) (h : α → Bool) :
    error (P.map (fun x : α => (x, c x))) h =
      hypothesisError P (h ⁻¹' {true}) (c ⁻¹' {true}) := by
  let V : Finset (α × Bool) := W.image (fun x : α => (x, c x))
  have hSnull : NullMeasurableSet {p : α × Bool | h p.1 ≠ p.2}
      (P.map (fun x : α => (x, c x))) := by
    rw [← Set.inter_union_sdiff {p : α × Bool | h p.1 ≠ p.2} (↑V)]
    -- vendored: `fun _ hx => hx.2` no longer elaborates against the pinned Mathlib.
    exact (V.finite_toSet.subset Set.inter_subset_right).measurableSet.nullMeasurableSet.union <|
      NullMeasurableSet.of_null <| measure_mono_null (fun _ hx => hx.2)
        (map_graph_supportedOn_image hP_supp hc_meas)
  rw [error, hypothesisError,
    Measure.map_apply₀ (measurable_graph_of_bool hc_meas).aemeasurable hSnull]
  congr 1
  ext x
  -- vendored: `sup_eq_union` is ambiguous with `Finset.sup_eq_union` under the pinned Mathlib,
  -- which also deprecates `Set.mem_setOf_eq` and `Set.mem_diff`.
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, symmDiff_def, Set.mem_union, Set.mem_sdiff,
    Set.mem_singleton_iff]
  cases h x <;> cases c x <;> simp

open Classical in
/-- Pointwise equality of joint and marginal failure measures under a
realizable distribution `D = P.map (x ↦ (x, c x))` for `P` finitely supported.

This is the bridge used at the heart of the EHKV lower bound to translate the
new framework's `IsRPACLearnerFor` joint-sample-space failure event into the
marginal-sample-space failure event consumed by `exists_bad_concept_marginal`. -/
private lemma joint_failure_eq_marginal
    {m : ℕ} {P : Measure α} [IsProbabilityMeasure P]
    {W : Finset α} (hP_supp : P (↑W : Set α)ᶜ = 0)
    {c : α → Bool} (hc_meas : Measurable c)
    (A : LabeledSample α Bool m → α → Bool) (ε : ℝ≥0∞) :
    (Measure.pi (fun _ : Fin m => P.map (fun x : α => (x, c x))))
        {S : LabeledSample α Bool m |
          error (P.map (fun x : α => (x, c x))) (A S) > ε} =
      (Measure.pi (fun _ : Fin m => P))
        {xs : Fin m → α |
          hypothesisError P
            ((A (sampleOf (c ⁻¹' {true}) xs)) ⁻¹' {true})
            (c ⁻¹' {true}) > ε} := by
  have hc_set : MeasurableSet (c ⁻¹' {true}) := hc_meas (measurableSet_singleton true)
  have hπ_eq : Measure.pi (fun _ : Fin m => P.map (fun x : α => (x, c x))) =
      (Measure.pi (fun _ : Fin m => P)).map (sampleOf (c ⁻¹' {true})) := by
    rw [show (fun x : α => (x, c x)) = fun x : α => (x, decide (x ∈ c ⁻¹' {true})) from
      funext fun x => by
        simp only [Set.mem_preimage, Set.mem_singleton_iff]
        cases c x <;> simp]
    exact pi_map_sampleOf P hc_set
  have hev_rewrite :
      {S : LabeledSample α Bool m | error (P.map (fun x : α => (x, c x))) (A S) > ε} =
      {S : LabeledSample α Bool m | hypothesisError P ((A S) ⁻¹' {true}) (c ⁻¹' {true}) > ε} :=
    Set.ext fun S => by
      -- vendored: `Set.mem_setOf_eq` is deprecated in the pinned Mathlib; `Set.mem_ofPred_eq`.
      rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq,
        error_map_eq_hypothesisError_set_finite_supp hP_supp hc_meas (A S)]
  -- vendored: local `IsProbabilityMeasure (P.map _)` instance dropped, as above.
  rw [hev_rewrite, hπ_eq]
  exact Measure.map_apply₀
    (measurable_pi_iff.mpr fun i =>
      (measurable_pi_apply i).prodMk ((measurable_decide_mem hc_set).comp
        (measurable_pi_apply i))).aemeasurable
    (hπ_eq ▸ nullMeasurableSet_pi_of_finite_support (map_graph_supportedOn_image hP_supp hc_meas) _)

/-! ### Headline EHKV lower bound -/

section EHKVLowerBound

variable {C : ConceptClass α Bool} {W : Finset α}
  {m : ℕ} {ε δ : Set.Ioo (0 : ℝ≥0) 1}

open Classical in
-- vendored: the Theorem 1 label is qualified with the source's confidence range (§3, Theorem 1
-- assumes `δ ≤ 1/100`); this proof's `δ < 1/14` is its own adaptation of the constants.
/-- **Theorem 1 (randomized, family-parametric)** [EHKV1989]:
The sample-complexity lower bound `(|W| - 1) / (32 ε) ≤ m` holds for
*randomized* `(ε, δ)`-PAC learners over any distribution family `𝒟` containing
all realizable distributions for `C`. [EHKV1989, §3, Theorem 1] states this
for `0 < δ ≤ 1/100`; the proof here allows the wider range `δ < 1/14`. -/
theorem sample_complexity_lower_bound_randomized
    (hW : SetShatters C ↑W) (hW_card : 2 ≤ W.card)
    (hε_le : ε.val.toReal ≤ 1 / 8)
    (hδ_lt : δ.val.toReal < 1 / 14)
    (hC_meas : ∀ c ∈ C, Measurable c)
    {𝒟 : Set (Measure (α × Bool))}
    (h_real : ∀ (P : Measure α), IsProbabilityMeasure P → ∀ c ∈ C,
      P.map (fun x : α => (x, c x)) ∈ 𝒟)
    (hlearn : IsRPACLearnerFor m ε δ C 𝒟) :
    (W.card - 1 : ℝ) / (32 * ε.val.toReal) ≤ m := by
  by_contra h
  push Not at h
  let εE : ℝ≥0∞ := ε.val
  obtain ⟨Ω, _, Q, _, A, hA⟩ := hlearn
  let A_set : Ω → LabeledSample α Bool m → Set α := fun ω S => (A ω S) ⁻¹' {true}
  have collapsed : ∀ (P : Measure α) [IsProbabilityMeasure P] {c : α → Bool}, c ∈ C →
      AEMeasurable (fun ω => (Measure.pi (fun _ : Fin m => P.map (fun x => (x, c x))))
        {S : LabeledSample α Bool m | error (P.map (fun x => (x, c x))) (A ω S) > εE}) Q ∧
      ∫⁻ ω, (Measure.pi (fun _ : Fin m => P.map (fun x => (x, c x))))
        {S : LabeledSample α Bool m | error (P.map (fun x => (x, c x))) (A ω S) > εE} ∂Q ≤ ↑δ.val :=
    fun P hP_prob c hc => by
      -- vendored: local `IsProbabilityMeasure (P.map _)` instance dropped, as above.
      simpa only [optimalError_realizable_eq_zero P hc (hC_meas c hc), zero_add] using
        hA _ (h_real P hP_prob c hc)
  obtain ⟨P, hP_prob, hP_supp, _, ⟨c_bool, hc_bool_mem, rfl⟩, hbad⟩ :=
    exists_bad_concept_marginal (C_set := {s | ∃ c ∈ C, c ⁻¹' {true} = s}) (δ := ↑δ.val)
      (fun W' hW' =>
        let ⟨c, hc, hc_eq⟩ := hW W' hW'
        ⟨c ⁻¹' {true}, ⟨c, hc, rfl⟩, hc_eq⟩)
      hW_card (ENNReal.coe_pos.mpr ε.property.1) (by ennreal_to_real using hε_le)
      (by ennreal_to_real using hδ_lt) (by ennreal_to_real using h) Q A_set
      (by
        rintro P hP_prob hP_supp _ ⟨c_bool, hc_bool_mem, rfl⟩
        exact (collapsed P hc_bool_mem).1.congr (Filter.Eventually.of_forall fun ω =>
          joint_failure_eq_marginal (m := m) hP_supp (hC_meas c_bool hc_bool_mem) (A ω) εE))
  -- vendored: `haveI` becomes `have` (the pinned Mathlib's `haveI` style linter).
  have := hP_prob
  have hint_eq := lintegral_congr (μ := Q) fun ω =>
    joint_failure_eq_marginal hP_supp (hC_meas c_bool hc_bool_mem) (A ω) εE
  exact absurd (hint_eq ▸ (collapsed P hc_bool_mem).2) (not_le.mpr hbad)

/-- Deterministic specialization via `IsPACLearnerFor.toIsRPACLearnerFor`. -/
theorem sample_complexity_lower_bound
    (hW : SetShatters C ↑W) (hW_card : 2 ≤ W.card)
    (hε_le : ε.val.toReal ≤ 1 / 8)
    (hδ_lt : δ.val.toReal < 1 / 14)
    (hC_meas : ∀ c ∈ C, Measurable c)
    {𝒟 : Set (Measure (α × Bool))}
    (h_real : ∀ (P : Measure α), IsProbabilityMeasure P → ∀ c ∈ C,
      P.map (fun x : α => (x, c x)) ∈ 𝒟)
    (hlearn : IsPACLearnerFor m ε δ C 𝒟) :
    (W.card - 1 : ℝ) / (32 * ε.val.toReal) ≤ m :=
  sample_complexity_lower_bound_randomized hW hW_card hε_le hδ_lt hC_meas h_real
    (IsPACLearnerFor.toIsRPACLearnerFor.{_, _, 0} hlearn)

/-- **Corollary**: the EHKV lower bound stated in terms of `vcDim`.

The `HasFiniteVCDim C` hypothesis is what makes `vcDim C` mathematically
meaningful: it guarantees the indexing set of shattered cardinalities is
bounded, so `sSup` returns the actual maximum rather than `0` (its default
on unbounded `ℕ`-sets). See `hasFiniteVCDim_iff` for the more intuitive
"exists a uniform bound on shattered cardinalities" reformulation. -/
theorem sample_complexity_lower_bound_vcDim
    (hε_le : ε.val.toReal ≤ 1 / 8)
    (hδ_lt : δ.val.toReal < 1 / 14)
    (hvc : 2 ≤ vcDim C)
    (hbdd : HasFiniteVCDim C)
    (hC_meas : ∀ c ∈ C, Measurable c)
    {𝒟 : Set (Measure (α × Bool))}
    (h_real : ∀ (P : Measure α), IsProbabilityMeasure P → ∀ c ∈ C,
      P.map (fun x : α => (x, c x)) ∈ 𝒟)
    (hlearn : IsRPACLearnerFor m ε δ C 𝒟) :
    (vcDim C - 1 : ℝ) / (32 * ε.val.toReal) ≤ m := by
  have hne : {n : ℕ | ∃ W : Finset α, W.card = n ∧ SetShatters C (↑W)}.Nonempty :=
    Set.ne_empty_iff_nonempty.mp fun h => by simpa using (h ▸ hvc : (2 : ℕ) ≤ sSup (∅ : Set ℕ))
  obtain ⟨W, hWcard, hW⟩ := Nat.sSup_mem hne hbdd
  have hvc_eq : vcDim C = W.card := hWcard.symm
  rw [hvc_eq] at hvc ⊢
  exact sample_complexity_lower_bound_randomized hW hvc hε_le hδ_lt hC_meas h_real hlearn

/-- Lower bound on deterministic sample complexity in terms of `vcDim`. -/
theorem sampleComplexity_lower_bound_vcDim
    (hε_le : ε.val.toReal ≤ 1 / 8)
    (hδ_lt : δ.val.toReal < 1 / 14)
    (hvc : 2 ≤ vcDim C)
    (hbdd : HasFiniteVCDim C)
    (hC_meas : ∀ c ∈ C, Measurable c)
    {𝒟 : Set (Measure (α × Bool))}
    (h_real : ∀ (P : Measure α), IsProbabilityMeasure P → ∀ c ∈ C,
      P.map (fun x : α => (x, c x)) ∈ 𝒟)
    (hlearnable : {n : ℕ | IsPACLearnerFor n ε δ C 𝒟}.Nonempty) :
    (vcDim C - 1 : ℝ) / (32 * ε.val.toReal) ≤ sampleComplexity IsPACLearnerFor C ε δ 𝒟 :=
  sample_complexity_lower_bound_vcDim hε_le hδ_lt hvc hbdd hC_meas h_real
    (IsPACLearnerFor.toIsRPACLearnerFor.{_, _, 0} (Nat.sInf_mem hlearnable))

/-- Lower bound on randomized sample complexity in terms of `vcDim`. -/
theorem rsampleComplexity_lower_bound_vcDim
    (hε_le : ε.val.toReal ≤ 1 / 8)
    (hδ_lt : δ.val.toReal < 1 / 14)
    (hvc : 2 ≤ vcDim C)
    (hbdd : HasFiniteVCDim C)
    (hC_meas : ∀ c ∈ C, Measurable c)
    {𝒟 : Set (Measure (α × Bool))}
    (h_real : ∀ (P : Measure α), IsProbabilityMeasure P → ∀ c ∈ C,
      P.map (fun x : α => (x, c x)) ∈ 𝒟)
    (hlearnable : {n : ℕ | IsRPACLearnerFor.{_, _, 0} n ε δ C 𝒟}.Nonempty) :
    (vcDim C - 1 : ℝ) / (32 * ε.val.toReal) ≤ rsampleComplexity C ε δ 𝒟 :=
  sample_complexity_lower_bound_vcDim hε_le hδ_lt hvc hbdd hC_meas h_real
    (Nat.sInf_mem hlearnable)

end EHKVLowerBound

end Cslib.MachineLearning.PACLearning
