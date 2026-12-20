/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.AnytimeValid.EValue
public import CslibFrontier.Probability.Azuma
public import Mathlib.Data.Fin.Tuple.Take
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Martingale.OptionalStopping
import CslibFrontier.Probability.Freedman
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.Process.HittingTime
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E-processes, optional stopping, Ville's inequality, and confidence sequences

Formalizes discrete-time measure-theoretic e-processes over Mathlib's `MeasureTheory.Filtration`,
the optional stopping theorem for nonnegative supermartingales, general Ville's inequality
[Ville1939], a reuse bridge to `Cslib.Probability.PMF.seqProcess_ville_le`, and anytime-valid
confidence sequences with a closed-form sub-Gaussian / Hoeffding normal-mixture witness
[Robbins1970], [HowardRamdasMcAuliffeSekhon2021], [RamdasGrunwaldVovkShafer2023]:

1. **E-processes and optional stopping (`IsEProcess`, `stoppedValueLimInf`):**
   - `IsEProcess ℱ H₀ E` requires `E : ℕ → Ω → ℝ≥0∞` to be `Adapted ℱ E` with
     `∫⁻ ω, stoppedValue E τ ω ∂P ≤ 1` for every bounded stopping time `τ` and every `P ∈ H₀`.
   - Fatou's lemma (`lintegral_liminf_le`) extends validity to arbitrary `WithTop ℕ`-valued
     stopping times (`IsEProcess.lintegral_stoppedValueLimInf_le_one`,
     `IsEProcess.setLIntegral_stoppedValue_ne_top_le_one`) and to every `P`-a.s. finite stopping
     time (`IsEProcess.isEVariable_stoppedValue`).
   - Every nonnegative Mathlib `Supermartingale` with `∫ M 0 ∂P ≤ 1` yields an e-process via the
     Optional Stopping Theorem (`isEProcess_of_supermartingale`), and every `ℝ≥0∞`-valued
     supermartingale (`isEProcess_of_setLIntegral_le`), sequential product of conditional
     e-variables (`isEProcess_finset_prod_of_cond_le`), and probability mixture of e-processes
     (`IsEProcess.lintegral_mixture`) is an e-process.
2. **General Ville's inequality and discrete `seqProcess` bridge:**
   - `IsEProcess.mul_measure_exists_ge_le_one` and `IsEProcess.measure_exists_ge_inv_le` prove
     `P {ω | ∃ t : ℕ, (ENNReal.ofReal α)⁻¹ ≤ E t ω} ≤ ENNReal.ofReal α` for every `P ∈ H₀` and
     `α > 0`.
   - `IsSeqTestSupermartingale.ville_le` and `IsSeqTestSupermartingale.ville_toReal_le` reuse
     `Cslib.Probability.PMF.seqProcess_ville_le` directly for discrete `seqProcess` test
     supermartingales without duplicating the proof.
3. **Anytime-valid confidence sequences and concrete Hoeffding / sub-Gaussian mixture witness:**
   - `IsConfidenceSequence` and `eProcessConfidenceSeq` define anytime-valid confidence sequences
     via parameter-indexed e-process inversion and prove uniform time-simultaneous coverage
     `1 - α ≤ P.real {ω | ∀ t, θ ∈ C t ω}` (`measureReal_forall_mem_eProcessConfidenceSeq_ge`).
   - Integrating the exponential sub-Gaussian test martingale against a centered Gaussian prior
     `gaussianReal 0 v₀` gives the closed-form e-process `normalMixtureEProcess` and symmetric
     confidence sequence radius `normalMixtureRadius`.
   - Instantiating on `Measure.infinitePi (fun _ : ℕ => D)` with `[0, 1]`-valued observations via
     Hoeffding's lemma [Hoeffding1963] yields the concrete anytime-valid Hoeffding confidence
     sequence `hoeffding_confidenceSequence_infinitePi`.

## Main definitions

* `Cslib.Probability.AnytimeValid.IsEProcess`,
  `Cslib.Probability.AnytimeValid.stoppedValueLimInf`: e-processes and liminf-completed stopped
  values at general `WithTop ℕ` stopping times.
* `Cslib.Probability.AnytimeValid.IsSeqTestSupermartingale`: discrete `seqProcess` test
  supermartingales bridging to `Cslib.Probability.PMF.seqProcess_ville_le`.
* `Cslib.Probability.AnytimeValid.IsConfidenceSequence`,
  `Cslib.Probability.AnytimeValid.eProcessConfidenceSeq`: anytime-valid confidence sequences.
* `Cslib.Probability.AnytimeValid.subGaussianExpProcess`,
  `Cslib.Probability.AnytimeValid.normalMixtureEProcess`,
  `Cslib.Probability.AnytimeValid.normalMixtureRadius`,
  `Cslib.Probability.AnytimeValid.prefixFiltration`: normal-mixture sub-Gaussian e-process and
  canonical coordinate filtration on `ℕ → α`.

## Main results

* `Cslib.Probability.AnytimeValid.IsEProcess.lintegral_stoppedValueLimInf_le_one`,
  `Cslib.Probability.AnytimeValid.IsEProcess.isEVariable_stoppedValue`: optional stopping for
  general and a.s. finite stopping times.
* `Cslib.Probability.AnytimeValid.isEProcess_of_supermartingale`,
  `Cslib.Probability.AnytimeValid.isEProcess_of_setLIntegral_le`: supermartingales are e-processes.
* `Cslib.Probability.AnytimeValid.IsEProcess.measure_exists_ge_inv_le`,
  `Cslib.Probability.AnytimeValid.IsSeqTestSupermartingale.ville_toReal_le`: general and discrete
  Ville's inequalities.
* `Cslib.Probability.AnytimeValid.measureReal_forall_mem_eProcessConfidenceSeq_ge`,
  `Cslib.Probability.AnytimeValid.isEProcess_normalMixture`,
  `Cslib.Probability.AnytimeValid.hoeffding_confidenceSequence_infinitePi`: uniform
  time-simultaneous coverage and concrete Hoeffding normal-mixture confidence sequence.

## References

* [J. Ville, *Étude critique de la notion de collectif*][Ville1939]
* [W. Hoeffding, *Probability inequalities for sums of bounded random variables*][Hoeffding1963]
* [H. Robbins, *Statistical Methods Related to the Law of the Iterated Logarithm*][Robbins1970]
* [S. R. Howard, A. Ramdas, J. McAuliffe, and J. Sekhon, *Time-uniform, nonparametric,
  nonasymptotic confidence sequences*][HowardRamdasMcAuliffeSekhon2021]
* [A. Ramdas, P. Grünwald, V. Vovk, and G. Shafer, *Game-Theoretic Statistics and Safe
  Anytime-Valid Inference*][RamdasGrunwaldVovkShafer2023]
-/

public section

namespace Cslib.Probability.AnytimeValid

open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators ENNReal NNReal Topology

/-! ### E-processes and optional stopping -/

section EProcessCore

variable {Ω : Type*} {m : MeasurableSpace Ω}

/-- An adapted extended nonnegative process `E : ℕ → Ω → ℝ≥0∞` is an **e-process** for a filtration
`ℱ` and null family `H₀` if `∫⁻ ω, stoppedValue E τ ω ∂P ≤ 1` for every bounded stopping time `τ`
and every `P ∈ H₀`. -/
structure IsEProcess (ℱ : Filtration ℕ m) (H₀ : Set (Measure Ω))
    (E : ℕ → Ω → ℝ≥0∞) : Prop where
  adapted : Adapted ℱ E
  lintegral_stoppedValue_le_one :
    ∀ P ∈ H₀, ∀ τ : Ω → WithTop ℕ, IsStoppingTime ℱ τ → (∃ N : ℕ, ∀ ω, τ ω ≤ N) →
      ∫⁻ ω, stoppedValue E τ ω ∂P ≤ 1

/-- The stopped value of a discrete-time `ℝ≥0∞`-valued adapted process at any stopping time
`τ : Ω → WithTop ℕ` is measurable. -/
theorem measurable_stoppedValue_of_adapted {ℱ : Filtration ℕ m} {E : ℕ → Ω → ℝ≥0∞}
    (hE : Adapted ℱ E) {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime ℱ τ) :
    Measurable (stoppedValue E τ) :=
  (measurable_stoppedValue hE.stronglyAdapted.isStronglyProgressive_of_discrete hτ).mono
    hτ.measurableSpace_le le_rfl

/-- Stopped value completed at `τ ω = ⊤` by `Filter.liminf (fun n => E n ω) Filter.atTop`, matching
the limit of truncated stopping times `min (τ ω) N`. -/
@[expose]
noncomputable def stoppedValueLimInf (E : ℕ → Ω → ℝ≥0∞) (τ : Ω → WithTop ℕ) (ω : Ω) : ℝ≥0∞ :=
  if τ ω = ⊤ then liminf (fun n => E n ω) atTop else stoppedValue E τ ω

omit m in
/-- When `τ ω ≠ ⊤`, `stoppedValueLimInf E τ ω = stoppedValue E τ ω`. -/
@[simp, scoped grind =]
theorem stoppedValueLimInf_of_ne_top {E : ℕ → Ω → ℝ≥0∞} {τ : Ω → WithTop ℕ} {ω : Ω}
    (h : τ ω ≠ ⊤) : stoppedValueLimInf E τ ω = stoppedValue E τ ω := by
  simp [stoppedValueLimInf, h]

omit m in
/-- When `τ ω = ⊤`, `stoppedValueLimInf E τ ω = liminf (fun n => E n ω) atTop`. -/
@[simp, scoped grind =]
theorem stoppedValueLimInf_of_top {E : ℕ → Ω → ℝ≥0∞} {τ : Ω → WithTop ℕ} {ω : Ω}
    (h : τ ω = ⊤) : stoppedValueLimInf E τ ω = liminf (fun n => E n ω) atTop := by
  simp [stoppedValueLimInf, h]

omit m in
private theorem liminf_stoppedValue_min_eq (E : ℕ → Ω → ℝ≥0∞) (τ : Ω → WithTop ℕ) (ω : Ω) :
    liminf (fun N : ℕ => stoppedValue E (fun ω' => min (τ ω') (N : WithTop ℕ)) ω) atTop =
      stoppedValueLimInf E τ ω := by
  cases hω : τ ω with
  | top =>
    have hfun : (fun N : ℕ => stoppedValue E (fun ω' => min (τ ω') (N : WithTop ℕ)) ω) =
        fun N : ℕ => E N ω := by
      ext N
      have hN : ((N : WithTop ℕ)).untopA = N := rfl
      simp [stoppedValue, hω, hN]
    rw [hfun, stoppedValueLimInf_of_top hω]
  | coe k =>
    have hk : ((k : WithTop ℕ)).untopA = k := rfl
    have hev : (fun N : ℕ => stoppedValue E (fun ω' => min (τ ω') (N : WithTop ℕ)) ω) =ᶠ[atTop]
        fun _ => E k ω := by
      filter_upwards [eventually_ge_atTop k] with N hN
      have hmin : min (k : WithTop ℕ) (N : WithTop ℕ) = (k : WithTop ℕ) :=
        min_eq_left (WithTop.coe_le_coe.mpr hN)
      simp [stoppedValue, hω, hmin, hk]
    rw [liminf_congr hev, liminf_const, stoppedValueLimInf_of_ne_top (by simp [hω])]
    simp [stoppedValue, hω, hk]

/-- **Optional stopping for arbitrary `WithTop ℕ` stopping times (via Fatou's lemma):** for any
e-process `E` and any (not necessarily bounded or finite) stopping time `τ : Ω → WithTop ℕ`,
`∫⁻ ω, stoppedValueLimInf E τ ω ∂P ≤ 1`. -/
theorem IsEProcess.lintegral_stoppedValueLimInf_le_one {ℱ : Filtration ℕ m}
    {H₀ : Set (Measure Ω)} {E : ℕ → Ω → ℝ≥0∞} (hE : IsEProcess ℱ H₀ E)
    {P : Measure Ω} (hP : P ∈ H₀) {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime ℱ τ) :
    ∫⁻ ω, stoppedValueLimInf E τ ω ∂P ≤ 1 := by
  have hmeas (N : ℕ) : Measurable (stoppedValue E fun ω => min (τ ω) (N : WithTop ℕ)) :=
    measurable_stoppedValue_of_adapted hE.adapted (hτ.min (isStoppingTime_const ℱ N))
  have hle (N : ℕ) : ∫⁻ ω, stoppedValue E (fun ω => min (τ ω) (N : WithTop ℕ)) ω ∂P ≤ 1 :=
    hE.lintegral_stoppedValue_le_one P hP _ (hτ.min (isStoppingTime_const ℱ N))
      ⟨N, fun _ => min_le_right _ _⟩
  calc ∫⁻ ω, stoppedValueLimInf E τ ω ∂P
      = ∫⁻ ω, liminf (fun N : ℕ => stoppedValue E (fun ω' => min (τ ω') (N : WithTop ℕ)) ω)
          atTop ∂P := lintegral_congr fun ω => (liminf_stoppedValue_min_eq E τ ω).symm
    _ ≤ liminf (fun N : ℕ =>
          ∫⁻ ω, stoppedValue E (fun ω' => min (τ ω') (N : WithTop ℕ)) ω ∂P) atTop :=
        lintegral_liminf_le hmeas
    _ ≤ 1 := liminf_le_of_le (by isBoundedDefault) fun _ hb =>
        let ⟨N, hN⟩ := hb.exists
        hN.trans (hle N)

/-- **Optional stopping on the finite-stopping event `{ω | τ ω ≠ ⊤}`:** for any e-process `E` and
any stopping time `τ : Ω → WithTop ℕ`, `∫⁻ ω in {ω | τ ω ≠ ⊤}, stoppedValue E τ ω ∂P ≤ 1`. -/
theorem IsEProcess.setLIntegral_stoppedValue_ne_top_le_one {ℱ : Filtration ℕ m}
    {H₀ : Set (Measure Ω)} {E : ℕ → Ω → ℝ≥0∞} (hE : IsEProcess ℱ H₀ E)
    {P : Measure Ω} (hP : P ∈ H₀) {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime ℱ τ) :
    ∫⁻ ω in {ω | τ ω ≠ ⊤}, stoppedValue E τ ω ∂P ≤ 1 := by
  have hmeas_set : MeasurableSet {ω : Ω | τ ω ≠ ⊤} := hτ.measurableSet_eq_top.compl
  calc ∫⁻ ω in {ω | τ ω ≠ ⊤}, stoppedValue E τ ω ∂P
      = ∫⁻ ω, {ω' | τ ω' ≠ ⊤}.indicator (stoppedValue E τ) ω ∂P :=
        (lintegral_indicator hmeas_set _).symm
    _ ≤ ∫⁻ ω, stoppedValueLimInf E τ ω ∂P := by
        refine lintegral_mono fun ω => ?_
        by_cases hω : τ ω = ⊤
        · simp [hω]
        · simp [hω]
    _ ≤ 1 := hE.lintegral_stoppedValueLimInf_le_one hP hτ

/-- **Optional stopping for a.s. finite stopping times:** if `τ` is a `P`-a.s. finite stopping time
for every `P ∈ H₀`, then `stoppedValue E τ` is a valid e-variable for `H₀`. -/
theorem IsEProcess.isEVariable_stoppedValue {ℱ : Filtration ℕ m} {H₀ : Set (Measure Ω)}
    {E : ℕ → Ω → ℝ≥0∞} (hE : IsEProcess ℱ H₀ E) {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime ℱ τ)
    (hfin : ∀ P ∈ H₀, ∀ᵐ ω ∂P, τ ω ≠ ⊤) :
    IsEVariable H₀ (stoppedValue E τ) where
  aemeasurable _ _ := (measurable_stoppedValue_of_adapted hE.adapted hτ).aemeasurable
  lintegral_le_one P hP := by
    have hae : stoppedValue E τ =ᵐ[P] stoppedValueLimInf E τ :=
      (hfin P hP).mono fun ω hω => (stoppedValueLimInf_of_ne_top hω).symm
    exact (lintegral_congr_ae hae).trans_le (hE.lintegral_stoppedValueLimInf_le_one hP hτ)

/-- At every deterministic time `t : ℕ`, an e-process `E` evaluates to a valid e-variable `E t`. -/
theorem IsEProcess.isEVariable_at {ℱ : Filtration ℕ m} {H₀ : Set (Measure Ω)}
    {E : ℕ → Ω → ℝ≥0∞} (hE : IsEProcess ℱ H₀ E) (t : ℕ) :
    IsEVariable H₀ (E t) where
  aemeasurable _ _ := (hE.adapted.measurable (i := t)).aemeasurable
  lintegral_le_one P hP := by
    have h := hE.lintegral_stoppedValue_le_one P hP (fun _ => (t : WithTop ℕ))
      (isStoppingTime_const ℱ t) ⟨t, fun _ => le_rfl⟩
    exact (lintegral_congr fun ω => (congrFun (stoppedValue_const E t) ω).symm).trans_le h

/-- Restricting an e-process to a sub-family `H₁ ⊆ H₀` preserves `IsEProcess`. -/
theorem IsEProcess.mono_null {ℱ : Filtration ℕ m} {H₀ H₁ : Set (Measure Ω)}
    {E : ℕ → Ω → ℝ≥0∞} (hE : IsEProcess ℱ H₀ E) (hsub : H₁ ⊆ H₀) :
    IsEProcess ℱ H₁ E where
  adapted := hE.adapted
  lintegral_stoppedValue_le_one P hP := hE.lintegral_stoppedValue_le_one P (hsub hP)

/-! ### Supermartingales, sequential products, and mixtures are e-processes -/

/-- **Nonnegative Mathlib supermartingales are e-processes** via the Optional Stopping Theorem
(`MeasureTheory.Submartingale.expected_stoppedValue_mono`). -/
theorem isEProcess_of_supermartingale {ℱ : Filtration ℕ m} {H₀ : Set (Measure Ω)}
    {M : ℕ → Ω → ℝ}
    (had : StronglyAdapted ℱ M)
    (hsup : ∀ P ∈ H₀, Supermartingale M ℱ P)
    (hsf : ∀ P ∈ H₀, SigmaFiniteFiltration P ℱ)
    (hnn : ∀ P ∈ H₀, ∀ t, 0 ≤ᵐ[P] M t)
    (hinit : ∀ P ∈ H₀, ∫ ω, M 0 ω ∂P ≤ 1) :
    IsEProcess ℱ H₀ (fun t ω => ENNReal.ofReal (M t ω)) where
  adapted t := (had t).measurable.ennreal_ofReal
  lintegral_stoppedValue_le_one P hP τ hτ hbdd := by
    obtain ⟨N, hN⟩ := hbdd
    have : SigmaFiniteFiltration P ℱ := hsf P hP
    have hsub : Submartingale (-M) ℱ P := (hsup P hP).neg
    have host := hsub.expected_stoppedValue_mono (isStoppingTime_const ℱ 0) hτ (fun _ => bot_le) hN
    have hneg_eq : stoppedValue (-M) τ = -stoppedValue M τ := funext fun _ => rfl
    rw [stoppedValue_const, hneg_eq] at host
    simp only [Pi.neg_apply, integral_neg, neg_le_neg_iff] at host
    have hint_τ : Integrable (stoppedValue M τ) P := by
      have h1 := hsub.integrable_stoppedValue hτ hN
      rw [hneg_eq] at h1
      simpa using h1.neg
    have hnn_τ : 0 ≤ᵐ[P] stoppedValue M τ := by
      have hall : ∀ᵐ ω ∂P, ∀ k ≤ N, 0 ≤ M k ω :=
        ae_all_iff.mpr fun k => (hnn P hP k).mono fun ω hω _ => hω
      filter_upwards [hall] with ω hω
      have hne : τ ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top (hN ω)
      have hle : (τ ω).untopA ≤ N := by
        have hle' := hN ω
        lift τ ω to ℕ using hne with k
        exact WithTop.coe_le_coe.mp hle'
      exact hω (τ ω).untopA hle
    have hof : (fun ω => stoppedValue (fun t ω' => ENNReal.ofReal (M t ω')) τ ω) =
        fun ω => ENNReal.ofReal (stoppedValue M τ ω) := rfl
    rw [hof, ← ofReal_integral_eq_lintegral_ofReal hint_τ hnn_τ]
    exact (ENNReal.ofReal_le_ofReal (host.trans (hinit P hP))).trans_eq ENNReal.ofReal_one

/-- **Optional stopping for `ℝ≥0∞`-valued supermartingales:** any adapted process `E : ℕ → Ω → ℝ≥0∞`
with `∫⁻ E 0 ∂P ≤ 1` and `∫⁻ ω in s, E (n + 1) ω ∂P ≤ ∫⁻ ω in s, E n ω ∂P` for all `ℱ n`-measurable
sets `s` is an e-process. -/
theorem isEProcess_of_setLIntegral_le {ℱ : Filtration ℕ m} {H₀ : Set (Measure Ω)}
    {E : ℕ → Ω → ℝ≥0∞} (had : Adapted ℱ E)
    (hinit : ∀ P ∈ H₀, ∫⁻ ω, E 0 ω ∂P ≤ 1)
    (hsup : ∀ P ∈ H₀, ∀ n s, MeasurableSet[ℱ n] s →
      ∫⁻ ω in s, E (n + 1) ω ∂P ≤ ∫⁻ ω in s, E n ω ∂P) :
    IsEProcess ℱ H₀ E where
  adapted := had
  lintegral_stoppedValue_le_one P hP τ hτ hbdd := by
    obtain ⟨N, hN⟩ := hbdd
    suffices hstep : ∀ k : ℕ,
        ∫⁻ ω, stoppedValue E (fun ω' => min (τ ω') (k : WithTop ℕ)) ω ∂P ≤ ∫⁻ ω, E 0 ω ∂P by
      have heq : (fun ω' => min (τ ω') (N : WithTop ℕ)) = τ := funext fun ω => min_eq_left (hN ω)
      exact (heq ▸ hstep N).trans (hinit P hP)
    intro k
    induction k with
    | zero =>
      have h0 : (fun ω' => min (τ ω') ((0 : ℕ) : WithTop ℕ)) = fun _ => ((0 : ℕ) : WithTop ℕ) :=
        funext fun ω => min_eq_right (by
          cases τ ω with
          | top => exact le_top
          | coe j => exact WithTop.coe_le_coe.mpr (Nat.zero_le j))
      rw [h0]
      exact (lintegral_congr fun ω => congrFun (stoppedValue_const E 0) ω).le
    | succ k ih =>
      set A : Set Ω := {ω | τ ω ≤ (k : WithTop ℕ)}
      have hA_ℱ : MeasurableSet[ℱ k] A := hτ k
      have hA : MeasurableSet A := ℱ.le k A hA_ℱ
      have hstep_le :
          ∫⁻ ω, stoppedValue E (fun ω' => min (τ ω') ((k + 1 : ℕ) : WithTop ℕ)) ω ∂P ≤
            ∫⁻ ω, stoppedValue E (fun ω' => min (τ ω') (k : WithTop ℕ)) ω ∂P := by
        conv_lhs => rw [← lintegral_add_compl _ hA]
        conv_rhs => rw [← lintegral_add_compl _ hA]
        refine add_le_add ?_ ?_
        · refine le_of_eq (setLIntegral_congr_fun hA fun ω hω => ?_)
          have h1 : min (τ ω) ((k + 1 : ℕ) : WithTop ℕ) = τ ω :=
            min_eq_left (hω.trans (WithTop.coe_le_coe.mpr (Nat.le_succ k)))
          have h2 : min (τ ω) (k : WithTop ℕ) = τ ω := min_eq_left hω
          rw [stoppedValue, stoppedValue, h1, h2]
        · have hleft :
              ∫⁻ ω in Aᶜ, stoppedValue E (fun ω' => min (τ ω') ((k + 1 : ℕ) : WithTop ℕ)) ω ∂P =
                ∫⁻ ω in Aᶜ, E (k + 1) ω ∂P := by
            refine setLIntegral_congr_fun hA.compl fun ω hω => ?_
            have hlt : (k : WithTop ℕ) < τ ω := not_le.mp hω
            have hge : ((k + 1 : ℕ) : WithTop ℕ) ≤ τ ω := by
              cases hτ_ω : τ ω with
              | top => exact le_top
              | coe j =>
                exact WithTop.coe_le_coe.mpr (WithTop.coe_lt_coe.mp (hτ_ω ▸ hlt))
            rw [stoppedValue, min_eq_right hge]
            rfl
          have hright :
              ∫⁻ ω in Aᶜ, stoppedValue E (fun ω' => min (τ ω') (k : WithTop ℕ)) ω ∂P =
                ∫⁻ ω in Aᶜ, E k ω ∂P := by
            refine setLIntegral_congr_fun hA.compl fun ω hω => ?_
            have hle : (k : WithTop ℕ) ≤ τ ω := (not_le.mp hω).le
            rw [stoppedValue, min_eq_right hle]
            rfl
          rw [hleft, hright]
          exact hsup P hP k Aᶜ hA_ℱ.compl
      exact hstep_le.trans ih

/-- **Sequential product of conditionally valid e-variables is an e-process:** if `X k` is
`ℱ (k + 1)`-measurable and `∫⁻ ω in s, X k ω ∂P ≤ P s` for all `MeasurableSet[ℱ k] s`, then
`M n ω = ∏ k ∈ Finset.range n, X k ω` is an e-process. -/
theorem isEProcess_finset_prod_of_cond_le {ℱ : Filtration ℕ m} {H₀ : Set (Measure Ω)}
    (hH : ∀ P ∈ H₀, P univ ≤ 1) {X : ℕ → Ω → ℝ≥0∞}
    (hXm : ∀ k, Measurable[ℱ (k + 1)] (X k))
    (hcond : ∀ P ∈ H₀, ∀ k s, MeasurableSet[ℱ k] s → ∫⁻ ω in s, X k ω ∂P ≤ P s) :
    IsEProcess ℱ H₀ (fun n ω => ∏ k ∈ Finset.range n, X k ω) := by
  refine isEProcess_of_setLIntegral_le (fun n => Finset.measurable_prod (Finset.range n) fun k hk =>
      (hXm k).mono (ℱ.mono (Nat.succ_le_of_lt (Finset.mem_range.mp hk))) le_rfl)
    (fun P hP => by simpa using hH P hP) fun P hP n s hs => ?_
  have hs0 : MeasurableSet s := ℱ.le n s hs
  have hG : Measurable[ℱ n] (s.indicator fun ω => ∏ k ∈ Finset.range n, X k ω) :=
    (Finset.measurable_prod (Finset.range n) fun k hk =>
      (hXm k).mono (ℱ.mono (Nat.succ_le_of_lt (Finset.mem_range.mp hk))) le_rfl).indicator hs
  have hXn : Measurable (X n) := (hXm n).mono (ℱ.le (n + 1)) le_rfl
  rw [← lintegral_indicator hs0, ← lintegral_indicator hs0]
  have heq : (s.indicator fun ω => ∏ k ∈ Finset.range (n + 1), X k ω) =
      fun ω => (s.indicator (fun ω' => ∏ k ∈ Finset.range n, X k ω') ω) * X n ω := by
    ext ω
    by_cases hω : ω ∈ s <;> simp [hω, Finset.prod_range_succ]
  rw [heq]
  exact lintegral_mul_le_of_setLIntegral_le (ℱ.le n) hXn (hcond P hP n) hG

/-- **Continuous / probability mixtures of e-processes are e-processes:** integrating a jointly
measurable family `E : Θ → ℕ → Ω → ℝ≥0∞` of e-processes against any sub-probability mixing measure
`π` (`π univ ≤ 1`) produces an e-process. -/
theorem IsEProcess.lintegral_mixture {Θ : Type*} [MeasurableSpace Θ] {π : Measure Θ}
    (hπ : π univ ≤ 1) {ℱ : Filtration ℕ m} {H₀ : Set (Measure Ω)}
    (hSFin : ∀ P ∈ H₀, SFinite P)
    {E : Θ → ℕ → Ω → ℝ≥0∞}
    (hEad : ∀ t, @Measurable (Θ × Ω) ℝ≥0∞ (@Prod.instMeasurableSpace Θ Ω _ (ℱ t)) _
      (Function.uncurry fun θ ω => E θ t ω))
    (hE : ∀ θ, IsEProcess ℱ H₀ (E θ)) :
    IsEProcess ℱ H₀ (fun t ω => ∫⁻ θ, E θ t ω ∂π) where
  adapted t := by
    have : IsFiniteMeasure π := ⟨hπ.trans_lt ENNReal.one_lt_top⟩
    exact @Measurable.lintegral_prod_left' Θ Ω _ (ℱ t) π _ _ (hEad t)
  lintegral_stoppedValue_le_one P hP τ hτ hbdd := by
    have : IsFiniteMeasure π := ⟨hπ.trans_lt ENNReal.one_lt_top⟩
    have : SFinite P := hSFin P hP
    have hEm (t : ℕ) : Measurable (Function.uncurry fun θ ω => E θ t ω) :=
      (hEad t).mono (sup_le_sup le_rfl (MeasurableSpace.comap_mono (ℱ.le t))) le_rfl
    have hjoint : Measurable (Function.uncurry fun θ ω => stoppedValue (E θ) τ ω) := by
      intro u hu
      have heq : (Function.uncurry fun θ ω => stoppedValue (E θ) τ ω) ⁻¹' u =
          ⋃ n : ℕ, ((Prod.snd ⁻¹' {ω : Ω | (τ ω).untopA = n}) ∩
            ((Function.uncurry fun θ ω => E θ n ω) ⁻¹' u)) := by
        ext ⟨θ, ω⟩
        simp [stoppedValue]
      rw [heq]
      exact MeasurableSet.iUnion fun n =>
        ((hτ.measurable'.untopA (measurableSet_singleton n)).preimage measurable_snd).inter
          ((hEm n) hu)
    have hsw : ∫⁻ ω, stoppedValue (fun t ω' => ∫⁻ θ, E θ t ω' ∂π) τ ω ∂P =
        ∫⁻ θ, ∫⁻ ω, stoppedValue (E θ) τ ω ∂P ∂π := by
      change ∫⁻ ω, ∫⁻ θ, stoppedValue (E θ) τ ω ∂π ∂P = _
      exact (lintegral_lintegral_swap hjoint.aemeasurable).symm
    rw [hsw]
    calc ∫⁻ θ, ∫⁻ ω, stoppedValue (E θ) τ ω ∂P ∂π
        ≤ ∫⁻ _θ, (1 : ℝ≥0∞) ∂π := lintegral_mono fun θ =>
          (hE θ).lintegral_stoppedValue_le_one P hP τ hτ hbdd
      _ = π univ := by simp
      _ ≤ 1 := hπ

/-! ### General measure-theoretic Ville's inequality -/

/-- **General Ville's maximal inequality (multiplicative form)** [Ville1939]: for any e-process
`E` over a filtration `ℱ : Filtration ℕ m`, any `P ∈ H₀`, and any threshold `c : ℝ≥0∞`,
`c * P {ω | ∃ t : ℕ, c ≤ E t ω} ≤ 1`. -/
theorem IsEProcess.mul_measure_exists_ge_le_one {ℱ : Filtration ℕ m} {H₀ : Set (Measure Ω)}
    {E : ℕ → Ω → ℝ≥0∞} (hE : IsEProcess ℱ H₀ E) {P : Measure Ω} (hP : P ∈ H₀) (c : ℝ≥0∞) :
    c * P {ω | ∃ t : ℕ, c ≤ E t ω} ≤ 1 := by
  let τ : Ω → WithTop ℕ := fun ω => Function.hittingAfter (E · ω) (Ici c) 0
  have hτ : IsStoppingTime ℱ τ := hE.adapted.isStoppingTime_hittingAfter measurableSet_Ici
  set A : ℕ → Set Ω := fun N => {ω | ∃ t ≤ N, c ≤ E t ω}
  have hA_mono : Monotone A := fun m n hmn ω ⟨t, ht, hc⟩ => ⟨t, ht.trans hmn, hc⟩
  have hUnion : {ω | ∃ t : ℕ, c ≤ E t ω} = ⋃ N : ℕ, A N := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion, A]
    exact ⟨fun ⟨t, ht⟩ => ⟨t, t, le_rfl, ht⟩, fun ⟨_, t, _, ht⟩ => ⟨t, ht⟩⟩
  have hstep (N : ℕ) : c * P (A N) ≤ 1 := by
    let τN : Ω → WithTop ℕ := fun ω => min (τ ω) (N : WithTop ℕ)
    have hτN : IsStoppingTime ℱ τN := hτ.min (isStoppingTime_const ℱ N)
    have hE_τN : IsEVariable {P} (stoppedValue E τN) :=
      { aemeasurable := fun Q hQ => by
          obtain rfl := mem_singleton_iff.mp hQ
          exact (measurable_stoppedValue_of_adapted hE.adapted hτN).aemeasurable
        lintegral_le_one := fun Q hQ => by
          obtain rfl : Q = P := mem_singleton_iff.mp hQ
          exact hE.lintegral_stoppedValue_le_one Q hP τN hτN ⟨N, fun _ => min_le_right _ _⟩ }
    have hsub : A N ⊆ {ω | c ≤ stoppedValue E τN ω} := by
      rintro ω ⟨t, htN, hct⟩
      have hex : ∃ j, 0 ≤ j ∧ E j ω ∈ Ici c := ⟨t, Nat.zero_le t, hct⟩
      have hle_t : τ ω ≤ (t : WithTop ℕ) := Function.hittingAfter_le_of_mem (Nat.zero_le t) hct
      have hle_N : τ ω ≤ (N : WithTop ℕ) := hle_t.trans (WithTop.coe_le_coe.mpr htN)
      have hmin : τN ω = τ ω := min_eq_left hle_N
      rw [mem_ofPred_eq, stoppedValue, hmin]
      exact Function.hittingAfter_mem hex
    exact (mul_le_mul_right (measure_mono hsub) c).trans
      (hE_τN.mul_measure_ge_le_one (mem_singleton P) c)
  rw [hUnion, hA_mono.measure_iUnion, ENNReal.mul_iSup]
  exact iSup_le hstep

/-- **General Ville's inequality (level-`α` form)** [Ville1939]: for any e-process `E`, `P ∈ H₀`,
and `α > 0`, `P {ω | ∃ t : ℕ, (ENNReal.ofReal α)⁻¹ ≤ E t ω} ≤ ENNReal.ofReal α`. -/
theorem IsEProcess.measure_exists_ge_inv_le {ℱ : Filtration ℕ m} {H₀ : Set (Measure Ω)}
    {E : ℕ → Ω → ℝ≥0∞} (hE : IsEProcess ℱ H₀ E) {P : Measure Ω} (hP : P ∈ H₀)
    {α : ℝ} (hα : 0 < α) :
    P {ω | ∃ t : ℕ, (ENNReal.ofReal α)⁻¹ ≤ E t ω} ≤ ENNReal.ofReal α := by
  have hpos : ENNReal.ofReal α ≠ 0 := (ENNReal.ofReal_pos.mpr hα).ne'
  have hm := hE.mul_measure_exists_ge_le_one hP (ENNReal.ofReal α)⁻¹
  calc P {ω | ∃ t : ℕ, (ENNReal.ofReal α)⁻¹ ≤ E t ω}
      = ENNReal.ofReal α *
          ((ENNReal.ofReal α)⁻¹ * P {ω | ∃ t : ℕ, (ENNReal.ofReal α)⁻¹ ≤ E t ω}) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel hpos ENNReal.ofReal_ne_top, one_mul]
    _ ≤ ENNReal.ofReal α * 1 := mul_le_mul_right hm _
    _ = ENNReal.ofReal α := mul_one _

/-- Real-valued Ville's inequality [Ville1939] for null measures `P ∈ H₀` and `α > 0`. -/
theorem IsEProcess.measureReal_exists_ge_inv_le {ℱ : Filtration ℕ m} {H₀ : Set (Measure Ω)}
    {E : ℕ → Ω → ℝ≥0∞} (hE : IsEProcess ℱ H₀ E) {P : Measure Ω} (hP : P ∈ H₀)
    {α : ℝ} (hα : 0 < α) :
    P.real {ω | ∃ t : ℕ, (ENNReal.ofReal α)⁻¹ ≤ E t ω} ≤ α := by
  rw [measureReal_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hE.measure_exists_ge_inv_le hP hα)).trans_eq
    (ENNReal.toReal_ofReal hα.le)

end EProcessCore

/-! ### Reuse bridge to discrete `seqProcess` test supermartingales (`Freedman.lean`) -/

section SeqProcessBridge

open Cslib.Probability.PMF

variable {α : Type*}

/-- A discrete **test supermartingale** along a family of `seqProcess` transition kernels `steps`:
initial value `Z 0 Fin.elim0 ≤ 1` and conditional expectation at most `Z k h` on every supported
prefix `h` for every kernel `step ∈ steps`. -/
structure IsSeqTestSupermartingale (steps : Set (∀ t : ℕ, (Fin t → α) → PMF α))
    (Z : ∀ k : ℕ, (Fin k → α) → ℝ≥0∞) : Prop where
  init_le_one : Z 0 Fin.elim0 ≤ 1
  step_le : ∀ step ∈ steps, ∀ k : ℕ, ∀ h ∈ (seqProcess step k).support,
    ∑' x : α, step k h x * Z (k + 1) (Fin.snoc h x) ≤ Z k h

/-- **Discrete Ville's inequality for `seqProcess` test supermartingales** (reusing
`Cslib.Probability.PMF.seqProcess_ville_le` directly): for every kernel `step ∈ steps`, horizon
`n`, and threshold `c : ℝ≥0∞`,
`(seqProcess step n).toOuterMeasure {h | ∃ (k ≤ n), c ≤ Z k (Fin.take k hk h)} * c ≤ 1`. -/
theorem IsSeqTestSupermartingale.ville_le {steps : Set (∀ t : ℕ, (Fin t → α) → PMF α)}
    {Z : ∀ k : ℕ, (Fin k → α) → ℝ≥0∞} (hZ : IsSeqTestSupermartingale steps Z)
    {step : ∀ t : ℕ, (Fin t → α) → PMF α} (hstep : step ∈ steps) (n : ℕ) (c : ℝ≥0∞) :
    (seqProcess step n).toOuterMeasure
        {h : Fin n → α | ∃ (k : ℕ) (hk : k ≤ n), c ≤ Z k (Fin.take k hk h)} * c ≤ 1 :=
  (seqProcess_ville_le step Z n (fun k _ h hh => hZ.step_le step hstep k h hh) c).trans
    hZ.init_le_one

/-- Level-`γ` real-valued Ville bound for discrete `seqProcess` test supermartingales, derived
directly from `Cslib.Probability.PMF.seqProcess_ville_le`. -/
theorem IsSeqTestSupermartingale.ville_toReal_le {steps : Set (∀ t : ℕ, (Fin t → α) → PMF α)}
    {Z : ∀ k : ℕ, (Fin k → α) → ℝ≥0∞} (hZ : IsSeqTestSupermartingale steps Z)
    {step : ∀ t : ℕ, (Fin t → α) → PMF α} (hstep : step ∈ steps) (n : ℕ)
    {γ : ℝ} (hγ : 0 < γ) :
    ((seqProcess step n).toOuterMeasure
        {h : Fin n → α | ∃ (k : ℕ) (hk : k ≤ n),
          (ENNReal.ofReal γ)⁻¹ ≤ Z k (Fin.take k hk h)}).toReal ≤ γ := by
  have hpos : ENNReal.ofReal γ ≠ 0 := (ENNReal.ofReal_pos.mpr hγ).ne'
  have hv := hZ.ville_le hstep n (ENNReal.ofReal γ)⁻¹
  have hle : (seqProcess step n).toOuterMeasure
      {h : Fin n → α | ∃ (k : ℕ) (hk : k ≤ n),
        (ENNReal.ofReal γ)⁻¹ ≤ Z k (Fin.take k hk h)} ≤ ENNReal.ofReal γ := by
    calc _ = ((seqProcess step n).toOuterMeasure _ * (ENNReal.ofReal γ)⁻¹) * ENNReal.ofReal γ := by
            rw [mul_assoc, ENNReal.inv_mul_cancel hpos ENNReal.ofReal_ne_top, mul_one]
      _ ≤ 1 * ENNReal.ofReal γ := mul_le_mul_left hv _
      _ = ENNReal.ofReal γ := one_mul _
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq (ENNReal.toReal_ofReal hγ.le)

end SeqProcessBridge

/-! ### Anytime-valid confidence sequences -/

section ConfidenceSequences

variable {Ω Θ : Type*} {m : MeasurableSpace Ω}

/-- A sequence of random sets `C : ℕ → Ω → Set Θ` is an **anytime-valid `(1 - α)`-confidence
sequence** for a parameter-indexed family of models `H : Θ → Set (Measure Ω)` if for every true
parameter `θ` and every `P ∈ H θ`, the miscoverage probability `P {ω | ∃ t, θ ∉ C t ω}` is at
most `ENNReal.ofReal α`. -/
@[expose]
def IsConfidenceSequence (H : Θ → Set (Measure Ω)) (α : ℝ) (C : ℕ → Ω → Set Θ) : Prop :=
  ∀ θ : Θ, ∀ P ∈ H θ, P {ω | ∃ t : ℕ, θ ∉ C t ω} ≤ ENNReal.ofReal α

/-- Canonical confidence sequence obtained by inverting a parameter-indexed family of e-processes
`E : Θ → ℕ → Ω → ℝ≥0∞` at level `α`: `C t ω = {θ | E θ t ω < (ENNReal.ofReal α)⁻¹}`. -/
@[expose]
def eProcessConfidenceSeq (E : Θ → ℕ → Ω → ℝ≥0∞) (α : ℝ) (t : ℕ) (ω : Ω) : Set Θ :=
  {θ | E θ t ω < (ENNReal.ofReal α)⁻¹}

omit m in
/-- Membership characterization for `eProcessConfidenceSeq`. -/
@[simp, scoped grind =]
theorem mem_eProcessConfidenceSeq {E : Θ → ℕ → Ω → ℝ≥0∞} {α : ℝ} {t : ℕ} {ω : Ω} {θ : Θ} :
    θ ∈ eProcessConfidenceSeq E α t ω ↔ E θ t ω < (ENNReal.ofReal α)⁻¹ :=
  Iff.rfl

/-- **Anytime-valid confidence sequence by e-process inversion:** if `E θ` is an e-process for
`H θ` at every parameter `θ : Θ`, then `eProcessConfidenceSeq E α` is a valid `(1 - α)`-confidence
sequence for all `α > 0`. -/
theorem isConfidenceSequence_eProcessConfidenceSeq {ℱ : Filtration ℕ m}
    {H : Θ → Set (Measure Ω)} {E : Θ → ℕ → Ω → ℝ≥0∞}
    (hE : ∀ θ, IsEProcess ℱ (H θ) (E θ)) {α : ℝ} (hα : 0 < α) :
    IsConfidenceSequence H α (eProcessConfidenceSeq E α) := by
  intro θ P hP
  have heq : {ω | ∃ t : ℕ, θ ∉ eProcessConfidenceSeq E α t ω} =
      {ω | ∃ t : ℕ, (ENNReal.ofReal α)⁻¹ ≤ E θ t ω} := by
    ext ω
    simp [eProcessConfidenceSeq]
  rw [heq]
  exact (hE θ).measure_exists_ge_inv_le hP hα

/-- **Uniform time-simultaneous coverage guarantee:** under every probability measure `P ∈ H θ`,
the inverted e-process confidence sequence covers `θ` simultaneously at all times `t : ℕ` with
probability at least `1 - α`. -/
theorem measureReal_forall_mem_eProcessConfidenceSeq_ge {ℱ : Filtration ℕ m}
    {H : Θ → Set (Measure Ω)} {E : Θ → ℕ → Ω → ℝ≥0∞}
    (hE : ∀ θ, IsEProcess ℱ (H θ) (E θ)) {α : ℝ} (hα : 0 < α)
    {θ : Θ} {P : Measure Ω} (hP : P ∈ H θ) [IsProbabilityMeasure P] :
    1 - α ≤ P.real {ω | ∀ t : ℕ, θ ∈ eProcessConfidenceSeq E α t ω} := by
  set bad : Set Ω := {ω | ∃ t : ℕ, (ENNReal.ofReal α)⁻¹ ≤ E θ t ω}
  have hbad_meas : MeasurableSet bad := by
    have hbad_eq : bad = ⋃ t : ℕ, E θ t ⁻¹' Ici (ENNReal.ofReal α)⁻¹ := by
      ext ω
      simp [bad]
    rw [hbad_eq]
    exact MeasurableSet.iUnion fun t => ((hE θ).adapted.measurable (i := t)) measurableSet_Ici
  have hcompl : {ω | ∀ t : ℕ, θ ∈ eProcessConfidenceSeq E α t ω} = badᶜ := by
    ext ω
    simp [bad, eProcessConfidenceSeq]
  rw [hcompl, probReal_compl_eq_one_sub hbad_meas]
  linarith [(hE θ).measureReal_exists_ge_inv_le hP hα]

end ConfidenceSequences

/-! ### Normal-mixture sub-Gaussian e-process and concrete Hoeffding confidence sequence -/

section SubGaussianMixture

/-- Exponential sub-Gaussian test process for a real observation sequence `X : ℕ → Ω → ℝ`,
candidate mean `μ`, sub-Gaussian scale `σ`, and Laplace parameter `l : ℝ`. -/
@[expose]
noncomputable def subGaussianExpProcess {Ω : Type*} (X : ℕ → Ω → ℝ) (μ σ l : ℝ)
    (t : ℕ) (ω : Ω) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (l * (∑ k ∈ Finset.range t, (X k ω - μ)) -
    l ^ 2 * σ ^ 2 * (t : ℝ) / 2))

/-- Closed-form **normal-mixture e-process** [Robbins1970], [HowardRamdasMcAuliffeSekhon2021]
obtained by integrating `subGaussianExpProcess X μ σ l` against `l ~ gaussianReal 0 v₀`:
`(1 + v₀ σ² t)^(-1/2) * exp (v₀ (∑_{k < t} (X_k - μ))² / (2 (1 + v₀ σ² t)))`. -/
@[expose]
noncomputable def normalMixtureEProcess {Ω : Type*} (X : ℕ → Ω → ℝ) (μ σ : ℝ) (v₀ : ℝ≥0)
    (t : ℕ) (ω : Ω) : ℝ≥0∞ :=
  ENNReal.ofReal ((Real.sqrt (1 + (v₀ : ℝ) * σ ^ 2 * (t : ℝ)))⁻¹ *
    Real.exp ((v₀ : ℝ) * (∑ k ∈ Finset.range t, (X k ω - μ)) ^ 2 /
      (2 * (1 + (v₀ : ℝ) * σ ^ 2 * (t : ℝ)))))

/-- Anytime-valid sum-deviation radius of the normal-mixture sub-Gaussian confidence sequence:
`√(((1 + v₀ σ² t) / v₀) * log ((1 + v₀ σ² t) / α²))`. -/
@[expose]
noncomputable def normalMixtureRadius (σ : ℝ) (v₀ : ℝ≥0) (α : ℝ) (t : ℕ) : ℝ :=
  Real.sqrt (((1 + (v₀ : ℝ) * σ ^ 2 * (t : ℝ)) / (v₀ : ℝ)) *
    Real.log ((1 + (v₀ : ℝ) * σ ^ 2 * (t : ℝ)) / α ^ 2))

/-- At `t = 0`, `subGaussianExpProcess` equals `1`. -/
@[simp, scoped grind =]
theorem subGaussianExpProcess_zero {Ω : Type*} (X : ℕ → Ω → ℝ) (μ σ l : ℝ) (ω : Ω) :
    subGaussianExpProcess X μ σ l 0 ω = 1 := by
  simp [subGaussianExpProcess]

/-- At `t = 0`, `normalMixtureEProcess` equals `1`. -/
@[simp, scoped grind =]
theorem normalMixtureEProcess_zero {Ω : Type*} (X : ℕ → Ω → ℝ) (μ σ : ℝ) (v₀ : ℝ≥0) (ω : Ω) :
    normalMixtureEProcess X μ σ v₀ 0 ω = 1 := by
  simp [normalMixtureEProcess]

/-- Exact Gaussian mixture integral identity: integrating `exp (l S - l² V / 2)` against
`gaussianReal 0 v₀` (`v₀ > 0`, `V ≥ 0`) evaluates to
`(1 + v₀ V)^(-1/2) * exp (v₀ S² / (2 (1 + v₀ V)))`. -/
theorem lintegral_gaussianReal_exp_quadratic {v₀ : ℝ≥0} (hv₀ : 0 < v₀)
    {V : ℝ} (hV : 0 ≤ V) (S : ℝ) :
    ∫⁻ l : ℝ, ENNReal.ofReal (Real.exp (l * S - l ^ 2 * V / 2)) ∂gaussianReal 0 v₀ =
      ENNReal.ofReal ((Real.sqrt (1 + (v₀ : ℝ) * V))⁻¹ *
        Real.exp ((v₀ : ℝ) * S ^ 2 / (2 * (1 + (v₀ : ℝ) * V)))) := by
  have hv_pos : (0 : ℝ) < (v₀ : ℝ) := NNReal.coe_pos.mpr hv₀
  have hden_pos : 0 < 1 + (v₀ : ℝ) * V := by positivity
  set b : ℝ := (1 + (v₀ : ℝ) * V) / (2 * (v₀ : ℝ))
  have hb_pos : 0 < b := by positivity
  set c : ℝ := (v₀ : ℝ) * S / (1 + (v₀ : ℝ) * V)
  have hpt (l : ℝ) :
      gaussianPDF 0 v₀ l * ENNReal.ofReal (Real.exp (l * S - l ^ 2 * V / 2)) =
        ENNReal.ofReal (((Real.sqrt (2 * Real.pi * (v₀ : ℝ)))⁻¹ *
            Real.exp ((v₀ : ℝ) * S ^ 2 / (2 * (1 + (v₀ : ℝ) * V)))) *
          Real.exp (-b * (l - c) ^ 2)) := by
    rw [gaussianPDF, gaussianPDFReal, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hexp : -(l - 0) ^ 2 / (2 * (v₀ : ℝ)) + (l * S - l ^ 2 * V / 2) =
        (v₀ : ℝ) * S ^ 2 / (2 * (1 + (v₀ : ℝ) * V)) + (-b * (l - c) ^ 2) := by
      dsimp only [b, c]
      field_simp [hv_pos.ne', hden_pos.ne']
      ring
    rw [mul_assoc, ← Real.exp_add, hexp, Real.exp_add, ← mul_assoc]
  rw [gaussianReal_of_var_ne_zero 0 hv₀.ne',
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 v₀) (by fun_prop)]
  simp only [Pi.mul_apply, hpt]
  have hint : Integrable (fun l : ℝ => Real.exp (-b * (l - c) ^ 2)) volume :=
    (integrable_exp_neg_mul_sq hb_pos).comp_sub_right c
  rw [← ofReal_integral_eq_lintegral_ofReal (hint.const_mul _) (ae_of_all _ fun _ => by positivity),
    integral_const_mul, integral_sub_right_eq_self (fun u : ℝ => Real.exp (-b * u ^ 2)) c,
    integral_gaussian]
  congr 1
  have hsqrt : Real.sqrt (Real.pi / b) =
      Real.sqrt (2 * Real.pi * (v₀ : ℝ)) / Real.sqrt (1 + (v₀ : ℝ) * V) := by
    rw [← Real.sqrt_div (by positivity)]
    congr 1
    dsimp only [b]
    field_simp [hv_pos.ne', hden_pos.ne']
  rw [hsqrt]
  have hpos_s1 : 0 < Real.sqrt (2 * Real.pi * (v₀ : ℝ)) := by positivity
  have hpos_s2 : 0 < Real.sqrt (1 + (v₀ : ℝ) * V) := by positivity
  field_simp [hpos_s1.ne', hpos_s2.ne']

/-- For conditionally `σ²`-sub-Gaussian increments with mean `μ`, `subGaussianExpProcess X μ σ l`
is an e-process for every Laplace parameter `l : ℝ`. -/
theorem isEProcess_subGaussianExpProcess {Ω : Type*} {m : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m} {H₀ : Set (Measure Ω)} (hH : ∀ P ∈ H₀, P univ ≤ 1)
    {X : ℕ → Ω → ℝ} (hXm : ∀ k, Measurable[ℱ (k + 1)] (X k)) (μ σ l : ℝ)
    (hsubg : ∀ P ∈ H₀, ∀ k s, MeasurableSet[ℱ k] s →
      ∫⁻ ω in s, ENNReal.ofReal (Real.exp (l * (X k ω - μ))) ∂P ≤
        ENNReal.ofReal (Real.exp (l ^ 2 * σ ^ 2 / 2)) * P s) :
    IsEProcess ℱ H₀ (subGaussianExpProcess X μ σ l) := by
  let Y : ℕ → Ω → ℝ≥0∞ := fun k ω =>
    ENNReal.ofReal (Real.exp (l * (X k ω - μ) - l ^ 2 * σ ^ 2 / 2))
  have hYm (k : ℕ) : Measurable[ℱ (k + 1)] (Y k) :=
    ((((hXm k).sub measurable_const).const_mul l).sub measurable_const).exp.ennreal_ofReal
  have hYcond : ∀ P ∈ H₀, ∀ k s, MeasurableSet[ℱ k] s → ∫⁻ ω in s, Y k ω ∂P ≤ P s := by
    intro P hP k s hs
    have hfac : ∀ ω, Y k ω = ENNReal.ofReal (Real.exp (-(l ^ 2 * σ ^ 2 / 2))) *
        ENNReal.ofReal (Real.exp (l * (X k ω - μ))) := fun ω => by
      dsimp only [Y]
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      congr 2; ring
    simp_rw [hfac]
    rw [lintegral_const_mul _ (by
      have hm := (hXm k).mono (ℱ.le (k + 1)) le_rfl
      fun_prop)]
    calc ENNReal.ofReal (Real.exp (-(l ^ 2 * σ ^ 2 / 2))) *
            ∫⁻ ω in s, ENNReal.ofReal (Real.exp (l * (X k ω - μ))) ∂P
        ≤ ENNReal.ofReal (Real.exp (-(l ^ 2 * σ ^ 2 / 2))) *
            (ENNReal.ofReal (Real.exp (l ^ 2 * σ ^ 2 / 2)) * P s) :=
          mul_le_mul_right (hsubg P hP k s hs) _
      _ = P s := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
          simp
  have hprod := isEProcess_finset_prod_of_cond_le hH hYm hYcond
  have heq : (fun t ω => ∏ k ∈ Finset.range t, Y k ω) = subGaussianExpProcess X μ σ l := by
    ext t ω
    dsimp only [Y, subGaussianExpProcess]
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Finset.prod_range_succ, ih, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
        Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
      congr 2; ring
  exact heq ▸ hprod

/-- **Closed-form normal-mixture sub-Gaussian e-process:** if `X` has conditionally
`σ²`-sub-Gaussian increments with mean `μ`, then `normalMixtureEProcess X μ σ v₀` is an e-process
for every prior variance `v₀ > 0`. -/
theorem isEProcess_normalMixture {Ω : Type*} {m : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m} {H₀ : Set (Measure Ω)} (hH : ∀ P ∈ H₀, P univ ≤ 1)
    {X : ℕ → Ω → ℝ} (hXm : ∀ k, Measurable[ℱ (k + 1)] (X k)) (μ σ : ℝ) {v₀ : ℝ≥0} (hv₀ : 0 < v₀)
    (hsubg : ∀ l : ℝ, ∀ P ∈ H₀, ∀ k s, MeasurableSet[ℱ k] s →
      ∫⁻ ω in s, ENNReal.ofReal (Real.exp (l * (X k ω - μ))) ∂P ≤
        ENNReal.ofReal (Real.exp (l ^ 2 * σ ^ 2 / 2)) * P s) :
    IsEProcess ℱ H₀ (normalMixtureEProcess X μ σ v₀) := by
  have hsum_m (t : ℕ) : Measurable[ℱ t] (fun ω => ∑ k ∈ Finset.range t, (X k ω - μ)) :=
    Finset.measurable_sum (Finset.range t) fun k hk =>
      ((hXm k).mono (ℱ.mono (Nat.succ_le_of_lt (Finset.mem_range.mp hk))) le_rfl).sub
        measurable_const
  have hEad (t : ℕ) :
      @Measurable (ℝ × Ω) ℝ≥0∞ (@Prod.instMeasurableSpace ℝ Ω _ (ℱ t)) _
        (Function.uncurry fun l ω => subGaussianExpProcess X μ σ l t ω) := by
    let _ : MeasurableSpace Ω := ℱ t
    have h1 : Measurable (fun p : ℝ × Ω => p.1 * (∑ k ∈ Finset.range t, (X k p.2 - μ))) :=
      measurable_fst.mul ((hsum_m t).comp measurable_snd)
    have h2 : Measurable (fun p : ℝ × Ω => p.1 ^ 2 * σ ^ 2 * (t : ℝ) / 2) :=
      (((measurable_fst.pow_const 2).mul measurable_const).mul measurable_const).div_const 2
    exact (h1.sub h2).exp.ennreal_ofReal
  have hSFin : ∀ P ∈ H₀, SFinite P := fun P hP => by
    have : IsFiniteMeasure P := ⟨(hH P hP).trans_lt ENNReal.one_lt_top⟩
    infer_instance
  have hmix := IsEProcess.lintegral_mixture (π := gaussianReal 0 v₀) (by simp) hSFin hEad
    fun l => isEProcess_subGaussianExpProcess hH hXm μ σ l (hsubg l)
  have heq : (fun t ω => ∫⁻ l, subGaussianExpProcess X μ σ l t ω ∂gaussianReal 0 v₀) =
      normalMixtureEProcess X μ σ v₀ := by
    ext t ω
    have hV : 0 ≤ σ ^ 2 * (t : ℝ) := by positivity
    have h1 := lintegral_gaussianReal_exp_quadratic hv₀ hV (∑ k ∈ Finset.range t, (X k ω - μ))
    simpa only [subGaussianExpProcess, normalMixtureEProcess, mul_assoc] using h1
  exact heq ▸ hmix

/-- Exact inversion of the normal-mixture e-process: for `0 < α` and `0 < v₀`,
`μ ∈ eProcessConfidenceSeq (fun μ => normalMixtureEProcess X μ σ v₀) α t ω` holds if and only if
`|∑_{k < t} (X k ω - μ)| < normalMixtureRadius σ v₀ α t`. -/
theorem mem_eProcessConfidenceSeq_normalMixture_iff {Ω : Type*} (X : ℕ → Ω → ℝ) (σ : ℝ)
    {v₀ : ℝ≥0} (hv₀ : 0 < v₀) {α : ℝ} (hα0 : 0 < α) (t : ℕ) (ω : Ω) (μ : ℝ) :
    μ ∈ eProcessConfidenceSeq (fun μ' => normalMixtureEProcess X μ' σ v₀) α t ω ↔
      |∑ k ∈ Finset.range t, (X k ω - μ)| < normalMixtureRadius σ v₀ α t := by
  set S : ℝ := ∑ k ∈ Finset.range t, (X k ω - μ)
  set D : ℝ := 1 + (v₀ : ℝ) * σ ^ 2 * (t : ℝ)
  have hv_pos : (0 : ℝ) < (v₀ : ℝ) := NNReal.coe_pos.mpr hv₀
  have hD_pos : 0 < D := by positivity
  rw [mem_eProcessConfidenceSeq, normalMixtureEProcess, ← ENNReal.ofReal_inv_of_pos hα0,
    ENNReal.ofReal_lt_ofReal_iff (inv_pos.mpr hα0), normalMixtureRadius]
  have hstep1 :
      (Real.sqrt D)⁻¹ * Real.exp ((v₀ : ℝ) * S ^ 2 / (2 * D)) < α⁻¹ ↔
        Real.exp ((v₀ : ℝ) * S ^ 2 / (2 * D)) < Real.sqrt D / α := by
    rw [inv_mul_lt_iff₀ (Real.sqrt_pos.mpr hD_pos), ← div_eq_mul_inv]
  have hstep2 :
      Real.exp ((v₀ : ℝ) * S ^ 2 / (2 * D)) < Real.sqrt D / α ↔
        (v₀ : ℝ) * S ^ 2 / (2 * D) < Real.log (Real.sqrt D / α) :=
    (Real.lt_log_iff_exp_lt (div_pos (Real.sqrt_pos.mpr hD_pos) hα0)).symm
  have hlog_eq : Real.log (Real.sqrt D / α) = Real.log (D / α ^ 2) / 2 := by
    rw [Real.log_div (Real.sqrt_pos.mpr hD_pos).ne' hα0.ne', Real.log_sqrt hD_pos.le,
      Real.log_div hD_pos.ne' (sq_pos_of_pos hα0).ne', Real.log_pow]
    push_cast; ring
  have hstep3 :
      (v₀ : ℝ) * S ^ 2 / (2 * D) < Real.log (D / α ^ 2) / 2 ↔
        S ^ 2 < D / (v₀ : ℝ) * Real.log (D / α ^ 2) := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2),
      div_mul_eq_mul_div, lt_div_iff₀ hv_pos]
    constructor <;> intro h <;> nlinarith
  have hstep4 :
      S ^ 2 < D / (v₀ : ℝ) * Real.log (D / α ^ 2) ↔
        |S| < Real.sqrt (D / (v₀ : ℝ) * Real.log (D / α ^ 2)) := by
    rw [← Real.sqrt_sq_eq_abs S, Real.sqrt_lt_sqrt_iff (sq_nonneg S)]
  exact hstep1.trans (hstep2.trans (by rw [hlog_eq]; exact hstep3.trans hstep4))

/-- Canonical coordinate prefix filtration on the infinite stream space `ℕ → α`:
`prefixFiltration α t = ⨆ k < t, comap (· k)`. -/
@[expose]
def prefixFiltration (α : Type*) [MeasurableSpace α] :
    Filtration ℕ (inferInstance : MeasurableSpace (ℕ → α)) where
  seq t := ⨆ k : {k : ℕ // k < t}, MeasurableSpace.comap (fun ω : ℕ → α => ω k.val) inferInstance
  mono' _ _ h := iSup_le fun ⟨k, hk⟩ =>
    le_iSup_of_le ⟨k, Nat.lt_of_lt_of_le hk h⟩ le_rfl
  le' _ := iSup_le fun k => (measurable_pi_apply k.val).comap_le

/-- Coordinate `k` is measurable at step `k + 1` of `prefixFiltration`. -/
theorem measurable_eval_prefixFiltration (α : Type*) [MeasurableSpace α] (k : ℕ) :
    Measurable[prefixFiltration α (k + 1)] (fun ω : ℕ → α => ω k) :=
  Measurable.of_comap_le (le_iSup_of_le ⟨k, Nat.lt_succ_self k⟩ le_rfl)

/-- Under an infinite product `Measure.infinitePi (fun _ => D)`, any event in `prefixFiltration α k`
is independent of the `k`-th coordinate `ω ↦ ω k`. -/
theorem indep_prefixFiltration_eval_infinitePi {α : Type*} [MeasurableSpace α]
    (D : Measure α) [IsProbabilityMeasure D] (k : ℕ) :
    Indep (prefixFiltration α k) (MeasurableSpace.comap (fun ω : ℕ → α => ω k) inferInstance)
      (Measure.infinitePi fun _ : ℕ => D) := by
  have hind : iIndep (fun n : ℕ => MeasurableSpace.comap (fun ω : ℕ → α => ω n) inferInstance)
      (Measure.infinitePi fun _ : ℕ => D) :=
    iIndepFun_infinitePi (X := fun (_ : ℕ) (x : α) => x) fun _ => measurable_id
  have hsub := indep_iSup_of_disjoint (S := {n : ℕ | n < k}) (T := {k})
    (fun _ => (measurable_pi_apply _).comap_le) hind
    (Set.disjoint_singleton_right.mpr (lt_irrefl k))
  simpa only [prefixFiltration, iSup_singleton, iSup_subtype, Set.mem_ofPred_eq] using hsub

/-- **Concrete anytime-valid Hoeffding confidence sequence on `Measure.infinitePi`**
[Hoeffding1963], [Robbins1970], [HowardRamdasMcAuliffeSekhon2021]: for any probability measure `D`
on `ℝ` supported on `[0, 1]` (`∀ᵐ x ∂D, x ∈ Icc 0 1`), prior variance `v₀ > 0`, and level `α > 0`,
under `P = Measure.infinitePi (fun _ : ℕ => D)` the cumulative deviations satisfy
`|∑_{k < t} (ω k - ∫ x, x ∂D)| < normalMixtureRadius (1 / 2) v₀ α t` simultaneously for all
`t : ℕ` with probability at least `1 - α`. -/
theorem hoeffding_confidenceSequence_infinitePi {D : Measure ℝ} [IsProbabilityMeasure D]
    (hD01 : ∀ᵐ x ∂D, x ∈ Icc (0 : ℝ) 1) {v₀ : ℝ≥0} (hv₀ : 0 < v₀) {α : ℝ} (hα0 : 0 < α) :
    1 - α ≤ (Measure.infinitePi fun _ : ℕ => D).real
      {ω : ℕ → ℝ | ∀ t : ℕ,
        |∑ k ∈ Finset.range t, (ω k - ∫ x, x ∂D)| < normalMixtureRadius (1 / 2) v₀ α t} := by
  set P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ => D
  set μ : ℝ := ∫ x, x ∂D
  have hsubg_D : HasSubgaussianMGF (fun x : ℝ => x - μ) ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2) D :=
    hasSubgaussianMGF_of_mem_Icc aemeasurable_id hD01
  have hcond (l : ℝ) (k : ℕ) (s : Set (ℕ → ℝ)) (hs : MeasurableSet[prefixFiltration ℝ k] s) :
      ∫⁻ ω in s, ENNReal.ofReal (Real.exp (l * (ω k - μ))) ∂P ≤
        ENNReal.ofReal (Real.exp (l ^ 2 * (1 / 2 : ℝ) ^ 2 / 2)) * P s := by
    have hs0 : MeasurableSet s := (prefixFiltration ℝ).le k s hs
    have hfk : Measurable[MeasurableSpace.comap (fun ω : ℕ → ℝ => ω k) inferInstance]
        (fun ω : ℕ → ℝ => ENNReal.ofReal (Real.exp (l * (ω k - μ)))) := by
      have hg : Measurable (fun x : ℝ => ENNReal.ofReal (Real.exp (l * (x - μ)))) :=
        ((measurable_id.sub measurable_const).const_mul l).exp.ennreal_ofReal
      exact hg.comp (Measurable.of_comap_le le_rfl)
    have hind := indep_prefixFiltration_eval_infinitePi D k
    rw [← lintegral_indicator hs0]
    have heq_ind : s.indicator (fun ω : ℕ → ℝ => ENNReal.ofReal (Real.exp (l * (ω k - μ)))) =
        fun ω => s.indicator (fun _ => (1 : ℝ≥0∞)) ω *
          ENNReal.ofReal (Real.exp (l * (ω k - μ))) := by
      ext ω; by_cases hω : ω ∈ s <;> simp [hω]
    rw [heq_ind, lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace
      ((prefixFiltration ℝ).le k) ((measurable_pi_apply k).comap_le) hind
      (measurable_const.indicator hs) hfk,
      lintegral_indicator hs0, lintegral_const, one_mul, Measure.restrict_apply_univ, mul_comm]
    refine mul_le_mul_left ?_ (P s)
    have hmp : MeasurePreserving (fun ω : ℕ → ℝ => ω k) P D :=
      measurePreserving_eval_infinitePi (fun _ : ℕ => D) k
    change ∫⁻ ω, (fun x : ℝ => ENNReal.ofReal (Real.exp (l * (x - μ)))) (ω k) ∂P ≤ _
    rw [hmp.lintegral_comp (by fun_prop : Measurable fun x : ℝ =>
      ENNReal.ofReal (Real.exp (l * (x - μ))))]
    rw [← ofReal_integral_eq_lintegral_ofReal (hsubg_D.integrable_exp_mul l)
      (ae_of_all _ fun _ => (Real.exp_pos _).le)]
    refine ENNReal.ofReal_le_ofReal ((hsubg_D.mgf_le l).trans_eq (congrArg Real.exp ?_))
    simp only [sub_zero, nnNorm_one, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_one,
      NNReal.coe_ofNat]
    ring
  have hE : ∀ μ' : ℝ, IsEProcess (prefixFiltration ℝ)
      {Q : Measure (ℕ → ℝ) | Q = (Measure.infinitePi fun _ => D) ∧ μ' = μ}
      (normalMixtureEProcess (fun k ω => ω k) μ' (1 / 2) v₀) := by
    intro μ'
    refine isEProcess_normalMixture (fun Q hQ => by rw [hQ.1]; simp)
      (measurable_eval_prefixFiltration ℝ) μ' (1 / 2) hv₀ fun l Q hQ k s hs => ?_
    rcases hQ with ⟨rfl, rfl⟩
    exact hcond l k s hs
  have hcov := measureReal_forall_mem_eProcessConfidenceSeq_ge hE hα0 (θ := μ) (P := P) ⟨rfl, rfl⟩
  refine hcov.trans_eq (congrArg P.real ?_)
  ext ω
  simp only [mem_ofPred_eq, mem_eProcessConfidenceSeq_normalMixture_iff _ _ hv₀ hα0]

end SubGaussianMixture

/-! ### Non-vacuity and concrete witnesses -/

private example {D : Measure ℝ} [IsProbabilityMeasure D] (hD : ∀ᵐ x ∂D, x ∈ Icc (0 : ℝ) 1) :
    (19 / 20 : ℝ) ≤ (Measure.infinitePi fun _ : ℕ => D).real
      {ω : ℕ → ℝ | ∀ t : ℕ,
        |∑ k ∈ Finset.range t, (ω k - ∫ x, x ∂D)| < normalMixtureRadius (1 / 2) 1 (1 / 20) t} := by
  have h := hoeffding_confidenceSequence_infinitePi hD (v₀ := 1) one_pos (α := 1 / 20)
    (by norm_num)
  linarith

end Cslib.Probability.AnytimeValid
