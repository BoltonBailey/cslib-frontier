/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Process.Filtration
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.Linarith

/-!
# E-variables, p-to-e calibrators, and e-value merging

Formalizes the foundational theory of e-variables, p-to-e calibration, admissibility, and e-value
merging [VovkWang2021], [RamdasGrunwaldVovkShafer2023]:

1. **E-variables and p-variables (`IsEVariable`, `IsRealEVariable`, `IsPVariable`):**
   - An extended nonnegative random variable `E : Ω → ℝ≥0∞` is an **e-variable** for a composite
     null hypothesis `H₀ : Set (Measure Ω)` if `E` is `P`-a.e. measurable and `∫⁻ ω, E ω ∂P ≤ 1`
     for every `P ∈ H₀`.
   - `IsRealEVariable` provides the real-valued bridge (`0 ≤ᵐ[P] E` and
     `∫⁻ ω, ENNReal.ofReal (E ω) ∂P ≤ 1`, equivalent to `0 ≤ᵐ[P] E`, `Integrable E P`, and
     `∫ ω, E ω ∂P ≤ 1`).
   - **Markov / e-to-p validity** (`IsEVariable.measure_ge_inv_le`,
     `IsEVariable.eToP_isPVariable`):
     `P {ω | (ENNReal.ofReal α)⁻¹ ≤ E ω} ≤ ENNReal.ofReal α` for all `P ∈ H₀` and `α > 0`, and
     `eToP E ω = (min 1 (E ω)⁻¹).toReal` is a valid p-variable (`IsPVariable H₀ (eToP E)`).
2. **P-to-e calibrators and Vovk–Wang admissibility (`IsCalibrator`, `IsAdmissibleCalibrator`,
   `vovkWangCalibrator`):**
   - Every antitone measurable calibrator `f : ℝ → ℝ≥0∞` vanishing on `(1, ∞)` with
     `∫⁻ u in Set.Ioc 0 1, f u ≤ 1` maps every valid p-variable `p` to a valid e-variable `f ∘ p`
     (`IsCalibrator.comp_isPVariable`).
   - The **Vovk–Wang power calibrators** `vovkWangCalibrator κ p = κ * p ^ (κ - 1)` for
     `κ ∈ (0, 1)` are valid calibrators (`isCalibrator_vovkWang`) and are **admissible**
     (`isAdmissibleCalibrator_vovkWang`), proved via the general characterization of admissible
     calibrators ([VovkWang2021], arXiv:1912.06116v4, §2, Proposition 2.1, p. 3: left-continuous on
     `(0, 1]`, `f 0 = ⊤`, and `∫⁻ u in Set.Ioc 0 1, f u = 1`,
     `IsCalibrator.admissible_of_leftContinuous`).
   - Calibrators are closed under finite and countable convex mixtures (`IsCalibrator.finset_sum`,
     `IsCalibrator.tsum`).
3. **E-value merging:**
   - **Arbitrary-dependence arithmetic averaging** (`IsEVariable.finset_sum`,
     `IsEVariable.convex_combo`, `IsEVariable.tsum`, `IsEVariable.avg`): any sub-convex
     combination of arbitrarily dependent e-variables is an e-variable.
   - **Independent products** (`IsEVariable.mul_of_indepFun`,
     `IsEVariable.finset_prod_of_iIndepFun`): products of independent e-variables are e-variables.
   - **Conditionally valid sequential products** (`isEVariable_finset_prod_of_cond_le`): if each
     adapted factor `X k` satisfies `∫⁻ ω in s, X k ω ∂P ≤ P s` for every `ℱ k`-measurable event
     `s`, then the running product `∏ k ∈ Finset.range n, X k` is an e-variable.
   - **Exact likelihood ratios** (`isEVariable_rnDeriv`, `isEVariable_density_div`): the
     Radon–Nikodym derivative `Q.rnDeriv P` (and any density ratio `q / p` with respect to a
     dominating measure `μ`) is an e-variable for `{P}`.

## Main definitions

* `Cslib.Probability.AnytimeValid.IsEVariable`, `Cslib.Probability.AnytimeValid.IsRealEVariable`:
  extended nonnegative and real-valued e-variables for a composite null `H₀`.
* `Cslib.Probability.AnytimeValid.IsPVariable`, `Cslib.Probability.AnytimeValid.eToP`:
  valid p-variables and the canonical `p = min(1, 1/E)` conversion.
* `Cslib.Probability.AnytimeValid.IsCalibrator`,
  `Cslib.Probability.AnytimeValid.IsAdmissibleCalibrator`,
  `Cslib.Probability.AnytimeValid.vovkWangCalibrator`: p-to-e calibrators, admissibility, and
  the Vovk–Wang power family `κ p ^ (κ - 1)`.

## Main results

* `Cslib.Probability.AnytimeValid.IsEVariable.measure_ge_inv_le`,
  `Cslib.Probability.AnytimeValid.IsEVariable.eToP_isPVariable`: Markov validity and e-to-p
  calibration.
* `Cslib.Probability.AnytimeValid.IsCalibrator.comp_isPVariable`,
  `Cslib.Probability.AnytimeValid.isCalibrator_vovkWang`,
  `Cslib.Probability.AnytimeValid.isAdmissibleCalibrator_vovkWang`: p-to-e calibration and
  Vovk–Wang admissibility.
* `Cslib.Probability.AnytimeValid.IsEVariable.finset_sum`,
  `Cslib.Probability.AnytimeValid.IsEVariable.mul_of_indepFun`,
  `Cslib.Probability.AnytimeValid.isEVariable_finset_prod_of_cond_le`,
  `Cslib.Probability.AnytimeValid.isEVariable_rnDeriv`: e-value merging and likelihood ratios.

## References

* [V. Vovk and R. Wang, *E-values: Calibration, combination and applications*][VovkWang2021]
* [A. Ramdas, P. Grünwald, V. Vovk, and G. Shafer, *Game-Theoretic Statistics and Safe
  Anytime-Valid Inference*][RamdasGrunwaldVovkShafer2023]
-/

public section

namespace Cslib.Probability.AnytimeValid

open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators ENNReal NNReal Topology

section EVariables

variable {Ω : Type*} [MeasurableSpace Ω]

/-- An extended nonnegative random variable `E : Ω → ℝ≥0∞` is an **e-variable** for a null
hypothesis family `H₀ : Set (Measure Ω)` if `E` is `P`-a.e. measurable and `∫⁻ ω, E ω ∂P ≤ 1` for
every `P ∈ H₀`. -/
structure IsEVariable (H₀ : Set (Measure Ω)) (E : Ω → ℝ≥0∞) : Prop where
  aemeasurable : ∀ P ∈ H₀, AEMeasurable E P
  lintegral_le_one : ∀ P ∈ H₀, ∫⁻ ω, E ω ∂P ≤ 1

/-- Real-valued convenience predicate for an e-variable: `E : Ω → ℝ` is `P`-a.e. measurable,
`P`-a.e. nonnegative, and satisfies `∫⁻ ω, ENNReal.ofReal (E ω) ∂P ≤ 1` for every `P ∈ H₀`. -/
structure IsRealEVariable (H₀ : Set (Measure Ω)) (E : Ω → ℝ) : Prop where
  aemeasurable : ∀ P ∈ H₀, AEMeasurable E P
  nonneg : ∀ P ∈ H₀, 0 ≤ᵐ[P] E
  lintegral_ofReal_le_one : ∀ P ∈ H₀, ∫⁻ ω, ENNReal.ofReal (E ω) ∂P ≤ 1

/-- Every `IsRealEVariable` yields an extended `IsEVariable` via `ENNReal.ofReal`. -/
theorem IsRealEVariable.toIsEVariable {H₀ : Set (Measure Ω)} {E : Ω → ℝ}
    (hE : IsRealEVariable H₀ E) : IsEVariable H₀ (fun ω => ENNReal.ofReal (E ω)) where
  aemeasurable P hP := (hE.aemeasurable P hP).ennreal_ofReal
  lintegral_le_one P hP := hE.lintegral_ofReal_le_one P hP

/-- A real-valued e-variable is integrable under every null measure `P ∈ H₀`. -/
theorem IsRealEVariable.integrable {H₀ : Set (Measure Ω)} {E : Ω → ℝ}
    (hE : IsRealEVariable H₀ E) {P : Measure Ω} (hP : P ∈ H₀) : Integrable E P := by
  refine ⟨(hE.aemeasurable P hP).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (hE.nonneg P hP)]
  exact (hE.lintegral_ofReal_le_one P hP).trans_lt ENNReal.one_lt_top

/-- A real-valued e-variable has Bochner expectation at most `1` under every null measure `P ∈ H₀`.
-/
theorem IsRealEVariable.integral_le_one {H₀ : Set (Measure Ω)} {E : Ω → ℝ}
    (hE : IsRealEVariable H₀ E) {P : Measure Ω} (hP : P ∈ H₀) : ∫ ω, E ω ∂P ≤ 1 := by
  have hint := hE.integrable hP
  have hle := hE.lintegral_ofReal_le_one P hP
  rw [← ofReal_integral_eq_lintegral_ofReal hint (hE.nonneg P hP)] at hle
  exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp (by simpa only [ENNReal.ofReal_one] using hle)

/-- Construct a real-valued e-variable from a.e. nonnegativity, integrability, and `∫ E ∂P ≤ 1`. -/
theorem IsRealEVariable.of_integral_le_one {H₀ : Set (Measure Ω)} {E : Ω → ℝ}
    (hnn : ∀ P ∈ H₀, 0 ≤ᵐ[P] E) (hint : ∀ P ∈ H₀, Integrable E P)
    (hle : ∀ P ∈ H₀, ∫ ω, E ω ∂P ≤ 1) : IsRealEVariable H₀ E where
  aemeasurable P hP := (hint P hP).aemeasurable
  nonneg := hnn
  lintegral_ofReal_le_one P hP := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hint P hP) (hnn P hP)]
    exact (ENNReal.ofReal_le_ofReal (hle P hP)).trans_eq ENNReal.ofReal_one

/-- Every extended e-variable induces a real-valued e-variable via `ENNReal.toReal`. -/
theorem IsEVariable.toReal_isRealEVariable {H₀ : Set (Measure Ω)} {E : Ω → ℝ≥0∞}
    (hE : IsEVariable H₀ E) : IsRealEVariable H₀ (fun ω => (E ω).toReal) where
  aemeasurable P hP := (hE.aemeasurable P hP).ennreal_toReal
  nonneg _ _ := ae_of_all _ fun _ => ENNReal.toReal_nonneg
  lintegral_ofReal_le_one P hP :=
    (lintegral_mono fun _ => ENNReal.ofReal_toReal_le).trans (hE.lintegral_le_one P hP)

/-- Every extended e-variable is `P`-a.e. finite for each `P ∈ H₀`. -/
theorem IsEVariable.ae_lt_top {H₀ : Set (Measure Ω)} {E : Ω → ℝ≥0∞}
    (hE : IsEVariable H₀ E) {P : Measure Ω} (hP : P ∈ H₀) : ∀ᵐ ω ∂P, E ω < ⊤ :=
  ae_lt_top' (hE.aemeasurable P hP) ((hE.lintegral_le_one P hP).trans_lt ENNReal.one_lt_top).ne

/-- Every function is an e-variable for the empty null family. -/
@[simp]
theorem isEVariable_empty (E : Ω → ℝ≥0∞) : IsEVariable (∅ : Set (Measure Ω)) E where
  aemeasurable _ hP := False.elim hP
  lintegral_le_one _ hP := False.elim hP

/-- An e-variable for `H₀` remains an e-variable for any sub-family `H₁ ⊆ H₀`. -/
theorem IsEVariable.mono_null {H₀ H₁ : Set (Measure Ω)} {E : Ω → ℝ≥0∞}
    (hE : IsEVariable H₀ E) (hsub : H₁ ⊆ H₀) : IsEVariable H₁ E where
  aemeasurable P hP := hE.aemeasurable P (hsub hP)
  lintegral_le_one P hP := hE.lintegral_le_one P (hsub hP)

/-- A nonnegative measurable variable bounded `P`-a.e. by an e-variable is itself an e-variable. -/
theorem IsEVariable.of_ae_le {H₀ : Set (Measure Ω)} {E E' : Ω → ℝ≥0∞}
    (hE' : IsEVariable H₀ E') (hm : ∀ P ∈ H₀, AEMeasurable E P)
    (hle : ∀ P ∈ H₀, E ≤ᵐ[P] E') : IsEVariable H₀ E where
  aemeasurable := hm
  lintegral_le_one P hP := (lintegral_mono_ae (hle P hP)).trans (hE'.lintegral_le_one P hP)

/-- Congruence of `IsEVariable` under `P`-a.e. equality for every `P ∈ H₀`. -/
theorem IsEVariable.congr_ae {H₀ : Set (Measure Ω)} {E E' : Ω → ℝ≥0∞}
    (hE : IsEVariable H₀ E) (heq : ∀ P ∈ H₀, E =ᵐ[P] E') : IsEVariable H₀ E' where
  aemeasurable P hP := (hE.aemeasurable P hP).congr (heq P hP)
  lintegral_le_one P hP := (lintegral_congr_ae (heq P hP)).symm.trans_le (hE.lintegral_le_one P hP)

/-- Any constant `c ≤ 1` is an e-variable for any family of sub-probability measures. -/
theorem isEVariable_const {H₀ : Set (Measure Ω)} (hH : ∀ P ∈ H₀, P univ ≤ 1)
    {c : ℝ≥0∞} (hc : c ≤ 1) : IsEVariable H₀ (fun _ => c) where
  aemeasurable _ _ := aemeasurable_const
  lintegral_le_one P hP := by
    rw [lintegral_const]
    exact (mul_le_mul' hc (hH P hP)).trans_eq (one_mul 1)

/-- Constant `1` is an e-variable for any family of sub-probability measures. -/
theorem isEVariable_one {H₀ : Set (Measure Ω)} (hH : ∀ P ∈ H₀, P univ ≤ 1) :
    IsEVariable H₀ (fun _ => (1 : ℝ≥0∞)) :=
  isEVariable_const hH le_rfl

/-- Constant `0` is an e-variable for any family of measures. -/
@[simp]
theorem isEVariable_zero (H₀ : Set (Measure Ω)) : IsEVariable H₀ (fun _ => (0 : ℝ≥0∞)) where
  aemeasurable _ _ := aemeasurable_const
  lintegral_le_one _ _ := by simp

/-! ### Markov inequality, p-variables, and e-to-p calibration -/

/-- A real-valued random variable `p : Ω → ℝ` is a valid **p-variable** for a null family `H₀`
if `p` is `P`-a.e. measurable and `P {ω | p ω ≤ α} ≤ ENNReal.ofReal α` for all `P ∈ H₀` and
`α ≥ 0`. -/
structure IsPVariable (H₀ : Set (Measure Ω)) (p : Ω → ℝ) : Prop where
  aemeasurable : ∀ P ∈ H₀, AEMeasurable p P
  measure_le : ∀ P ∈ H₀, ∀ α : ℝ, 0 ≤ α → P {ω | p ω ≤ α} ≤ ENNReal.ofReal α

/-- Every function is a p-variable for the empty null family. -/
@[simp]
theorem isPVariable_empty (p : Ω → ℝ) : IsPVariable (∅ : Set (Measure Ω)) p where
  aemeasurable _ hP := False.elim hP
  measure_le _ hP := False.elim hP

/-- A p-variable for `H₀` remains a p-variable for any sub-family `H₁ ⊆ H₀`. -/
theorem IsPVariable.mono_null {H₀ H₁ : Set (Measure Ω)} {p : Ω → ℝ}
    (hp : IsPVariable H₀ p) (hsub : H₁ ⊆ H₀) : IsPVariable H₁ p where
  aemeasurable P hP := hp.aemeasurable P (hsub hP)
  measure_le P hP := hp.measure_le P (hsub hP)

/-- **Markov validity for e-variables (multiplicative form):** for any threshold `c : ℝ≥0∞` and
any `P ∈ H₀`, `c * P {ω | c ≤ E ω} ≤ 1`. -/
theorem IsEVariable.mul_measure_ge_le_one {H₀ : Set (Measure Ω)} {E : Ω → ℝ≥0∞}
    (hE : IsEVariable H₀ E) {P : Measure Ω} (hP : P ∈ H₀) (c : ℝ≥0∞) :
    c * P {ω | c ≤ E ω} ≤ 1 :=
  (mul_meas_ge_le_lintegral₀ (hE.aemeasurable P hP) c).trans (hE.lintegral_le_one P hP)

/-- **Markov validity for e-variables (level-`α` form):** for any `α > 0` and any `P ∈ H₀`,
`P {ω | (ENNReal.ofReal α)⁻¹ ≤ E ω} ≤ ENNReal.ofReal α`. -/
theorem IsEVariable.measure_ge_inv_le {H₀ : Set (Measure Ω)} {E : Ω → ℝ≥0∞}
    (hE : IsEVariable H₀ E) {P : Measure Ω} (hP : P ∈ H₀) {α : ℝ} (hα : 0 < α) :
    P {ω | (ENNReal.ofReal α)⁻¹ ≤ E ω} ≤ ENNReal.ofReal α := by
  have hpos : ENNReal.ofReal α ≠ 0 := (ENNReal.ofReal_pos.mpr hα).ne'
  have htop : ENNReal.ofReal α ≠ ⊤ := ENNReal.ofReal_ne_top
  have hm := hE.mul_measure_ge_le_one hP (ENNReal.ofReal α)⁻¹
  calc P {ω | (ENNReal.ofReal α)⁻¹ ≤ E ω}
      = ENNReal.ofReal α * ((ENNReal.ofReal α)⁻¹ * P {ω | (ENNReal.ofReal α)⁻¹ ≤ E ω}) := by
          rw [← mul_assoc, ENNReal.mul_inv_cancel hpos htop, one_mul]
    _ ≤ ENNReal.ofReal α * 1 := mul_le_mul_right hm _
    _ = ENNReal.ofReal α := mul_one _

/-- Real-valued Markov validity for e-variables: for `α > 0`, `P.real {ω | 1 / α ≤ E ω} ≤ α`. -/
theorem IsRealEVariable.measureReal_ge_le {H₀ : Set (Measure Ω)} {E : Ω → ℝ}
    (hE : IsRealEVariable H₀ E) {P : Measure Ω} (hP : P ∈ H₀) {α : ℝ} (hα : 0 < α) :
    P.real {ω | 1 / α ≤ E ω} ≤ α := by
  have hsub : {ω | 1 / α ≤ E ω} ⊆ {ω | (ENNReal.ofReal α)⁻¹ ≤ ENNReal.ofReal (E ω)} := by
    intro ω hω
    rw [Set.mem_ofPred_eq] at hω ⊢
    rw [← ENNReal.ofReal_inv_of_pos hα]
    exact ENNReal.ofReal_le_ofReal (by rwa [one_div] at hω)
  have hmeas := (measure_mono hsub).trans (hE.toIsEVariable.measure_ge_inv_le hP hα)
  rw [measureReal_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeas).trans_eq (ENNReal.toReal_ofReal hα.le)

/-- Canonical **e-to-p calibrator** `p(ω) = min(1, 1 / E(ω))`, defined in `ℝ≥0∞` before converting
to `ℝ` so that `E ω = 0` maps to `1` and `E ω = ⊤` maps to `0`. -/
@[expose]
noncomputable def eToP {Ω : Type*} (E : Ω → ℝ≥0∞) (ω : Ω) : ℝ :=
  (min (1 : ℝ≥0∞) (E ω)⁻¹).toReal

omit [MeasurableSpace Ω] in
/-- `eToP E ω` is always nonnegative. -/
theorem eToP_nonneg (E : Ω → ℝ≥0∞) (ω : Ω) : 0 ≤ eToP E ω :=
  ENNReal.toReal_nonneg

scoped grind_pattern eToP_nonneg => eToP E ω

omit [MeasurableSpace Ω] in
/-- `eToP E ω` is always at most `1`. -/
theorem eToP_le_one (E : Ω → ℝ≥0∞) (ω : Ω) : eToP E ω ≤ 1 := by
  rw [eToP, ← ENNReal.toReal_one]
  exact ENNReal.toReal_mono ENNReal.one_ne_top (min_le_left _ _)

scoped grind_pattern eToP_le_one => eToP E ω

omit [MeasurableSpace Ω] in
/-- At `E ω = 0`, `eToP E ω = 1`. -/
@[simp, scoped grind =]
theorem eToP_of_eq_zero {E : Ω → ℝ≥0∞} {ω : Ω} (h : E ω = 0) : eToP E ω = 1 := by
  simp [eToP, h]

omit [MeasurableSpace Ω] in
/-- At `E ω = ⊤`, `eToP E ω = 0`. -/
@[simp, scoped grind =]
theorem eToP_of_eq_top {E : Ω → ℝ≥0∞} {ω : Ω} (h : E ω = ⊤) : eToP E ω = 0 := by
  simp [eToP, h]

omit [MeasurableSpace Ω] in
/-- When `E ω ≤ 1`, `eToP E ω = 1`. -/
@[scoped grind =]
theorem eToP_of_le_one {E : Ω → ℝ≥0∞} {ω : Ω} (h : E ω ≤ 1) : eToP E ω = 1 := by
  have h1 : (1 : ℝ≥0∞) ≤ (E ω)⁻¹ := by
    rw [← inv_one]
    exact ENNReal.inv_le_inv.mpr h
  simp [eToP, min_eq_left h1]

omit [MeasurableSpace Ω] in
/-- When `1 ≤ E ω`, `eToP E ω = (E ω)⁻¹.toReal`. -/
@[scoped grind =]
theorem eToP_of_one_le {E : Ω → ℝ≥0∞} {ω : Ω} (h : 1 ≤ E ω) : eToP E ω = (E ω)⁻¹.toReal := by
  have h1 : (E ω)⁻¹ ≤ 1 := by
    rw [← inv_one]
    exact ENNReal.inv_le_inv.mpr h
  simp [eToP, min_eq_right h1]

/-- **e-to-p validity** ([VovkWang2021], arXiv:1912.06116v4, §2, Proposition 2.2, p. 4): for any
family `H₀` of sub-probability measures and any e-variable `E` for `H₀`, `eToP E = min(1, 1 / E)`
is a valid p-variable for `H₀`. -/
theorem IsEVariable.eToP_isPVariable {H₀ : Set (Measure Ω)} {E : Ω → ℝ≥0∞}
    (hH : ∀ P ∈ H₀, P univ ≤ 1) (hE : IsEVariable H₀ E) : IsPVariable H₀ (eToP E) where
  aemeasurable P hP := (aemeasurable_const.min (hE.aemeasurable P hP).inv).ennreal_toReal
  measure_le P hP α hα := by
    rcases eq_or_lt_of_le hα with rfl | hα_pos
    · have hsub : {ω | eToP E ω ≤ 0} ⊆ {ω | E ω = ⊤} := by
        intro ω hω
        rw [Set.mem_ofPred_eq] at hω ⊢
        have hmin0 : min (1 : ℝ≥0∞) (E ω)⁻¹ = 0 := by
          have hle0 : (min (1 : ℝ≥0∞) (E ω)⁻¹).toReal = 0 := le_antisymm hω ENNReal.toReal_nonneg
          exact (ENNReal.toReal_eq_zero_iff _).mp hle0 |>.resolve_right
            (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_left _ _))
        have hinv0 : (E ω)⁻¹ = 0 := by
          rcases min_cases (1 : ℝ≥0∞) (E ω)⁻¹ with ⟨h1, _⟩ | ⟨h2, _⟩
          · exact absurd (h1.symm.trans hmin0) one_ne_zero
          · exact h2.symm.trans hmin0
        exact ENNReal.inv_eq_zero.mp hinv0
      have hnull : P {ω | E ω = ⊤} = 0 := by
        have hlt := hE.ae_lt_top hP
        rw [ae_iff] at hlt
        simpa [not_lt_top_iff] using hlt
      exact (measure_mono hsub).trans (by simp [hnull])
    · rcases le_or_gt 1 α with hα1 | hα1
      · calc P {ω | eToP E ω ≤ α} ≤ P univ := measure_mono (subset_univ _)
          _ ≤ 1 := hH P hP
          _ ≤ ENNReal.ofReal α := by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hα1
      · have hsub : {ω | eToP E ω ≤ α} ⊆ {ω | (ENNReal.ofReal α)⁻¹ ≤ E ω} := by
          intro ω hω
          rw [Set.mem_ofPred_eq] at hω ⊢
          have hfin : min (1 : ℝ≥0∞) (E ω)⁻¹ ≠ ⊤ :=
            ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_left _ _)
          have hmin : min (1 : ℝ≥0∞) (E ω)⁻¹ ≤ ENNReal.ofReal α := by
            rw [← ENNReal.ofReal_toReal hfin]
            exact ENNReal.ofReal_le_ofReal hω
          have hα_lt1 : ENNReal.ofReal α < 1 := by
            rw [← ENNReal.ofReal_one]
            exact ENNReal.ofReal_lt_ofReal_iff zero_lt_one |>.mpr hα1
          have hinv : (E ω)⁻¹ ≤ ENNReal.ofReal α := by
            rcases min_cases (1 : ℝ≥0∞) (E ω)⁻¹ with ⟨h1, _⟩ | ⟨h2, _⟩
            · exact absurd (h1 ▸ hmin) (not_le_of_gt hα_lt1)
            · exact h2 ▸ hmin
          exact (ENNReal.inv_le_inv.mpr hinv).trans_eq (inv_inv _)
        exact (measure_mono hsub).trans (hE.measure_ge_inv_le hP hα_pos)

end EVariables

/-! ### P-to-e calibrators and Vovk–Wang admissibility -/

section Calibrators

/-- A **p-to-e calibrator** ([VovkWang2021], arXiv:1912.06116v4, §2, p. 3 & Proposition 2.1, p. 3)
is an antitone function `f : ℝ → ℝ≥0∞` vanishing on `(1, ∞)` with
`∫⁻ u in Set.Ioc 0 1, f u ∂volume ≤ 1`. Measurability follows automatically from antitonicity
(`IsCalibrator.measurable`). -/
structure IsCalibrator (f : ℝ → ℝ≥0∞) : Prop where
  antitone : Antitone f
  eq_zero_of_one_lt : ∀ u : ℝ, 1 < u → f u = 0
  lintegral_Ioc_le_one : ∫⁻ u in Ioc (0 : ℝ) 1, f u ∂volume ≤ 1

/-- Every calibrator is Borel measurable (derived from `Antitone.measurable`). -/
theorem IsCalibrator.measurable {f : ℝ → ℝ≥0∞} (hf : IsCalibrator f) : Measurable f :=
  hf.antitone.measurable

/-- A calibrator `f` is **admissible** ([VovkWang2021], arXiv:1912.06116v4, §2, p. 3) if no
calibrator `g` strictly dominates `f` on `[0, 1]`. -/
@[expose]
def IsAdmissibleCalibrator (f : ℝ → ℝ≥0∞) : Prop :=
  IsCalibrator f ∧ ∀ g : ℝ → ℝ≥0∞, IsCalibrator g → (∀ u ∈ Icc (0 : ℝ) 1, f u ≤ g u) →
    ∀ u ∈ Icc (0 : ℝ) 1, g u = f u

private theorem exists_superlevel_bound {f : ℝ → ℝ≥0∞} (hf : IsCalibrator f)
    {t : ℝ} (ht : 0 < t) :
    ∃ u : ℝ, 0 ≤ u ∧ (∀ x : ℝ, ENNReal.ofReal t ≤ f x → x ≤ u) ∧
      ENNReal.ofReal u ≤ volume (Ioc (0 : ℝ) 1 ∩ {x : ℝ | ENNReal.ofReal t ≤ f x}) := by
  set S : Set ℝ := Ioc (0 : ℝ) 1 ∩ {x : ℝ | ENNReal.ofReal t ≤ f x}
  have hle1 {x : ℝ} (hx : ENNReal.ofReal t ≤ f x) : x ≤ 1 := by
    by_contra! h1
    exact (ENNReal.ofReal_pos.mpr ht).not_ge (hf.eq_zero_of_one_lt x h1 ▸ hx)
  by_cases hne : S.Nonempty
  · set u : ℝ := sSup S
    have hbdd : BddAbove S := ⟨1, fun _ hx => hx.1.2⟩
    have hu_pos : 0 < u := let ⟨x₀, hx₀⟩ := hne; hx₀.1.1.trans_le (le_csSup hbdd hx₀)
    have hu_le1 : u ≤ 1 := csSup_le hne fun _ hx => hx.1.2
    refine ⟨u, hu_pos.le, fun x hx => ?_, ?_⟩
    · by_cases hx0 : x ≤ 0
      · exact hx0.trans hu_pos.le
      · exact le_csSup hbdd ⟨⟨not_le.mp hx0, hle1 hx⟩, hx⟩
    · calc ENNReal.ofReal u = volume (Ioo (0 : ℝ) u) := by rw [Real.volume_Ioo, sub_zero]
        _ ≤ volume S := measure_mono fun y ⟨hy0, hyu⟩ =>
            let ⟨z, hzS, hyz⟩ := exists_lt_of_lt_csSup hne hyu
            ⟨⟨hy0, hyu.le.trans hu_le1⟩, hzS.2.trans (hf.antitone hyz.le)⟩
  · refine ⟨0, le_rfl, fun x hx => ?_, by simp⟩
    by_contra! hx0
    exact hne ⟨x, ⟨hx0, hle1 hx⟩, hx⟩

/-- **General p-to-e calibration theorem** ([VovkWang2021], arXiv:1912.06116v4, §2,
Proposition 2.1, p. 3): every calibrator `f` maps every valid p-variable `p` for `H₀` to a valid
e-variable `f ∘ p` for `H₀`. -/
theorem IsCalibrator.comp_isPVariable {Ω : Type*} [MeasurableSpace Ω] {H₀ : Set (Measure Ω)}
    {f : ℝ → ℝ≥0∞} (hf : IsCalibrator f) {p : Ω → ℝ} (hp : IsPVariable H₀ p) :
    IsEVariable H₀ (f ∘ p) where
  aemeasurable P hP := hf.measurable.comp_aemeasurable (hp.aemeasurable P hP)
  lintegral_le_one P hP := by
    have hfp : AEMeasurable (f ∘ p) P := hf.measurable.comp_aemeasurable (hp.aemeasurable P hP)
    rw [lintegral_eq_lintegral_measure_ofReal_le P hfp]
    calc ∫⁻ t in Ioi (0 : ℝ), P {ω | ENNReal.ofReal t ≤ f (p ω)} ∂volume
        ≤ ∫⁻ t in Ioi (0 : ℝ),
            (volume.restrict (Ioc (0 : ℝ) 1)) {x | ENNReal.ofReal t ≤ f x} ∂volume := by
          refine lintegral_mono_ae ((ae_restrict_iff' measurableSet_Ioi).mpr ?_)
          refine ae_of_all _ fun t ht => ?_
          obtain ⟨u, hu0, hle_u, hvol⟩ := exists_superlevel_bound hf ht
          have hsub : {ω | ENNReal.ofReal t ≤ f (p ω)} ⊆ {ω | p ω ≤ u} := fun ω hω =>
            hle_u (p ω) hω
          have hmeas_t : MeasurableSet {x : ℝ | ENNReal.ofReal t ≤ f x} :=
            hf.measurable measurableSet_Ici
          calc P {ω | ENNReal.ofReal t ≤ f (p ω)}
              ≤ P {ω | p ω ≤ u} := measure_mono hsub
            _ ≤ ENNReal.ofReal u := hp.measure_le P hP u hu0
            _ ≤ volume (Ioc (0 : ℝ) 1 ∩ {x | ENNReal.ofReal t ≤ f x}) := hvol
            _ = (volume.restrict (Ioc (0 : ℝ) 1)) {x | ENNReal.ofReal t ≤ f x} := by
                rw [Measure.restrict_apply hmeas_t, Set.inter_comm]
      _ = ∫⁻ u in Ioc (0 : ℝ) 1, f u ∂volume :=
          (lintegral_eq_lintegral_measure_ofReal_le (volume.restrict (Ioc 0 1))
            hf.measurable.aemeasurable).symm
      _ ≤ 1 := hf.lintegral_Ioc_le_one

/-- **Sufficient condition for Vovk–Wang admissibility** ([VovkWang2021], arXiv:1912.06116v4, §2,
Proposition 2.1, p. 3): a calibrator `f` that satisfies `f 0 = ⊤`, `∫⁻ u in Ioc 0 1, f u = 1`,
and left-continuity on `(0, 1]` is admissible. -/
theorem IsCalibrator.admissible_of_leftContinuous {f : ℝ → ℝ≥0∞} (hf : IsCalibrator f)
    (hf0 : f 0 = ⊤) (hint : ∫⁻ u in Ioc (0 : ℝ) 1, f u ∂volume = 1)
    (hlc : ∀ x ∈ Ioc (0 : ℝ) 1, ContinuousWithinAt f (Iio x) x) :
    IsAdmissibleCalibrator f := by
  refine ⟨hf, fun g hg hfg x hx => ?_⟩
  rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
  · exact (top_unique (hf0 ▸ hfg 0 ⟨le_rfl, zero_le_one⟩)).trans hf0.symm
  · by_contra hne
    have hlt : f x < g x := lt_of_le_of_ne (hfg x hx) (Ne.symm hne)
    have hmem : Iio (g x) ∈ 𝓝 (f x) := Iio_mem_nhds hlt
    have hev : {y : ℝ | f y < g x} ∈ 𝓝[<] x := (hlc x ⟨hx_pos, hx.2⟩).tendsto hmem
    obtain ⟨b, hbx, hb⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' hx_pos).mp hev
    have hbx' : b < x := mem_Iio.mp hbx
    set a : ℝ := max (x / 2) ((b + x) / 2)
    have ha_pos : 0 < a := lt_of_lt_of_le (half_pos hx_pos) (le_max_left _ _)
    have ha_lt : a < x := max_lt (half_lt_self hx_pos) (by linarith)
    have hba : b < a := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have hfa_lt : f a < g x := hb ⟨hba, ha_lt⟩
    set c : ℝ≥0∞ := min 1 (g x - f a)
    have hc_pos : 0 < c := lt_min zero_lt_one (tsub_pos_of_lt hfa_lt)
    have hadd_le : ∀ u ∈ Ioc (0 : ℝ) 1,
        f u + (Ioc a x).indicator (fun _ => c) u ≤ g u := by
      intro u hu
      by_cases hu_ax : u ∈ Ioc a x
      · rw [Set.indicator_of_mem hu_ax]
        have hfu : f u ≤ f a := hf.antitone hu_ax.1.le
        have hgu : g x ≤ g u := hg.antitone hu_ax.2
        calc f u + c ≤ f a + (g x - f a) := add_le_add hfu (min_le_right _ _)
          _ = g x := add_tsub_cancel_of_le hfa_lt.le
          _ ≤ g u := hgu
      · rw [Set.indicator_of_notMem hu_ax, add_zero]
        exact hfg u ⟨hu.1.le, hu.2⟩
    have hint_g : (1 : ℝ≥0∞) + c * ENNReal.ofReal (x - a) ≤
        ∫⁻ u in Ioc (0 : ℝ) 1, g u ∂volume := by
      calc (1 : ℝ≥0∞) + c * ENNReal.ofReal (x - a)
          = (∫⁻ u in Ioc (0 : ℝ) 1, f u ∂volume) +
              ∫⁻ u in Ioc (0 : ℝ) 1, (Ioc a x).indicator (fun _ => c) u ∂volume := by
            rw [hint, lintegral_indicator measurableSet_Ioc,
              Measure.restrict_restrict measurableSet_Ioc,
              Set.inter_eq_left.mpr (Ioc_subset_Ioc ha_pos.le hx.2), lintegral_const,
              Measure.restrict_apply_univ, Real.volume_Ioc]
        _ = ∫⁻ u in Ioc (0 : ℝ) 1,
              (f u + (Ioc a x).indicator (fun _ => c) u) ∂volume :=
            (lintegral_add_left hf.measurable _).symm
        _ ≤ ∫⁻ u in Ioc (0 : ℝ) 1, g u ∂volume :=
            setLIntegral_mono_ae hg.measurable.aemeasurable (ae_of_all _ hadd_le)
    have hpos_term : 0 < c * ENNReal.ofReal (x - a) :=
      ENNReal.mul_pos hc_pos.ne' (ENNReal.ofReal_pos.mpr (sub_pos.mpr ha_lt)).ne'
    have hstrict : (1 : ℝ≥0∞) < 1 + c * ENNReal.ofReal (x - a) :=
      ENNReal.lt_add_right ENNReal.one_ne_top hpos_term.ne'
    exact hstrict.not_ge (hint_g.trans hg.lintegral_Ioc_le_one)

/-- Calibrators are closed under finite sub-convex combinations. -/
theorem IsCalibrator.finset_sum {ι : Type*} (s : Finset ι) {w : ι → ℝ≥0∞}
    (hw : ∑ i ∈ s, w i ≤ 1) {f : ι → ℝ → ℝ≥0∞} (hf : ∀ i ∈ s, IsCalibrator (f i)) :
    IsCalibrator (fun u => ∑ i ∈ s, w i * f i u) where
  antitone _ _ hab := Finset.sum_le_sum fun i hi => mul_le_mul_right ((hf i hi).antitone hab) _
  eq_zero_of_one_lt u hu := Finset.sum_eq_zero fun i hi => by
    rw [(hf i hi).eq_zero_of_one_lt u hu, mul_zero]
  lintegral_Ioc_le_one := by
    rw [lintegral_finsetSum s fun i hi => (hf i hi).measurable.const_mul (w i)]
    calc ∑ i ∈ s, ∫⁻ u in Ioc (0 : ℝ) 1, w i * f i u ∂volume
        = ∑ i ∈ s, w i * ∫⁻ u in Ioc (0 : ℝ) 1, f i u ∂volume := by
          refine Finset.sum_congr rfl fun i hi => lintegral_const_mul _ (hf i hi).measurable
      _ ≤ ∑ i ∈ s, w i * 1 := Finset.sum_le_sum fun i hi =>
          mul_le_mul_right (hf i hi).lintegral_Ioc_le_one _
      _ = ∑ i ∈ s, w i := by simp
      _ ≤ 1 := hw

/-- Calibrators are closed under countable sub-convex mixtures. -/
theorem IsCalibrator.tsum {ι : Type*} [Countable ι] {w : ι → ℝ≥0∞}
    (hw : ∑' i, w i ≤ 1) {f : ι → ℝ → ℝ≥0∞} (hf : ∀ i, IsCalibrator (f i)) :
    IsCalibrator (fun u => ∑' i, w i * f i u) where
  antitone _ _ hab := tsum_le_tsum fun i => mul_le_mul_right ((hf i).antitone hab) _
  eq_zero_of_one_lt u hu := tsum_eq_zero_iff.mpr fun i => by
    rw [(hf i).eq_zero_of_one_lt u hu, mul_zero]
  lintegral_Ioc_le_one := by
    rw [lintegral_tsum fun i => ((hf i).measurable.const_mul (w i)).aemeasurable]
    calc ∑' i, ∫⁻ u in Ioc (0 : ℝ) 1, w i * f i u ∂volume
        = ∑' i, w i * ∫⁻ u in Ioc (0 : ℝ) 1, f i u ∂volume :=
          tsum_congr fun i => lintegral_const_mul _ (hf i).measurable
      _ ≤ ∑' i, w i * 1 := tsum_le_tsum fun i =>
          mul_le_mul_right (hf i).lintegral_Ioc_le_one _
      _ = ∑' i, w i := by simp
      _ ≤ 1 := hw

/-- The **Vovk–Wang power calibrator** `f_κ(p) = κ p ^ (κ - 1)` for `p ∈ (0, 1]`, extended by
`⊤` on `(-∞, 0]` and `0` on `(1, ∞)`. -/
@[expose]
noncomputable def vovkWangCalibrator (κ p : ℝ) : ℝ≥0∞ :=
  if p ≤ 0 then ⊤
  else if p ≤ 1 then ENNReal.ofReal (κ * p ^ (κ - 1))
  else 0

/-- `vovkWangCalibrator κ p = ⊤` whenever `p ≤ 0`. -/
@[simp, scoped grind =]
theorem vovkWangCalibrator_of_nonpos {κ p : ℝ} (hp : p ≤ 0) :
    vovkWangCalibrator κ p = ⊤ := by
  simp [vovkWangCalibrator, hp]

/-- `vovkWangCalibrator κ p = 0` whenever `1 < p`. -/
@[simp, scoped grind =]
theorem vovkWangCalibrator_of_one_lt {κ p : ℝ} (hp : 1 < p) :
    vovkWangCalibrator κ p = 0 := by
  simp [vovkWangCalibrator, not_le.mpr (zero_lt_one.trans hp), not_le.mpr hp]

/-- `vovkWangCalibrator κ p = ENNReal.ofReal (κ * p ^ (κ - 1))` on `(0, 1]`. -/
@[scoped grind =]
theorem vovkWangCalibrator_of_mem_Ioc {κ p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    vovkWangCalibrator κ p = ENNReal.ofReal (κ * p ^ (κ - 1)) := by
  simp [vovkWangCalibrator, not_le.mpr hp0, hp1]

/-- At `p = 1`, `vovkWangCalibrator κ 1 = ENNReal.ofReal κ`. -/
@[simp, scoped grind =]
theorem vovkWangCalibrator_one (κ : ℝ) : vovkWangCalibrator κ 1 = ENNReal.ofReal κ := by
  simp [vovkWangCalibrator]

/-- Exact Lebesgue integral of `vovkWangCalibrator κ` on `(0, 1]` for `κ > 0`:
`∫⁻ u in Ioc 0 1, κ u ^ (κ - 1) du = 1`. -/
theorem lintegral_vovkWangCalibrator_Ioc {κ : ℝ} (hκ0 : 0 < κ) :
    ∫⁻ u in Ioc (0 : ℝ) 1, vovkWangCalibrator κ u ∂volume = 1 := by
  have heq : ∫⁻ u in Ioc (0 : ℝ) 1, vovkWangCalibrator κ u ∂volume =
      ∫⁻ u in Ioc (0 : ℝ) 1, ENNReal.ofReal (κ * u ^ (κ - 1)) ∂volume :=
    setLIntegral_congr_fun measurableSet_Ioc fun u hu => vovkWangCalibrator_of_mem_Ioc hu.1 hu.2
  have hint : IntervalIntegrable (fun u : ℝ => κ * u ^ (κ - 1)) volume 0 1 :=
    (intervalIntegral.intervalIntegrable_rpow' (r := κ - 1) (by linarith)).const_mul κ
  have hnn : ∀ᵐ u ∂volume.restrict (Ioc (0 : ℝ) 1), 0 ≤ κ * u ^ (κ - 1) :=
    (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun u hu =>
      mul_nonneg hκ0.le (Real.rpow_nonneg hu.1.le _))
  rw [heq, ← ofReal_integral_eq_lintegral_ofReal hint.1 hnn,
    ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by linarith : -1 < κ - 1))]
  simp [sub_add_cancel, Real.zero_rpow hκ0.ne', mul_inv_cancel₀ hκ0.ne']

/-- **Vovk–Wang power calibrators are valid calibrators** for all `κ ∈ (0, 1)`. -/
theorem isCalibrator_vovkWang {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1) :
    IsCalibrator (vovkWangCalibrator κ) where
  antitone x y hxy := by
    by_cases hx0 : x ≤ 0
    · simp [hx0]
    · have hy0 : ¬ y ≤ 0 := fun hy => hx0 (hxy.trans hy)
      by_cases hy1 : y ≤ 1
      · have hx1 : x ≤ 1 := hxy.trans hy1
        rw [vovkWangCalibrator_of_mem_Ioc (not_le.mp hx0) hx1,
          vovkWangCalibrator_of_mem_Ioc (not_le.mp hy0) hy1]
        refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hκ0.le)
        exact Real.rpow_le_rpow_of_nonpos (not_le.mp hx0) hxy (by linarith)
      · simp [not_le.mp hy1]
  eq_zero_of_one_lt _ hu := vovkWangCalibrator_of_one_lt hu
  lintegral_Ioc_le_one := (lintegral_vovkWangCalibrator_Ioc hκ0).le

/-- **Vovk–Wang power calibrators map every valid p-variable to a valid e-variable**
([VovkWang2021], arXiv:1912.06116v4, §2, Eq. (1) & Proposition 2.1, pp. 3-4). -/
theorem isEVariable_vovkWang_comp {Ω : Type*} [MeasurableSpace Ω] {H₀ : Set (Measure Ω)}
    {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1) {p : Ω → ℝ} (hp : IsPVariable H₀ p) :
    IsEVariable H₀ (vovkWangCalibrator κ ∘ p) :=
  (isCalibrator_vovkWang hκ0 hκ1).comp_isPVariable hp

/-- **Vovk–Wang admissibility:** every power calibrator `vovkWangCalibrator κ` (`κ ∈ (0, 1)`) is
admissible ([VovkWang2021], arXiv:1912.06116v4, §2, Eq. (1) & Proposition 2.1, pp. 3-4). -/
theorem isAdmissibleCalibrator_vovkWang {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1) :
    IsAdmissibleCalibrator (vovkWangCalibrator κ) := by
  refine (isCalibrator_vovkWang hκ0 hκ1).admissible_of_leftContinuous
    (vovkWangCalibrator_of_nonpos le_rfl) (lintegral_vovkWangCalibrator_Ioc hκ0) fun x hx => ?_
  have hcont : ContinuousAt (fun u : ℝ => ENNReal.ofReal (κ * u ^ (κ - 1))) x :=
    ENNReal.continuous_ofReal.continuousAt.comp
      (continuousAt_const.mul (Real.continuousAt_rpow_const x (κ - 1) (Or.inl hx.1.ne')))
  refine hcont.continuousWithinAt.congr_of_eventuallyEq ?_ (vovkWangCalibrator_of_mem_Ioc hx.1 hx.2)
  filter_upwards [Ioo_mem_nhdsLT hx.1] with y hy
  exact vovkWangCalibrator_of_mem_Ioc hy.1 (hy.2.le.trans hx.2)

end Calibrators

/-! ### E-value merging: averaging, independent products, sequential products, likelihood ratios -/

section Merging

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Arbitrary-dependence weighted arithmetic mean of e-variables:** for any weights
`w : ι → ℝ≥0∞` with `∑ i ∈ s, w i ≤ 1` and arbitrarily dependent e-variables `E i`, the weighted
sum `∑ i ∈ s, w i * E i` is an e-variable. -/
theorem IsEVariable.finset_sum {ι : Type*} (s : Finset ι) {H₀ : Set (Measure Ω)}
    {w : ι → ℝ≥0∞} (hw : ∑ i ∈ s, w i ≤ 1) {E : ι → Ω → ℝ≥0∞}
    (hE : ∀ i ∈ s, IsEVariable H₀ (E i)) :
    IsEVariable H₀ (fun ω => ∑ i ∈ s, w i * E i ω) where
  aemeasurable P hP := Finset.aemeasurable_fun_sum s fun i hi =>
    ((hE i hi).aemeasurable P hP).const_mul (w i)
  lintegral_le_one P hP := by
    rw [lintegral_finsetSum' s fun i hi => ((hE i hi).aemeasurable P hP).const_mul (w i)]
    calc ∑ i ∈ s, ∫⁻ ω, w i * E i ω ∂P
        = ∑ i ∈ s, w i * ∫⁻ ω, E i ω ∂P :=
          Finset.sum_congr rfl fun i hi => lintegral_const_mul' _ _ (by
            by_contra hwi
            have htop : (⊤ : ℝ≥0∞) ≤ 1 := by
              calc (⊤ : ℝ≥0∞) = w i := hwi.symm
                _ ≤ ∑ j ∈ s, w j := Finset.single_le_sum (fun _ _ => zero_le) hi
                _ ≤ 1 := hw
            exact ENNReal.top_ne_one (top_unique htop).symm)
      _ ≤ ∑ i ∈ s, w i * 1 := Finset.sum_le_sum fun i hi =>
          mul_le_mul_right ((hE i hi).lintegral_le_one P hP) _
      _ = ∑ i ∈ s, w i := by simp
      _ ≤ 1 := hw

/-- **Countable mixture of arbitrarily dependent e-variables.** -/
theorem IsEVariable.tsum {ι : Type*} [Countable ι] {H₀ : Set (Measure Ω)}
    {w : ι → ℝ≥0∞} (hw : ∑' i, w i ≤ 1) {E : ι → Ω → ℝ≥0∞}
    (hE : ∀ i, IsEVariable H₀ (E i)) :
    IsEVariable H₀ (fun ω => ∑' i, w i * E i ω) where
  aemeasurable P hP := by
    classical
    simp_rw [tsum_eq_iSup_sum]
    exact AEMeasurable.iSup fun s => Finset.aemeasurable_fun_sum s fun i _ =>
      ((hE i).aemeasurable P hP).const_mul (w i)
  lintegral_le_one P hP := by
    rw [lintegral_tsum fun i => ((hE i).aemeasurable P hP).const_mul (w i)]
    calc ∑' i, ∫⁻ ω, w i * E i ω ∂P
        = ∑' i, w i * ∫⁻ ω, E i ω ∂P :=
          tsum_congr fun i => lintegral_const_mul' _ _ (by
            by_contra htop
            have hle : (⊤ : ℝ≥0∞) ≤ 1 := by
              calc (⊤ : ℝ≥0∞) = w i := htop.symm
                _ ≤ ∑' j, w j := le_tsum w i
                _ ≤ 1 := hw
            exact ENNReal.top_ne_one (top_unique hle).symm)
      _ ≤ ∑' i, w i * 1 := tsum_le_tsum fun i =>
          mul_le_mul_right ((hE i).lintegral_le_one P hP) _
      _ = ∑' i, w i := by simp
      _ ≤ 1 := hw

/-- **Convex combination of two arbitrarily dependent e-variables.** -/
theorem IsEVariable.convex_combo {H₀ : Set (Measure Ω)} {E₁ E₂ : Ω → ℝ≥0∞}
    (hE₁ : IsEVariable H₀ E₁) (hE₂ : IsEVariable H₀ E₂) {w₁ w₂ : ℝ≥0∞} (hw : w₁ + w₂ ≤ 1) :
    IsEVariable H₀ (fun ω => w₁ * E₁ ω + w₂ * E₂ ω) := by
  have h := IsEVariable.finset_sum (Finset.univ : Finset Bool)
    (w := fun b => if b then w₁ else w₂) (by simpa using hw)
    (E := fun b => if b then E₁ else E₂) (fun b _ => by cases b <;> assumption)
  simpa [add_comm] using h

/-- **Equal-weight average `(E₁ + E₂) / 2` of two arbitrarily dependent e-variables.** -/
theorem IsEVariable.avg {H₀ : Set (Measure Ω)} {E₁ E₂ : Ω → ℝ≥0∞}
    (hE₁ : IsEVariable H₀ E₁) (hE₂ : IsEVariable H₀ E₂) :
    IsEVariable H₀ (fun ω => (E₁ ω + E₂ ω) / 2) := by
  have hw : (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ ≤ 1 := by
    rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
  have h := hE₁.convex_combo hE₂ hw
  have heq : (fun ω => (2 : ℝ≥0∞)⁻¹ * E₁ ω + (2 : ℝ≥0∞)⁻¹ * E₂ ω) =
      fun ω => (E₁ ω + E₂ ω) / 2 := by
    ext ω
    rw [div_eq_mul_inv, add_mul, mul_comm (E₁ ω), mul_comm (E₂ ω)]
  exact heq ▸ h

/-- **Product of two independent e-variables is an e-variable.** -/
theorem IsEVariable.mul_of_indepFun {H₀ : Set (Measure Ω)} {E₁ E₂ : Ω → ℝ≥0∞}
    (hE₁ : IsEVariable H₀ E₁) (hE₂ : IsEVariable H₀ E₂)
    (hind : ∀ P ∈ H₀, E₁ ⟂ᵢ[P] E₂) :
    IsEVariable H₀ (fun ω => E₁ ω * E₂ ω) where
  aemeasurable P hP := (hE₁.aemeasurable P hP).mul (hE₂.aemeasurable P hP)
  lintegral_le_one P hP := by
    change ∫⁻ ω, (E₁ * E₂) ω ∂P ≤ 1
    rw [lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun'
      (hE₁.aemeasurable P hP) (hE₂.aemeasurable P hP) (hind P hP)]
    exact (mul_le_mul' (hE₁.lintegral_le_one P hP) (hE₂.lintegral_le_one P hP)).trans_eq (one_mul 1)

/-- **Product of finitely many mutually independent e-variables is an e-variable.** -/
theorem IsEVariable.finset_prod_of_iIndepFun {ι : Type*} (s : Finset ι)
    {H₀ : Set (Measure Ω)} {E : ι → Ω → ℝ≥0∞}
    (hEm : ∀ i, Measurable (E i))
    (hE : ∀ i ∈ s, IsEVariable H₀ (E i))
    (hind : ∀ P ∈ H₀, iIndepFun E P) :
    IsEVariable H₀ (fun ω => ∏ i ∈ s, E i ω) where
  aemeasurable _ _ := (Finset.measurable_prod s fun i _ => hEm i).aemeasurable
  lintegral_le_one P hP := by
    rw [lintegral_prod_eq_prod_lintegral_of_indepFun s E (hind P hP) hEm]
    exact Finset.prod_le_one fun i hi => (hE i hi).lintegral_le_one P hP

omit [MeasurableSpace Ω] in
/-- Conditional validity on `ℱ`-measurable sets lifts to arbitrary `ℱ`-measurable nonnegative
multipliers: if `∫⁻ ω in s, X ω ∂P ≤ P s` for all `MeasurableSet[m'] s`, then
`∫⁻ ω, G ω * X ω ∂P ≤ ∫⁻ ω, G ω ∂P` for every `m'`-measurable `G : Ω → ℝ≥0∞`. -/
theorem lintegral_mul_le_of_setLIntegral_le {m' m0 : MeasurableSpace Ω} (hm : m' ≤ m0)
    {P : Measure Ω} {X : Ω → ℝ≥0∞} (hX : Measurable X)
    (hcond : ∀ s, MeasurableSet[m'] s → ∫⁻ ω in s, X ω ∂P ≤ P s)
    {G : Ω → ℝ≥0∞} (hG : Measurable[m'] G) :
    ∫⁻ ω, G ω * X ω ∂P ≤ ∫⁻ ω, G ω ∂P := by
  revert G
  apply @Measurable.ennreal_induction Ω m'
  · intro c s hs
    have hs0 : MeasurableSet s := hm s hs
    have hmul : (fun ω => s.indicator (fun _ => c) ω * X ω) =
        s.indicator (fun ω => c * X ω) := by
      ext ω
      by_cases hω : ω ∈ s <;> simp [hω]
    rw [hmul, lintegral_indicator hs0, lintegral_const_mul _ hX,
      lintegral_indicator hs0, lintegral_const, Measure.restrict_apply_univ]
    exact mul_le_mul_right (hcond s hs) c
  · intro f g _ hf _ ihf ihg
    have hf0 : Measurable f := hf.mono hm le_rfl
    simp_rw [Pi.add_apply, add_mul]
    rw [lintegral_add_left (hf0.fun_mul hX) (fun ω => g ω * X ω), lintegral_add_left hf0 g]
    exact add_le_add ihf ihg
  · intro f hf hmono ih
    have hf0 (n : ℕ) : Measurable (f n) := (hf n).mono hm le_rfl
    simp_rw [ENNReal.iSup_mul]
    rw [lintegral_iSup (fun n => (hf0 n).fun_mul hX) (fun _ _ h ω => mul_le_mul_left (hmono h ω) _),
      lintegral_iSup hf0 hmono]
    exact iSup_le fun n => (ih n).trans (le_iSup (fun n => ∫⁻ ω, f n ω ∂P) n)

omit [MeasurableSpace Ω] in
/-- **Product of conditionally valid sequential e-variables:** if `X k` is `ℱ (k + 1)`-measurable
and satisfies conditional validity `∫⁻ ω in s, X k ω ∂P ≤ P s` for every `ℱ k`-measurable event
`s`, then the running product `∏ k ∈ Finset.range n, X k` is an e-variable for every `n : ℕ`. -/
theorem isEVariable_finset_prod_of_cond_le {m0 : MeasurableSpace Ω} (ℱ : Filtration ℕ m0)
    {H₀ : Set (Measure Ω)} (hH : ∀ P ∈ H₀, P univ ≤ 1)
    {X : ℕ → Ω → ℝ≥0∞} (hXm : ∀ k, Measurable[ℱ (k + 1)] (X k))
    (hcond : ∀ P ∈ H₀, ∀ k s, MeasurableSet[ℱ k] s → ∫⁻ ω in s, X k ω ∂P ≤ P s)
    (n : ℕ) :
    IsEVariable H₀ (fun ω => ∏ k ∈ Finset.range n, X k ω) where
  aemeasurable _ _ := (Finset.measurable_prod (Finset.range n) fun k _ =>
    (hXm k).mono (ℱ.le (k + 1)) le_rfl).aemeasurable
  lintegral_le_one P hP := by
    induction n with
    | zero => simpa using hH P hP
    | succ n ih =>
      simp_rw [Finset.prod_range_succ]
      have hG : Measurable[ℱ n] (fun ω => ∏ k ∈ Finset.range n, X k ω) :=
        Finset.measurable_prod (Finset.range n) fun k hk =>
          (hXm k).mono (ℱ.mono (Nat.succ_le_of_lt (Finset.mem_range.mp hk))) le_rfl
      have hXn : Measurable (X n) := (hXm n).mono (ℱ.le (n + 1)) le_rfl
      exact (lintegral_mul_le_of_setLIntegral_le (ℱ.le n) hXn (hcond P hP n) hG).trans ih

/-- **Exact likelihood ratio is an e-variable for a simple null:** for any sub-probability measure
`Q` (`Q univ ≤ 1`) and any measure `P`, the Radon–Nikodym derivative `Q.rnDeriv P` is an e-variable
for `{P}` (even without `Q ≪ P`). -/
theorem isEVariable_rnDeriv {P Q : Measure Ω} (hQ : Q univ ≤ 1) :
    IsEVariable {P} (Q.rnDeriv P) where
  aemeasurable R hR := by
    obtain rfl : R = P := Set.mem_singleton_iff.mp hR
    exact (Q.measurable_rnDeriv R).aemeasurable
  lintegral_le_one R hR := by
    obtain rfl : R = P := Set.mem_singleton_iff.mp hR
    exact (Measure.lintegral_rnDeriv_le (μ := Q) (ν := R)).trans hQ

/-- **Dominated density ratio is an e-variable:** if `P = μ.withDensity p`, `p ≤ d` pointwise,
and `q` is a measurable sub-probability density (`∫⁻ x, q x ∂μ ≤ 1`), then `q / d` is an
e-variable for `{P}`. -/
theorem isEVariable_density_div_of_le {μ : Measure Ω} {p d q : Ω → ℝ≥0∞}
    (hp : Measurable p) (hd : Measurable d) (hq : Measurable q)
    (hpd : ∀ ω, p ω ≤ d ω) (hq1 : ∫⁻ ω, q ω ∂μ ≤ 1) :
    IsEVariable {μ.withDensity p} (fun ω => q ω / d ω) where
  aemeasurable R hR := by
    obtain rfl : R = μ.withDensity p := Set.mem_singleton_iff.mp hR
    exact (hq.div hd).aemeasurable
  lintegral_le_one R hR := by
    obtain rfl : R = μ.withDensity p := Set.mem_singleton_iff.mp hR
    change ∫⁻ ω, (q / d) ω ∂(μ.withDensity p) ≤ 1
    rw [lintegral_withDensity_eq_lintegral_mul _ hp (hq.div hd)]
    refine (lintegral_mono fun ω => ?_).trans hq1
    change p ω * (q ω / d ω) ≤ q ω
    rcases eq_or_ne (d ω) 0 with h0 | h0
    · simp [nonpos_iff_eq_zero.mp (h0 ▸ hpd ω)]
    · rcases eq_or_ne (d ω) ⊤ with htop | htop
      · simp [htop]
      · exact (mul_le_mul_left (hpd ω) _).trans_eq
          (by rw [mul_comm, ENNReal.div_mul_cancel h0 htop])

/-- **Density ratio is an e-variable for a simple null:** if `P = μ.withDensity p` and `q` is a
measurable sub-probability density (`∫⁻ x, q x ∂μ ≤ 1`), then `q / p` is an e-variable for `{P}`.
-/
theorem isEVariable_density_div {μ : Measure Ω} {p q : Ω → ℝ≥0∞}
    (hp : Measurable p) (hq : Measurable q) (hq1 : ∫⁻ ω, q ω ∂μ ≤ 1) :
    IsEVariable {μ.withDensity p} (fun ω => q ω / p ω) :=
  isEVariable_density_div_of_le hp hp hq (fun _ => le_rfl) hq1

end Merging

/-! ### Non-vacuity and concrete witnesses -/

private example : IsEVariable ({Measure.dirac ()} : Set (Measure Unit)) (fun _ => (1 : ℝ≥0∞)) :=
  isEVariable_one fun _ hP => by simp [Set.mem_singleton_iff.mp hP]

private example : IsAdmissibleCalibrator (vovkWangCalibrator (1 / 2)) :=
  isAdmissibleCalibrator_vovkWang (by norm_num) (by norm_num)

end Cslib.Probability.AnytimeValid
