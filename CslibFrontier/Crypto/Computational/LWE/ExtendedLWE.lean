/-
Copyright (c) 2026 Anthropic, PBC, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.LWE.ExtendedLWE.Defs
public import CslibFrontier.Crypto.Computational.LWE.ExtendedLWE.FirstErrorless
public import CslibFrontier.Crypto.Computational.LWE.ExtendedLWE.Kernel
public import CslibFrontier.Crypto.Computational.LWE.ExtendedLWE.Quality

import CslibFrontier.Crypto.Computational.LWE.CompositeNormalForm
import CslibFrontier.Crypto.Computational.LWE.ExtendedLWE.RealReduction
import CslibFrontier.Crypto.Computational.LWE.ExtendedLWE.UnifReduction
import CslibFrontier.Foundations.MeasureTheory.Measure.ProdMap
import CslibFrontier.Foundations.MeasureTheory.Measure.TotalVariation.Integral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Extended LWE Reductions ([BrakerskiLangloisPeikertRegevStehle2013], Section 4.2)

This module formalizes the `noncomputable` exact distributional and total-variation intermediate
reduction steps of Section 4.2 of [BrakerskiLangloisPeikertRegevStehle2013], adapted from
`anthropics/formal-math` (`QL.Cited.BLPRS13.Extended`, commit
`6bb031d7ecd6f25331359cd20e5d4333f389da9b`), toward the concrete polynomial-time result (`#16720`).
All bounds hold against arbitrary measurable `[0, 1]`-valued distinguishers without modeling
PPT runtime bounds or constructive wrappers for `extLWEReduceDist` / `extLWEReduceDistAdaptive` /
`multiExtLWEHybDist`.

## Main definitions

* `Cslib.Crypto.LWE.ExtendedLWE.extLWEReduceDist`, `extLWEReduceDistAdaptive`: fixed-hint and
  two-stage adaptive pullback distinguishers on FirstErrorless LWE induced by `extLWERedKernel`
  (with measurability/`[0, 1]` bounds `measurable_extLWEReduceDist`, `extLWEReduceDist_mem_Icc`,
  `measurable_extLWEReduceDistAdaptive`, `extLWEReduceDistAdaptive_mem_Icc`).
* `Cslib.Crypto.LWE.ExtendedLWE.extColReal`, `extColUnif`: single-column real (`extColReal`,
  conditioned on shared matrix `A`) and uniform (`extColUnif`, independent of `A`) `extLWE`
  distributions.
* `Cslib.Crypto.LWE.ExtendedLWE.multiExtLWEHybDist`: hybrid single-secret reduction distinguisher
  for Lemma 4.8 (with measurability/`[0, 1]` bounds `multiExtLWEHybDist_stage2_meas`,
  `multiExtLWEHybDist_mem_Icc`).
* Re-exports the ExtendedLWE submodules (defining `extLWEAdvantage`,
  `firstErrorlessReduceDist`, `HasBasisQuality`, and `extLWERedKernel`).

## Main results

* `Cslib.Crypto.LWE.ExtendedLWE.firstErrorlessToExtLWE`, `firstErrorlessToExtLWE_avg`,
  `firstErrorlessToExtLWE_adaptive`: fixed-secret, averaged-secret, and two-stage adaptive
  explicit-distinguisher exact distributional / TV-distance inequalities toward Lemma 4.7 of
  [BrakerskiLangloisPeikertRegevStehle2013] (pp. 15–16).
* `Cslib.Crypto.LWE.ExtendedLWE.firstErrorlessToExtLWE_of_log_le`,
  `firstErrorlessToExtLWE_binary`: explicit-distinguisher corollaries combining
  `CompositeNormalForm.smoothingParameter_gridLattice_le` (proved via [MicciancioRegev2007]
  Lemma 3.3 / `λ_m(ℤ^m) ≤ 1`, matching the BLPRS13 Lemma 2.5 `gridLattice` formula) and
  Claim 4.6 (p. 15).
* `Cslib.Crypto.LWE.ExtendedLWE.extLWEHyb`, `extLWEHyb_le_mul`, `extLWEHyb_adaptive`,
  `extLWEHyb_adaptive_le_mul`: exact explicit-distinguisher and `t * δ` multi-secret (`t ≥ 0`)
  hybrid bounds toward Lemma 4.8 of [BrakerskiLangloisPeikertRegevStehle2013] (pp. 16–17).

## References

* [Z. Brakerski, A. Langlois, C. Peikert, O. Regev, and D. Stehlé, *Classical Hardness of
  Learning with Errors*][BrakerskiLangloisPeikertRegevStehle2013], Section 2 (Lemma 2.5, p. 7),
  Section 4.1 (Definition 4.2, p. 13; Lemma 4.3, pp. 13–14), and Section 4.2 (Definitions 4.4–4.5,
  p. 15; Claim 4.6, p. 15; Lemma 4.7, pp. 15–16; Lemma 4.8, pp. 16–17 of arXiv:1306.0281v1).
-/

open scoped BigOperators
open ProbabilityTheory MeasureTheory
open Cslib.Crypto.LWE.ModulusSwitch
open Cslib.Crypto.SIS.MR07

namespace Cslib.Crypto.LWE.ExtendedLWE

public section

/-! ## Reduction Distinguisher -/

/-- Pullback distinguisher on `FirstErrorless` induced by applying `extLWERedKernel` before `D`. -/
@[expose] noncomputable def extLWEReduceDist {m n : ℕ} (q : ℕ) (z : Fin m → ℤ) (ξ α : ℝ)
    {s_p : ℝ} (U : Matrix (Fin m) (Fin m) ℤ) (hs_p : 0 < s_p)
    (D : (Fin m → (Fin n → ZMod q) × ZMod q) × ℤ → ℝ)
    (x_fe : Fin m → (Fin n → ZMod q) × UnitAddCircle) : ℝ :=
  ∫ y, D y ∂extLWERedKernel q z ξ α U hs_p x_fe

lemma measurable_extLWEReduceDist {m n : ℕ} (q : ℕ) [NeZero q] (z : Fin m → ℤ) (ξ α : ℝ)
    {s_p : ℝ} (U : Matrix (Fin m) (Fin m) ℤ) (hs_p : 0 < s_p)
    (D : (Fin m → (Fin n → ZMod q) × ZMod q) × ℤ → ℝ) :
    Measurable (extLWEReduceDist (n := n) q z ξ α U hs_p D) :=
  ((measurable_of_countable D).stronglyMeasurable.integral_kernel
    (κ := ⟨extLWERedKernel q z ξ α U hs_p,
      measurable_extLWERedKernel q z ξ α U hs_p⟩)).measurable

lemma extLWEReduceDist_mem_Icc {m n : ℕ} (q : ℕ) [NeZero q] (z : Fin m → ℤ) (ξ α : ℝ)
    {s_p : ℝ} (U : Matrix (Fin m) (Fin m) ℤ) (hs_p : 0 < s_p)
    {D : (Fin m → (Fin n → ZMod q) × ZMod q) × ℤ → ℝ}
    (hD_bd : ∀ y, D y ∈ Set.Icc 0 1) (x_fe : Fin m → (Fin n → ZMod q) × UnitAddCircle) :
    extLWEReduceDist q z ξ α U hs_p D x_fe ∈ Set.Icc 0 1 :=
  Cslib.ForMathlib.MeasureTheory.integral_mem_Icc _ hD_bd

private lemma integral_bind_eq_of_bound {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (ρ : Measure α) [IsProbabilityMeasure ρ] (κ : α → Measure β) (hmκ : Measurable κ)
    [∀ a, IsProbabilityMeasure (κ a)] {f : β → ℝ} (hf_m : Measurable f)
    (hf_bd : ∀ y, f y ∈ Set.Icc 0 1) :
    ∫ y, f y ∂(κ ∘ₘ ρ) = ∫ x, ∫ y, f y ∂κ x ∂ρ := by
  have _ : IsProbabilityMeasure (κ ∘ₘ ρ) :=
    isProbabilityMeasure_bind hmκ.aemeasurable (.of_forall fun _ => inferInstance)
  have hint : Integrable f (((⟨κ, hmκ⟩ : ProbabilityTheory.Kernel α β) ∘ₖ
      ProbabilityTheory.Kernel.const Unit ρ) ()) := by
    rw [← Measure.comp_eq_comp_const_apply]
    exact Integrable.of_mem_Icc 0 1 hf_m.aemeasurable (.of_forall hf_bd)
  simpa only [← Measure.comp_eq_comp_const_apply, Kernel.const_apply, Kernel.coe_mk] using
    ProbabilityTheory.Kernel.integral_comp hint

/-! ## Lemma 4.7: First-Errorless to Extended LWE -/

private lemma firstErrorlessToExtLWE_kernel_bounds {n m q : ℕ} [NeZero q] [NeZero m]
    (s_dist : PMF (Fin n → ZMod q)) {z : Fin m → ℤ} {ξ α s_p ε : ℝ} (hξ : 0 < ξ) (hα : 0 < α)
    (hs_p : 0 < s_p) (hε : 0 < ε) (hη_s : ZLattice.smoothingParameter (gridLattice m q) ε ≤ s_p)
    (hη_α : ZLattice.smoothingParameter (gridLattice (m - 1) q) ε ≤ α)
    (U : Matrix (Fin m) (Fin m) ℤ) (hU : IsQualityBasis z ξ U)
    {D : (Fin m → (Fin n → ZMod q) × ZMod q) × ℤ → ℝ}
    (hD_bd : ∀ y, D y ∈ Set.Icc 0 1) :
    let t := √((ξ * α) ^ 2 + s_p ^ 2)
    have ht : 0 < t := Real.sqrt_pos.mpr (by positivity)
    let μ_fe_real := (fun s => firstErrorlessRealVec m q s (torusGaussian α)) ∘ₘ s_dist.toMeasure
    let B := extLWEReduceDist (n := n) q z ξ α U hs_p D
    |∫ y, D y ∂extLWERealAvg m q s_dist ht z - ∫ x, B x ∂μ_fe_real| ≤ 2 * ε ∧
    |∫ y, D y ∂extLWEUnifSample n m q ht z -
        ∫ x, B x ∂firstErrorlessUnifVec n m q| ≤ 2 * ε := by
  intro t ht μ_fe_real B
  have hD_meas : Measurable D := measurable_of_countable D
  let K := extLWERedKernel (n := n) q z ξ α U hs_p
  have hmK : Measurable K := measurable_extLWERedKernel q z ξ α U hs_p
  let κ₁ := fun s : Fin n → ZMod q => K ∘ₘ (firstErrorlessRealVec m q s (torusGaussian α))
  let κ₂ := fun s : Fin n → ZMod q => extLWERealSample m q s ht z
  have _ : IsProbabilityMeasure μ_fe_real :=
    isProbabilityMeasure_bind (measurable_of_countable _).aemeasurable
      (.of_forall fun _ => inferInstance)
  have h1 : |∫ y, D y ∂extLWERealAvg m q s_dist ht z - ∫ y, D y ∂(K ∘ₘ μ_fe_real)| ≤ 2 * ε := by
    have hk_eq (κ : (Fin n → ZMod q) → Measure ((Fin m → (Fin n → ZMod q) × ZMod q) × ℤ))
        [∀ s, IsProbabilityMeasure (κ s)] :
        ∫ y, D y ∂(κ ∘ₘ s_dist.toMeasure) =
          ∑ s : Fin n → ZMod q, (s_dist s).toReal * ∫ y, D y ∂κ s := by
      rw [integral_bind_eq_of_bound _ κ (measurable_of_countable _) hD_meas hD_bd,
        integral_fintype Integrable.of_finite]
      exact Finset.sum_congr rfl fun s _ => by simp [Measure.real_def, smul_eq_mul]
    rw [Measure.bind_bind (measurable_of_countable _).aemeasurable hmK.aemeasurable,
      hk_eq κ₁, show extLWERealAvg m q s_dist ht z = κ₂ ∘ₘ s_dist.toMeasure from rfl, hk_eq κ₂,
      ← Finset.sum_sub_distrib]
    calc |∑ s, ((s_dist s).toReal * ∫ y, D y ∂κ₂ s - (s_dist s).toReal * ∫ y, D y ∂κ₁ s)|
        ≤ ∑ s, |(s_dist s).toReal * ∫ y, D y ∂κ₂ s - (s_dist s).toReal * ∫ y, D y ∂κ₁ s| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ s, (s_dist s).toReal * |∫ y, D y ∂κ₂ s - ∫ y, D y ∂κ₁ s| :=
          Finset.sum_congr rfl fun s _ => by
            rw [← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
      _ ≤ ∑ s, (s_dist s).toReal * (2 * ε) := Finset.sum_le_sum fun s _ => by
          have htv := tvDist_extLWERedKernel_real_le s hξ hα hs_p hε hη_s U hU
          dsimp only at htv
          rw [MeasureTheory.tvDist_comm] at htv
          exact mul_le_mul_of_nonneg_left (by
            linarith [Cslib.ForMathlib.MeasureTheory.abs_integral_sub_le_tvDist_div_two
              (κ₂ s) (κ₁ s) hD_meas hD_bd]) ENNReal.toReal_nonneg
      _ = 2 * ε := by rw [← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal s_dist, one_mul]
  have h2 : |∫ y, D y ∂(K ∘ₘ (firstErrorlessUnifVec n m q)) -
      ∫ y, D y ∂extLWEUnifSample n m q ht z| ≤ 2 * ε := by
    have htv_u := tvDist_extLWERedKernel_unif_le (n := n) hξ hα hs_p hε hη_s hη_α U hU
    linarith [Cslib.ForMathlib.MeasureTheory.abs_integral_sub_le_tvDist_div_two
      (K ∘ₘ (firstErrorlessUnifVec n m q)) (extLWEUnifSample n m q ht z) hD_meas hD_bd]
  rw [integral_bind_eq_of_bound μ_fe_real K hmK hD_meas hD_bd] at h1
  rw [integral_bind_eq_of_bound (firstErrorlessUnifVec n m q) K hmK hD_meas hD_bd] at h2
  exact ⟨h1, abs_sub_comm (∫ x, B x ∂firstErrorlessUnifVec n m q) _ ▸ h2⟩

private lemma pos_of_smoothingParameter_gridLattice_le {m q : ℕ} [NeZero q] [NeZero m]
    {s_p ε : ℝ} (hε : 0 < ε) (hη_s : ZLattice.smoothingParameter (gridLattice m q) ε ≤ s_p) :
    0 < s_p := by
  have _ : IsZLattice ℝ (gridLattice m q) := isZLattice_gridLattice (NeZero.pos q)
  have _ : Nonempty (Fin m) := ⟨⟨0, NeZero.pos m⟩⟩
  exact (ZLattice.smoothingParameter_pos (gridLattice m q) hε).trans_le hη_s

/-- Exact distributional step toward `#16720` (averaged over arbitrary `s_dist`,
[BrakerskiLangloisPeikertRegevStehle2013], Lemma 4.7, pp. 15–16) without modeling PPT runtime
bounds: given an explicit quality-`ξ` unimodular basis `U` for `z`, the explicit pullback
distinguisher `extLWEReduceDist` bounds `extLWEAdvantage` for arbitrary `s_dist` up to `4 * ε`. -/
theorem firstErrorlessToExtLWE_avg {n m q : ℕ} [NeZero q] [NeZero m]
    (s_dist : PMF (Fin n → ZMod q)) {z : Fin m → ℤ} {ξ α s_p ε : ℝ} (hξ : 0 < ξ) (hα : 0 < α)
    (hε : 0 < ε) (hη_s : ZLattice.smoothingParameter (gridLattice m q) ε ≤ s_p)
    (hη_α : ZLattice.smoothingParameter (gridLattice (m - 1) q) ε ≤ α)
    (U : Matrix (Fin m) (Fin m) ℤ) (hU : IsQualityBasis z ξ U)
    {D : (Fin m → (Fin n → ZMod q) × ZMod q) × ℤ → ℝ}
    (hD_bd : ∀ y, D y ∈ Set.Icc 0 1) :
    let t := √((ξ * α) ^ 2 + s_p ^ 2)
    have hs_p : 0 < s_p := by exact pos_of_smoothingParameter_gridLattice_le hε hη_s
    have ht : 0 < t := Real.sqrt_pos.mpr (by positivity)
    let B := extLWEReduceDist (n := n) q z ξ α U hs_p D
    extLWEAdvantage m q s_dist ht z D ≤
      |∫ x, B x ∂((fun s => firstErrorlessRealVec m q s (torusGaussian α)) ∘ₘ s_dist.toMeasure) -
        ∫ x, B x ∂firstErrorlessUnifVec n m q| + 4 * ε := by
  intro t hs_p ht B
  obtain ⟨h1, h2⟩ := firstErrorlessToExtLWE_kernel_bounds s_dist hξ hα hs_p hε hη_s hη_α U hU hD_bd
  rw [extLWEAdvantage]
  let μ_fe_real := (fun s => firstErrorlessRealVec m q s (torusGaussian α)) ∘ₘ s_dist.toMeasure
  have h2' : |∫ x, B x ∂firstErrorlessUnifVec n m q - ∫ y, D y ∂extLWEUnifSample n m q ht z| ≤
      2 * ε := by
    rw [abs_sub_comm]
    exact h2
  linarith [abs_sub_le (∫ y, D y ∂extLWERealAvg m q s_dist ht z) (∫ x, B x ∂μ_fe_real)
    (∫ y, D y ∂extLWEUnifSample n m q ht z),
    abs_sub_le (∫ x, B x ∂μ_fe_real) (∫ x, B x ∂firstErrorlessUnifVec n m q)
      (∫ y, D y ∂extLWEUnifSample n m q ht z)]

/-- Exact distributional / total-variation step toward `#16720` (fixed secret & fixed `z`,
[BrakerskiLangloisPeikertRegevStehle2013], Lemma 4.7, pp. 15–16) without modeling PPT runtime
bounds: `FirstErrorless` with `torusGaussian α` reduces to `extLWE` with
`discreteGaussian (gridLattice m q) t 0` for `t = √((ξ * α) ^ 2 + s_p ^ 2)` within full-`L¹`
`tvDist ≤ 4 * ε` (half-`L¹` `≤ 2 * ε`) per side (total loss at most `4 * ε`). -/
theorem firstErrorlessToExtLWE {n m q : ℕ} [NeZero q] [NeZero m] (s : Fin n → ZMod q)
    {z : Fin m → ℤ} {ξ α s_p ε : ℝ} (hξ : 0 < ξ) (hα : 0 < α) (hs_p : 0 < s_p)
    (hε : 0 < ε) (hη_s : ZLattice.smoothingParameter (gridLattice m q) ε ≤ s_p)
    (hη_α : ZLattice.smoothingParameter (gridLattice (m - 1) q) ε ≤ α)
    (U : Matrix (Fin m) (Fin m) ℤ) (hU : IsQualityBasis z ξ U)
    {D : (Fin m → (Fin n → ZMod q) × ZMod q) × ℤ → ℝ}
    (hD_bd : ∀ y, D y ∈ Set.Icc 0 1) :
    let t := √((ξ * α) ^ 2 + s_p ^ 2)
    have ht : 0 < t := Real.sqrt_pos.mpr (by positivity)
    |∫ y, D y ∂extLWERealSample m q s ht z - ∫ y, D y ∂extLWEUnifSample n m q ht z| ≤
      |∫ x, extLWEReduceDist q z ξ α U hs_p D x
          ∂firstErrorlessRealVec m q s (torusGaussian α) -
        ∫ x, extLWEReduceDist q z ξ α U hs_p D x
          ∂firstErrorlessUnifVec n m q| + 4 * ε := by
  simpa [extLWEAdvantage, extLWERealAvg, PMF.toMeasure_pure,
    Measure.dirac_bind (measurable_of_countable _)] using
    firstErrorlessToExtLWE_avg (PMF.pure s) hξ hα hε hη_s hη_α U hU hD_bd

private lemma measurable_stage2_kernel_uncurry {Γ α δ β : Type*} [MeasurableSpace Γ]
    [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α] [MeasurableSpace δ]
    [MeasurableSpace β] (stage2 : Γ → β → ℝ)
    (h2_meas : Measurable (Function.uncurry stage2))
    (κ : α → δ → Measure β) (hκ : ∀ a, Measurable (κ a))
    (hbound : ∀ a d, κ a d Set.univ ≤ 1) :
    Measurable fun q : (α × Γ) × δ => ∫ y, stage2 q.fst.snd y ∂κ q.fst.fst q.snd := by
  let κ' : ProbabilityTheory.Kernel ((α × Γ) × δ) β :=
    ⟨fun q => κ q.1.1 q.2,
      have hκ' : Measurable fun p : α × δ => κ p.1 p.2 :=
        measurable_from_prod_countable_right hκ
      hκ'.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)⟩
  have _ : ProbabilityTheory.IsFiniteKernel κ' := ⟨1, ENNReal.one_lt_top, fun q => hbound q.1.1 q.2⟩
  have hf : StronglyMeasurable
      (Function.uncurry fun q : (α × Γ) × δ => stage2 q.1.2) :=
    (h2_meas.comp
      ((measurable_snd.comp (measurable_fst.comp measurable_fst)).prodMk
        measurable_snd)).stronglyMeasurable
  exact (hf.integral_kernel_prod_right (κ := κ')).measurable

/-- Two-stage adaptive pullback distinguisher on `FirstErrorless` induced by sampling `(z, st)`
from `stage1`, applying `extLWERedKernel` with basis `Ufn z`, and evaluating `stage2 st`. -/
@[expose] noncomputable def extLWEReduceDistAdaptive {m n : ℕ} {Γ : Type*} [MeasurableSpace Γ]
    (q : ℕ) (ξ α : ℝ) {s_p : ℝ} (Ufn : (Fin m → ℤ) → Matrix (Fin m) (Fin m) ℤ) (hs_p : 0 < s_p)
    (stage1 : Measure ((Fin m → ℤ) × Γ))
    (stage2 : Γ → (Fin m → (Fin n → ZMod q) × ZMod q) × ℤ → ℝ)
    (x_fe : Fin m → (Fin n → ZMod q) × UnitAddCircle) : ℝ :=
  ∫ p, extLWEReduceDist q p.fst ξ α (Ufn p.fst) hs_p (stage2 p.snd) x_fe ∂stage1

/-- Measurability of `extLWEReduceDistAdaptive` in the `FirstErrorless` sample tuple. -/
lemma measurable_extLWEReduceDistAdaptive {m n : ℕ} {Γ : Type*} [MeasurableSpace Γ]
    (q : ℕ) [NeZero q] (ξ α : ℝ) {s_p : ℝ} (Ufn : (Fin m → ℤ) → Matrix (Fin m) (Fin m) ℤ)
    (hs_p : 0 < s_p) (stage1 : Measure ((Fin m → ℤ) × Γ)) [SFinite stage1]
    (stage2 : Γ → (Fin m → (Fin n → ZMod q) × ZMod q) × ℤ → ℝ)
    (h2_meas : Measurable (Function.uncurry stage2)) :
    Measurable (extLWEReduceDistAdaptive (n := n) q ξ α Ufn hs_p stage1 stage2) :=
  (measurable_stage2_kernel_uncurry stage2 h2_meas
    (fun z => extLWERedKernel (n := n) q z ξ α (Ufn z) hs_p)
    (fun z => measurable_extLWERedKernel q z ξ α (Ufn z) hs_p)
    (fun _ _ => measure_univ.le)).stronglyMeasurable.integral_prod_left.measurable

/-- Range bound showing `extLWEReduceDistAdaptive` takes values in `[0, 1]`. -/
lemma extLWEReduceDistAdaptive_mem_Icc {m n : ℕ} {Γ : Type*} [MeasurableSpace Γ]
    (q : ℕ) [NeZero q] (ξ α : ℝ) {s_p : ℝ} (Ufn : (Fin m → ℤ) → Matrix (Fin m) (Fin m) ℤ)
    (hs_p : 0 < s_p) (stage1 : Measure ((Fin m → ℤ) × Γ)) [IsProbabilityMeasure stage1]
    {stage2 : Γ → (Fin m → (Fin n → ZMod q) × ZMod q) × ℤ → ℝ}
    (h2_bd : ∀ γ y, stage2 γ y ∈ Set.Icc 0 1)
    (x_fe : Fin m → (Fin n → ZMod q) × UnitAddCircle) :
    extLWEReduceDistAdaptive q ξ α Ufn hs_p stage1 stage2 x_fe ∈ Set.Icc 0 1 :=
  Cslib.ForMathlib.MeasureTheory.integral_mem_Icc stage1 fun p =>
    extLWEReduceDist_mem_Icc q p.fst ξ α (Ufn p.fst) hs_p (h2_bd p.snd) x_fe

private lemma measurable_eval_countable {Γ α β : Type*} [MeasurableSpace Γ]
    [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] (stage2 : Γ → β → ℝ) (h2_meas : Measurable (Function.uncurry stage2))
    (ρ_of : α → Measure β) (hρ : ∀ a, IsProbabilityMeasure (ρ_of a)) :
    Measurable fun p : α × Γ => ∫ y, stage2 p.snd y ∂ρ_of p.fst :=
  (measurable_stage2_kernel_uncurry (δ := Unit) stage2 h2_meas (fun a _ => ρ_of a)
    (fun _ => measurable_const) fun a _ => (@measure_univ _ _ (ρ_of a) (hρ a)).le).comp
    (measurable_id.prodMk (measurable_const : Measurable fun _ : α × Γ => ()))

private lemma integrable_eval_countable {Γ α β : Type*} [MeasurableSpace Γ]
    [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α] [MeasurableSpace β]
    {μ : Measure (α × Γ)} [IsProbabilityMeasure μ] (stage2 : Γ → β → ℝ)
    (h2_meas : Measurable (Function.uncurry stage2)) (h2_bd : ∀ γ y, stage2 γ y ∈ Set.Icc 0 1)
    (ρ_of : α → Measure β) (hρ : ∀ a, IsProbabilityMeasure (ρ_of a)) :
    Integrable (fun p : α × Γ => ∫ y, stage2 p.snd y ∂ρ_of p.fst) μ :=
  Integrable.of_mem_Icc 0 1 (measurable_eval_countable stage2 h2_meas ρ_of hρ).aemeasurable
    (.of_forall fun p =>
      @Cslib.ForMathlib.MeasureTheory.integral_mem_Icc _ _ (ρ_of p.fst) (hρ p.fst) _
        (h2_bd p.snd))

/-- Exact two-stage adaptive distributional step toward `#16720` (BLPRS13 Lemma 4.7,
[BrakerskiLangloisPeikertRegevStehle2013], pp. 15–16) without modeling PPT runtime bounds: given
an explicit basis selector `Ufn` such that `IsQualityBasis p.fst ξ (Ufn p.fst)` holds almost
surely under `stage1`, the explicit adaptive pullback distinguisher `extLWEReduceDistAdaptive`
bounds `extLWEAdaptiveAdvantage` up to `4 * ε`. -/
theorem firstErrorlessToExtLWE_adaptive {n m q : ℕ} [NeZero q] [NeZero m] {Γ : Type*}
    [MeasurableSpace Γ] (s_dist : PMF (Fin n → ZMod q)) {ξ α s_p ε : ℝ} (hξ : 0 < ξ)
    (hα : 0 < α) (hε : 0 < ε)
    (hη_s : ZLattice.smoothingParameter (gridLattice m q) ε ≤ s_p)
    (hη_α : ZLattice.smoothingParameter (gridLattice (m - 1) q) ε ≤ α)
    (stage1 : Measure ((Fin m → ℤ) × Γ)) [IsProbabilityMeasure stage1]
    (Ufn : (Fin m → ℤ) → Matrix (Fin m) (Fin m) ℤ)
    (hqual : ∀ᵐ p ∂stage1, IsQualityBasis p.fst ξ (Ufn p.fst))
    (stage2 : Γ → (Fin m → (Fin n → ZMod q) × ZMod q) × ℤ → ℝ)
    (h2_meas : Measurable (Function.uncurry stage2))
    (h2_bd : ∀ γ y, stage2 γ y ∈ Set.Icc 0 1) :
    let t := √((ξ * α) ^ 2 + s_p ^ 2)
    have hs_p : 0 < s_p := by exact pos_of_smoothingParameter_gridLattice_le hε hη_s
    have ht : 0 < t := Real.sqrt_pos.mpr (by positivity)
    let B := extLWEReduceDistAdaptive (n := n) q ξ α Ufn hs_p stage1 stage2
    extLWEAdaptiveAdvantage s_dist ht stage1 stage2 ≤
      |∫ x, B x ∂((fun s => firstErrorlessRealVec m q s (torusGaussian α)) ∘ₘ
          s_dist.toMeasure) -
        ∫ x, B x ∂firstErrorlessUnifVec n m q| + 4 * ε := by
  intro t hs_p ht B
  let B_pos (p : (Fin m → ℤ) × Γ) (x : Fin m → (Fin n → ZMod q) × UnitAddCircle) : ℝ :=
    extLWEReduceDist q p.fst ξ α (Ufn p.fst) hs_p (stage2 p.snd) x
  have hm_joint : Measurable (Function.uncurry B_pos) :=
    measurable_stage2_kernel_uncurry stage2 h2_meas
      (fun z => extLWERedKernel (n := n) q z ξ α (Ufn z) hs_p)
      (fun z => measurable_extLWERedKernel q z ξ α (Ufn z) hs_p)
      (fun _ _ => measure_univ.le)
  have hB_pos_bd (p x) : B_pos p x ∈ Set.Icc 0 1 :=
    extLWEReduceDist_mem_Icc q p.fst ξ α (Ufn p.fst) hs_p (h2_bd p.snd) x
  let μ_fe_real := (fun s => firstErrorlessRealVec m q s (torusGaussian α)) ∘ₘ s_dist.toMeasure
  have _ : IsProbabilityMeasure μ_fe_real := isProbabilityMeasure_bind
    (measurable_of_countable _).aemeasurable (.of_forall fun _ => inferInstance)
  let f1 (p : (Fin m → ℤ) × Γ) := ∫ y, stage2 p.snd y ∂extLWERealAvg m q s_dist ht p.fst
  let f2 (p : (Fin m → ℤ) × Γ) := ∫ y, stage2 p.snd y ∂extLWEUnifSample n m q ht p.fst
  let g (ρ : Measure (Fin m → (Fin n → ZMod q) × UnitAddCircle)) (p : (Fin m → ℤ) × Γ) :=
    ∫ x, B_pos p x ∂ρ
  have hf1_int : Integrable f1 stage1 := integrable_eval_countable stage2 h2_meas h2_bd
    (extLWERealAvg m q s_dist ht) fun _ => inferInstance
  have hf2_int : Integrable f2 stage1 := integrable_eval_countable stage2 h2_meas h2_bd
    (extLWEUnifSample n m q ht) fun _ => inferInstance
  have hg_int (ρ : _) [IsProbabilityMeasure ρ] : Integrable (g ρ) stage1 :=
    Integrable.of_mem_Icc 0 1
      hm_joint.stronglyMeasurable.integral_prod_right.measurable.aemeasurable
      (.of_forall fun p => Cslib.ForMathlib.MeasureTheory.integral_mem_Icc _ (hB_pos_bd p))
  have hswap (ρ : _) [IsProbabilityMeasure ρ] : ∫ p, g ρ p ∂stage1 = ∫ x, B x ∂ρ :=
    MeasureTheory.integral_integral_swap
      (Integrable.of_mem_Icc 0 1 hm_joint.aemeasurable (.of_forall fun ⟨p, x⟩ => hB_pos_bd p x))
  let diff (p : (Fin m → ℤ) × Γ) := g μ_fe_real p - g (firstErrorlessUnifVec n m q) p
  have hg_sub := (hg_int μ_fe_real).sub (hg_int (firstErrorlessUnifVec n m q))
  have hae : ∀ᵐ p ∂stage1, |(f1 p - f2 p) - diff p| ≤ 4 * ε := hqual.mono fun p hp => by
    obtain ⟨h1, h2⟩ := firstErrorlessToExtLWE_kernel_bounds s_dist hξ hα hs_p hε hη_s hη_α
      (Ufn p.fst) hp (h2_bd p.snd)
    rw [show (f1 p - f2 p) - diff p =
      (f1 p - g μ_fe_real p) - (f2 p - g (firstErrorlessUnifVec n m q) p) by ring]
    exact (abs_sub _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
  have hdiff_int := (hf1_int.sub hf2_int).sub hg_sub
  rw [extLWEAdaptiveAdvantage, ← integral_sub hf1_int hf2_int,
    show (fun p => f1 p - f2 p) = fun p => diff p + (f1 p - f2 p - diff p) from
      funext fun _ => by ring,
    integral_add (f := diff) (g := fun p => f1 p - f2 p - diff p) hg_sub hdiff_int,
    integral_sub (hg_int _) (hg_int _), hswap μ_fe_real, hswap (firstErrorlessUnifVec n m q)]
  exact (abs_add_le _ _).trans (add_le_add le_rfl (abs_integral_le_integral_abs.trans
    ((integral_mono_ae hdiff_int.abs (integrable_const _) hae).trans_eq (by simp))))

private lemma log_thresh_pos (m q : ℕ) [NeZero m] [NeZero q] {ε : ℝ} (hε : 0 < ε) :
    0 < √(Real.log (2 * (m : ℝ) * (1 + 1 / ε)) / Real.pi) / (q : ℝ) := by
  have hm_ge : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr (NeZero.pos m)
  have hlog_gt : 1 < 2 * (m : ℝ) * (1 + 1 / ε) := by
    have : (0 : ℝ) < 1 / ε := one_div_pos.mpr hε
    nlinarith
  have hlog_pos : 0 < Real.log (2 * (m : ℝ) * (1 + 1 / ε)) := Real.log_pos hlog_gt
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  positivity

/-- Log-threshold distributional step toward `#16720` (combining
`CompositeNormalForm.smoothingParameter_gridLattice_le`, proved via [MicciancioRegev2007]
Lemma 3.3 / `λ_m(ℤ^m) ≤ 1` and matching the BLPRS13 Lemma 2.5 `gridLattice` formula, with
[BrakerskiLangloisPeikertRegevStehle2013], Lemma 4.7, pp. 15–16) without modeling PPT runtime
bounds: replaces the lattice smoothing parameter assumptions with
`√(log (2 * m * (1 + 1 / ε)) / π) / q ≤ min α s_p`, bounding `extLWEAdvantage` via the explicit
pullback distinguisher `extLWEReduceDist` for an explicit quality-`ξ` basis `U`. -/
theorem firstErrorlessToExtLWE_of_log_le {n m q : ℕ} [NeZero q] [NeZero m]
    (s_dist : PMF (Fin n → ZMod q)) {z : Fin m → ℤ} {ξ α s_p ε : ℝ} (hξ : 0 < ξ)
    (hε : 0 < ε)
    (hlog : √(Real.log (2 * (m : ℝ) * (1 + 1 / ε)) / Real.pi) / (q : ℝ) ≤ min α s_p)
    (U : Matrix (Fin m) (Fin m) ℤ) (hU : IsQualityBasis z ξ U)
    {D : (Fin m → (Fin n → ZMod q) × ZMod q) × ℤ → ℝ}
    (hD_bd : ∀ y, D y ∈ Set.Icc 0 1) :
    let t := √((ξ * α) ^ 2 + s_p ^ 2)
    have hs_p : 0 < s_p := by
      exact (log_thresh_pos m q hε).trans_le (hlog.trans (min_le_right α s_p))
    have ht : 0 < t := Real.sqrt_pos.mpr (by positivity)
    let B := extLWEReduceDist (n := n) q z ξ α U hs_p D
    extLWEAdvantage m q s_dist ht z D ≤
      |∫ x, B x ∂((fun s => firstErrorlessRealVec m q s (torusGaussian α)) ∘ₘ s_dist.toMeasure) -
        ∫ x, B x ∂firstErrorlessUnifVec n m q| + 4 * ε := by
  have hα : 0 < α := (log_thresh_pos m q hε).trans_le (hlog.trans (min_le_left α s_p))
  have hη_s : ZLattice.smoothingParameter (gridLattice m q) ε ≤ s_p :=
    (CompositeNormalForm.smoothingParameter_gridLattice_le m q hε).trans
      (hlog.trans (min_le_right α s_p))
  have hη_α : ZLattice.smoothingParameter (gridLattice (m - 1) q) ε ≤ α := by
    by_cases hm_gt : 1 < m
    · refine (CompositeNormalForm.smoothingParameter_gridLattice_le (m - 1) q hε).trans
        (le_trans ?_ (hlog.trans (min_le_left α s_p)))
      have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hlog_le : Real.log (2 * ((m - 1 : ℕ) : ℝ) * (1 + 1 / ε)) ≤
          Real.log (2 * (m : ℝ) * (1 + 1 / ε)) := Real.log_le_log (by positivity)
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.sub_le m 1)) (by norm_num))
          (by positivity))
      have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
      gcongr
    · have hm0 : m - 1 = 0 := by omega
      rw [hm0, ZLattice.smoothingParameter_eq_zero_of_subsingleton _ hε.le]
      exact hα.le
  exact firstErrorlessToExtLWE_avg s_dist hξ hα hε hη_s hη_α U hU hD_bd

/-- Exact binary-hint distributional step toward `#16720` (`z ∈ {0, 1}^m`, Claim 4.6 p. 15 and
Lemma 4.7 pp. 15–16 of [BrakerskiLangloisPeikertRegevStehle2013]) without modeling PPT runtime
bounds: binary `z` enjoys basis quality `ξ = 2` via `hasBasisQuality_binary`, bounding
`extLWEAdvantage` via the explicit pullback distinguisher `extLWEReduceDist` for the chosen
`z`-dependent quality-`2` basis (independent of `D`). -/
theorem firstErrorlessToExtLWE_binary {n m q : ℕ} [NeZero q] [NeZero m]
    (s_dist : PMF (Fin n → ZMod q)) {z : Fin m → ℤ} (hz : ∀ i : Fin m, z i ∈ ({0, 1} : Set ℤ))
    {α s_p ε : ℝ} (hε : 0 < ε)
    (hlog : √(Real.log (2 * (m : ℝ) * (1 + 1 / ε)) / Real.pi) / (q : ℝ) ≤ min α s_p)
    {D : (Fin m → (Fin n → ZMod q) × ZMod q) × ℤ → ℝ}
    (hD_bd : ∀ y, D y ∈ Set.Icc 0 1) :
    let t := √((2 * α) ^ 2 + s_p ^ 2)
    have hs_p : 0 < s_p := by
      exact (log_thresh_pos m q hε).trans_le (hlog.trans (min_le_right α s_p))
    have ht : 0 < t := Real.sqrt_pos.mpr (by positivity)
    let U := Classical.choose (hasBasisQuality_binary z hz)
    let B := extLWEReduceDist (n := n) q z 2 α U hs_p D
    extLWEAdvantage m q s_dist ht z D ≤
      |∫ x, B x ∂((fun s => firstErrorlessRealVec m q s (torusGaussian α)) ∘ₘ s_dist.toMeasure) -
        ∫ x, B x ∂firstErrorlessUnifVec n m q| + 4 * ε :=
  firstErrorlessToExtLWE_of_log_le s_dist (by norm_num) hε hlog
    (Classical.choose (hasBasisQuality_binary z hz))
    (Classical.choose_spec (hasBasisQuality_binary z hz)) hD_bd

/-! ## Lemma 4.8: Multi-Secret Hybrid Reduction -/

/-- Single-column real `extLWE` distribution conditioned on shared matrix `A`. -/
@[expose] noncomputable def extColReal {n m q : ℕ} (s_dist : PMF (Fin n → ZMod q))
    {r : ℝ} (hr : 0 < r) (z : Fin m → ℤ) (A : Fin m → Fin n → ZMod q) :
    Measure ((Fin m → ZMod q) × ℤ) :=
  (s_dist.toMeasure.prod (ZLattice.discreteGaussian (gridLattice m q) r hr 0).toMeasure).map
    fun p => (fun i => A i ⬝ᵥ p.fst + gridMod q p.snd.val i, extHint q z p.snd.val)

/-- Single-column uniform `extLWE` distribution (independent of shared matrix `A`, with error
distribution `χ` specialized to `D_{gridLattice m q, r, 0}`). -/
@[expose] noncomputable def extColUnif (m q : ℕ) [NeZero q] {r : ℝ} (hr : 0 < r)
    (z : Fin m → ℤ) : Measure ((Fin m → ZMod q) × ℤ) :=
  ((Cslib.Probability.PMF.uniformOfFintype (Fin m → ZMod q)).toMeasure.prod
    (ZLattice.discreteGaussian (gridLattice m q) r hr 0).toMeasure).map
    fun p => (p.fst, extHint q z p.snd.val)

instance instIsProbabilityMeasure_extColReal {n m q : ℕ}
    (s_dist : PMF (Fin n → ZMod q)) {r : ℝ} (hr : 0 < r) (z : Fin m → ℤ)
    (A : Fin m → Fin n → ZMod q) :
    IsProbabilityMeasure (extColReal s_dist hr z A) := by
  have : Countable (ZMod q) := (Nat.eq_zero_or_pos q).elim
    (fun h => h ▸ inferInstanceAs (Countable ℤ))
    (fun h => letI : NeZero q := ⟨h.ne'⟩; inferInstance)
  unfold extColReal
  exact (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).mpr
    inferInstance

instance instIsProbabilityMeasure_extColUnif (m q : ℕ) [NeZero q] {r : ℝ} (hr : 0 < r)
    (z : Fin m → ℤ) :
    IsProbabilityMeasure (extColUnif m q hr z) := by
  unfold extColUnif
  exact (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).mpr
    inferInstance

/-- Hybrid distribution `H_k` (`0 ≤ k ≤ t`) for Lemma 4.8: columns `l < k` are uniform
(`extColUnif`), while columns `l ≥ k` follow real `extLWE` (`extColReal A`) sharing `A`. -/
private noncomputable def multiExtLWEHybrid (k t n m q : ℕ) [NeZero q]
    (s_dist : PMF (Fin n → ZMod q)) {r : ℝ} (hr : 0 < r) (z : Fin m → ℤ) :
    Measure ((Fin m → Fin n → ZMod q) × (Fin t → (Fin m → ZMod q) × ℤ)) :=
  ((Cslib.Probability.PMF.uniformOfFintype (Fin m → Fin n → ZMod q)).toMeasure).bind fun A =>
    (Measure.pi fun l : Fin t =>
      if l.val < k then extColUnif m q hr z else extColReal s_dist hr z A).map
      fun cols => (A, cols)

private instance instIsProbabilityMeasure_multiExtLWEHybrid (k t n m q : ℕ) [NeZero q]
    (s_dist : PMF (Fin n → ZMod q)) {r : ℝ} (hr : 0 < r) (z : Fin m → ℤ) :
    IsProbabilityMeasure (multiExtLWEHybrid k t n m q s_dist hr z) :=
  isProbabilityMeasure_bind (measurable_of_countable _).aemeasurable
    (.of_forall fun _ => inferInstance)

private lemma multiExtLWEHybrid_zero_eq_real (t n m q : ℕ) [NeZero q]
    (s_dist : PMF (Fin n → ZMod q)) {r : ℝ} (hr : 0 < r) (z : Fin m → ℤ) :
    multiExtLWEHybrid 0 t n m q s_dist hr z = multiExtLWERealSample t n m q s_dist hr z := by
  rw [multiExtLWEHybrid, multiExtLWERealSample,
    Measure.map_prod_eq_bind _ _ (measurable_of_countable _)]
  refine Measure.bind_congr_right (.of_forall fun A => ?_)
  simp only [Nat.not_lt_zero, ↓reduceIte, extColReal,
    ← Measure.pi_map_pi fun _ => (measurable_of_countable _).aemeasurable,
    Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
  rfl

private lemma multiExtLWEHybrid_self_eq_unif (t n m q : ℕ) [NeZero q]
    (s_dist : PMF (Fin n → ZMod q)) {r : ℝ} (hr : 0 < r) (z : Fin m → ℤ) :
    multiExtLWEHybrid t t n m q s_dist hr z = multiExtLWEUnifSample t n m q hr z := by
  rw [multiExtLWEHybrid, multiExtLWEUnifSample,
    Measure.map_prod_eq_bind _ _ (measurable_of_countable _)]
  refine Measure.bind_congr_right (.of_forall fun A => ?_)
  simp only [Fin.isLt, ↓reduceIte, extColUnif,
    ← Measure.pi_map_pi fun _ => (measurable_of_countable _).aemeasurable,
    Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
  rfl

/-- Single-secret reduction distinguisher for hybrid step `j : Fin t` in Lemma 4.8: places the
single-secret challenge `(A, col_j)` at coordinate `j`, fills `l < j` with `extColUnif` and
`l > j` with `extColReal s_dist hr z A`, and evaluates `D`. -/
@[expose] noncomputable def multiExtLWEHybDist (t n m q : ℕ) [NeZero q]
    (s_dist : PMF (Fin n → ZMod q)) {r : ℝ} (hr : 0 < r) (z : Fin m → ℤ)
    (D : (Fin m → Fin n → ZMod q) × (Fin t → (Fin m → ZMod q) × ℤ) → ℝ)
    (j : Fin t) :
    (Fin m → (Fin n → ZMod q) × ZMod q) × ℤ → ℝ :=
  fun y =>
    let A : Fin m → Fin n → ZMod q := fun i => (y.fst i).fst
    let col_j : (Fin m → ZMod q) × ℤ := (fun i => (y.fst i).snd, y.snd)
    match t, j with
    | 0, j0 => Fin.elim0 j0
    | t' + 1, j0 =>
        ∫ rest, D (A, (Fin.insertNthEquiv (fun _ => (Fin m → ZMod q) × ℤ) j0) (col_j, rest))
          ∂(Measure.pi fun l' : Fin t' =>
            if (j0.succAbove l').val < j0.val then extColUnif m q hr z
            else extColReal s_dist hr z A)

lemma multiExtLWEHybDist_mem_Icc (t n m q : ℕ) [NeZero q]
    (s_dist : PMF (Fin n → ZMod q)) {r : ℝ} (hr : 0 < r) (z : Fin m → ℤ)
    {D : (Fin m → Fin n → ZMod q) × (Fin t → (Fin m → ZMod q) × ℤ) → ℝ}
    (hD_bd : ∀ y, D y ∈ Set.Icc 0 1) (j : Fin t)
    (y : (Fin m → (Fin n → ZMod q) × ZMod q) × ℤ) :
    multiExtLWEHybDist t n m q s_dist hr z D j y ∈ Set.Icc 0 1 :=
  match t, j with
  | 0, j0 => Fin.elim0 j0
  | _ + 1, _ => Cslib.ForMathlib.MeasureTheory.integral_mem_Icc _ fun _ => hD_bd _

private lemma singleExt_eq_bind_col (isUnif : Bool) {n m q : ℕ} [NeZero q]
    (s_dist : PMF (Fin n → ZMod q)) {r : ℝ} (hr : 0 < r) (z : Fin m → ℤ) :
    (if isUnif then extLWEUnifSample n m q hr z else extLWERealAvg m q s_dist hr z).map
        (fun y => (fun i => (y.fst i).fst, (fun i => (y.fst i).snd, y.snd))) =
      ((Cslib.Probability.PMF.uniformOfFintype (Fin m → Fin n → ZMod q)).toMeasure).bind
        fun A => (if isUnif then extColUnif m q hr z else extColReal s_dist hr z A).map
          fun col => (A, col) := by
  refine Measure.ext_of_singleton fun ⟨A0, (b0, h0)⟩ => ?_
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _),
    Measure.bind_apply (measurableSet_singleton _) (measurable_of_countable _).aemeasurable,
    lintegral_fintype, Finset.sum_eq_single A0]
  · rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _),
      show (fun col : (Fin m → ZMod q) × ℤ => (A0, col)) ⁻¹' {(A0, (b0, h0))} = {(b0, h0)} from
        Set.ext fun col => by simp]
    cases isUnif
    · simp only [Bool.false_eq_true, ↓reduceIte, extLWERealAvg, extLWERealSample, extColReal]
      rw [Measure.bind_apply ((measurable_of_countable _) (measurableSet_singleton _))
          (measurable_of_countable _).aemeasurable, lintegral_fintype,
        Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _),
        Measure.prod_apply ((measurable_of_countable _) (measurableSet_singleton _)),
        lintegral_fintype, Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ => ?_
      let S : Set ↥(gridLattice m q) :=
        {g | (fun i => A0 i ⬝ᵥ s + gridMod q g.val i) = b0 ∧ extHint q z g.val = h0}
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
        Measure.map_apply (measurable_of_countable _)
          ((measurableSet_singleton _).preimage (measurable_of_countable _)),
        Measure.prod_apply (((measurableSet_singleton _).preimage
          (measurable_of_countable _)).preimage (measurable_of_countable _)),
        lintegral_fintype, Finset.sum_eq_single A0]
      · rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
          show Prod.mk A0 ⁻¹' _ = S from Set.ext fun g => by simp [S, funext_iff, Prod.ext_iff],
          show Prod.mk s ⁻¹' _ = S from Set.ext fun g => by simp [S, funext_iff, Prod.ext_iff]]
        ring
      · intro A _ hA
        have hpre : Prod.mk A ⁻¹' ((fun y : (Fin m → (Fin n → ZMod q) × ZMod q) × ℤ =>
              (fun i => (y.fst i).fst, (fun i => (y.fst i).snd, y.snd))) ⁻¹' {(A0, (b0, h0))} |>
            fun T => (fun p : (Fin m → Fin n → ZMod q) × ↥(gridLattice m q) =>
              (fun i => (p.fst i, p.fst i ⬝ᵥ s + gridMod q p.snd.val i),
                extHint q z p.snd.val)) ⁻¹' T) = ∅ := by
          ext g; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false,
            iff_false, Prod.ext_iff, funext_iff]
          exact fun h => hA (funext fun i => funext (h.1 i))
        rw [hpre, measure_empty, zero_mul]
      · exact fun h => absurd (Finset.mem_univ _) h
    · simp only [↓reduceIte, extLWEUnifSample, extColUnif]
      let S : Set ↥(gridLattice m q) := {g | extHint q z g.val = h0}
      have hpreL : (fun p : (Fin m → (Fin n → ZMod q) × ZMod q) × ↥(gridLattice m q) =>
            ((fun i => (p.1 i).1, (fun i => (p.1 i).2, extHint q z p.2.val)))) ⁻¹'
            {(A0, (b0, h0))} = {(fun i => (A0 i, b0 i))} ×ˢ S := by
        ext ⟨au, g⟩; simp [S, Prod.ext_iff, funext_iff, forall_and, and_assoc]
      have hpreR : (fun p : (Fin m → ZMod q) × ↥(gridLattice m q) => (p.1, extHint q z p.2.val)) ⁻¹'
            {(b0, h0)} = {b0} ×ˢ S := by
        ext ⟨b, g⟩; simp [S, Prod.ext_iff]
      rw [Measure.map_apply (measurable_of_countable _)
            ((measurableSet_singleton _).preimage (measurable_of_countable _)),
          Set.preimage_preimage, hpreL, Measure.prod_prod,
          Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _),
          hpreR, Measure.prod_prod,
          PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
          PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
          PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
      simp only [Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_prod, Fintype.card_pi,
        ZMod.card, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_pow,
        Nat.cast_mul, Nat.cast_pow]
      rw [ENNReal.mul_inv (by simp) (by simp)]
      ring
  · intro A _ hA
    rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _),
      show (fun col => (A, col)) ⁻¹' {(A0, (b0, h0))} = ∅ from
        Set.eq_empty_of_forall_notMem fun _ h => hA (congrArg Prod.fst h),
      measure_empty, zero_mul]
  · exact fun h => absurd (Finset.mem_univ _) h

private lemma integral_hybrid_step_eq {t' n m q : ℕ} [NeZero q] (s_dist : PMF (Fin n → ZMod q))
    {r : ℝ} (hr : 0 < r) (z : Fin m → ℤ)
    {D : (Fin m → Fin n → ZMod q) × (Fin (t' + 1) → (Fin m → ZMod q) × ℤ) → ℝ}
    (hD_bd : ∀ y, D y ∈ Set.Icc 0 1) (j : Fin (t' + 1)) (k : ℕ)
    (hk_rest : ∀ l' : Fin t', ((j.succAbove l').val < k) ↔ ((j.succAbove l').val < j.val))
    (singleM : Measure ((Fin m → (Fin n → ZMod q) × ZMod q) × ℤ))
    (hsingle : singleM.map
        (fun y => (fun i => (y.fst i).fst, (fun i => (y.fst i).snd, y.snd))) =
      ((Cslib.Probability.PMF.uniformOfFintype (Fin m → Fin n → ZMod q)).toMeasure).bind
        fun A => (if j.val < k then extColUnif m q hr z else extColReal s_dist hr z A).map
          fun col => (A, col)) :
    ∫ y, D y ∂multiExtLWEHybrid k (t' + 1) n m q s_dist hr z =
      ∫ y, multiExtLWEHybDist (t' + 1) n m q s_dist hr z D j y ∂singleM := by
  let μ_A := (Cslib.Probability.PMF.uniformOfFintype (Fin m → Fin n → ZMod q)).toMeasure
  let restM (A : Fin m → Fin n → ZMod q) : Measure (Fin t' → (Fin m → ZMod q) × ℤ) :=
    Measure.pi fun l' : Fin t' =>
      if (j.succAbove l').val < j.val then extColUnif m q hr z else extColReal s_dist hr z A
  let col_j (A : Fin m → Fin n → ZMod q) :=
    if j.val < k then extColUnif m q hr z else extColReal s_dist hr z A
  let e := (Fin.insertNthEquiv (fun _ : Fin (t' + 1) => (Fin m → ZMod q) × ℤ) j).symm
  let κ : (Fin m → Fin n → ZMod q) × ((Fin m → ZMod q) × ℤ) →
      Measure ((Fin m → Fin n → ZMod q) × (Fin (t' + 1) → (Fin m → ZMod q) × ℤ)) :=
    fun p => (restM p.fst).map fun rest => (p.fst, e.symm (p.snd, rest))
  let μ_base := μ_A.bind fun A => (col_j A).map fun c => (A, c)
  have hmulti_eq : multiExtLWEHybrid k (t' + 1) n m q s_dist hr z = μ_base.bind κ := by
    have hpi_eq (A : Fin m → Fin n → ZMod q) :
        (Measure.pi fun l : Fin (t' + 1) =>
          if l.val < k then extColUnif m q hr z else extColReal s_dist hr z A) =
        ((col_j A).prod (restM A)).map e.symm := by
      have hmp := (measurePreserving_piFinSuccAbove
        (fun l : Fin (t' + 1) =>
          if l.val < k then extColUnif m q hr z else extColReal s_dist hr z A) j).symm
      rw [show (Measure.pi fun l' : Fin t' =>
          if (j.succAbove l').val < k then extColUnif m q hr z else extColReal s_dist hr z A) =
          restM A from congrArg Measure.pi (funext fun l' => by
            by_cases hlt : (j.succAbove l').val < j.val
            · simp only [hlt, (hk_rest l').mpr hlt, ↓reduceIte]
            · simp only [hlt, show ¬ (j.succAbove l').val < k from
                fun h => hlt ((hk_rest l').mp h), ↓reduceIte])] at hmp
      exact hmp.map_eq.symm
    ext S hS
    rw [multiExtLWEHybrid, Measure.bind_apply hS (measurable_of_countable _).aemeasurable,
      Measure.bind_apply hS (measurable_of_countable _).aemeasurable,
      Measure.lintegral_bind (measurable_of_countable _).aemeasurable
        (measurable_of_countable _).aemeasurable]
    refine lintegral_congr fun A => ?_
    rw [lintegral_map (measurable_of_countable _) (measurable_of_countable _), hpi_eq A,
      Measure.map_map (measurable_of_countable _) (measurable_of_countable _),
      Measure.map_apply (measurable_of_countable _) hS,
      Measure.prod_apply ((measurable_of_countable _) hS)]
    exact lintegral_congr fun c => (Measure.map_apply (measurable_of_countable _) hS).symm
  have _ : IsProbabilityMeasure μ_base :=
    isProbabilityMeasure_bind (measurable_of_countable _).aemeasurable
      (.of_forall fun _ => (Measure.isProbabilityMeasure_map_iff
        (measurable_of_countable _).aemeasurable).mpr inferInstance)
  have _ (p) : IsProbabilityMeasure (κ p) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).mpr
      inferInstance
  rw [hmulti_eq, integral_bind_eq_of_bound μ_base κ (measurable_of_countable _)
    (measurable_of_countable D) hD_bd]
  dsimp only [μ_base, col_j, μ_A]
  rw [← hsingle, integral_map (measurable_of_countable _).aemeasurable
    (measurable_of_countable _).aestronglyMeasurable]
  exact integral_congr_ae (.of_forall fun y =>
    integral_map (measurable_of_countable _).aemeasurable
      (measurable_of_countable _).aestronglyMeasurable)

private lemma multiExtLWEHybrid_step_integrals {t' n m q : ℕ} [NeZero q]
    (s_dist : PMF (Fin n → ZMod q)) {r : ℝ} (hr : 0 < r) (z : Fin m → ℤ)
    {D : (Fin m → Fin n → ZMod q) × (Fin (t' + 1) → (Fin m → ZMod q) × ℤ) → ℝ}
    (hD_bd : ∀ y, D y ∈ Set.Icc 0 1) (j : Fin (t' + 1)) :
    ∫ y, D y ∂multiExtLWEHybrid j.val (t' + 1) n m q s_dist hr z =
      ∫ y, multiExtLWEHybDist (t' + 1) n m q s_dist hr z D j y ∂extLWERealAvg m q s_dist hr z ∧
    ∫ y, D y ∂multiExtLWEHybrid (j.val + 1) (t' + 1) n m q s_dist hr z =
      ∫ y, multiExtLWEHybDist (t' + 1) n m q s_dist hr z D j y ∂extLWEUnifSample n m q hr z :=
  ⟨integral_hybrid_step_eq s_dist hr z hD_bd j j.val (fun _ => Iff.rfl)
      (extLWERealAvg m q s_dist hr z)
      (by simpa using singleExt_eq_bind_col false s_dist hr z),
    integral_hybrid_step_eq s_dist hr z hD_bd j (j.val + 1) (fun l' => by
        have := Fin.val_ne_of_ne (Fin.succAbove_ne j l')
        omega)
      (extLWEUnifSample n m q hr z)
      (by simpa using singleExt_eq_bind_col true s_dist hr z)⟩

private lemma multiExtLWEHyb_step (t n m q : ℕ) [NeZero q]
    (s_dist : PMF (Fin n → ZMod q)) {r : ℝ} (hr : 0 < r) (z : Fin m → ℤ)
    {D : (Fin m → Fin n → ZMod q) × (Fin t → (Fin m → ZMod q) × ℤ) → ℝ}
    (hD_bd : ∀ y, D y ∈ Set.Icc 0 1) (j : Fin t) :
    |∫ y, D y ∂multiExtLWEHybrid j.val t n m q s_dist hr z -
      ∫ y, D y ∂multiExtLWEHybrid (j.val + 1) t n m q s_dist hr z| =
      extLWEAdvantage m q s_dist hr z (multiExtLWEHybDist t n m q s_dist hr z D j) := by
  cases t with
  | zero => exact Fin.elim0 j
  | succ t' =>
    obtain ⟨hL, hR⟩ := multiExtLWEHybrid_step_integrals s_dist hr z hD_bd j
    rw [hL, hR, extLWEAdvantage]

/-- Exact multi-secret hybrid step toward `#16720` (BLPRS13 Lemma 4.8,
[BrakerskiLangloisPeikertRegevStehle2013], pp. 16–17, with error distribution `χ` specialized to
`D_{gridLattice m q, r, 0}`) without modeling PPT runtime bounds: for any `t ≥ 0` and any secret
distribution `s_dist : PMF (Fin n → ZMod q)`, the multi-secret `extLWE` advantage of `D` is
bounded by the sum of `t` single-secret `extLWE` advantages of `multiExtLWEHybDist`. -/
theorem extLWEHyb (t n m q : ℕ) [NeZero q] (s_dist : PMF (Fin n → ZMod q))
    {r : ℝ} (hr : 0 < r) (z : Fin m → ℤ)
    {D : (Fin m → Fin n → ZMod q) × (Fin t → (Fin m → ZMod q) × ℤ) → ℝ}
    (hD_bd : ∀ y, D y ∈ Set.Icc 0 1) :
    multiExtLWEAdvantage t n m q s_dist hr z D ≤
      ∑ j : Fin t,
        extLWEAdvantage m q s_dist hr z (multiExtLWEHybDist t n m q s_dist hr z D j) := by
  unfold multiExtLWEAdvantage
  rw [← multiExtLWEHybrid_zero_eq_real t n m q s_dist hr z,
    ← multiExtLWEHybrid_self_eq_unif t n m q s_dist hr z,
    ← Finset.sum_range_sub' (fun k => ∫ y, D y ∂multiExtLWEHybrid k t n m q s_dist hr z) t,
    ← Fin.sum_univ_eq_sum_range (fun k =>
      (∫ y, D y ∂multiExtLWEHybrid k t n m q s_dist hr z) -
        ∫ y, D y ∂multiExtLWEHybrid (k + 1) t n m q s_dist hr z)]
  calc |∑ j : Fin t, (∫ y, D y ∂multiExtLWEHybrid j.val t n m q s_dist hr z -
        ∫ y, D y ∂multiExtLWEHybrid (j.val + 1) t n m q s_dist hr z)|
      ≤ ∑ j : Fin t, |∫ y, D y ∂multiExtLWEHybrid j.val t n m q s_dist hr z -
          ∫ y, D y ∂multiExtLWEHybrid (j.val + 1) t n m q s_dist hr z| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin t, extLWEAdvantage m q s_dist hr z
          (multiExtLWEHybDist t n m q s_dist hr z D j) :=
        Finset.sum_congr rfl fun j _ => multiExtLWEHyb_step t n m q s_dist hr z hD_bd j

/-- Multi-secret `t * δ` advantage step toward `#16720` (BLPRS13 Lemma 4.8,
[BrakerskiLangloisPeikertRegevStehle2013], pp. 16–17) without modeling PPT runtime bounds: if
every `[0, 1]`-bounded single-secret distinguisher has advantage at most `δ`, any `[0, 1]`-bounded
`t`-secret distinguisher has advantage at most `t * δ`. -/
theorem extLWEHyb_le_mul (t n m q : ℕ) [NeZero q] (s_dist : PMF (Fin n → ZMod q))
    {r : ℝ} (hr : 0 < r) (z : Fin m → ℤ) {δ : ℝ}
    (hsingle : ∀ B : (Fin m → (Fin n → ZMod q) × ZMod q) × ℤ → ℝ,
      (∀ y, B y ∈ Set.Icc 0 1) → extLWEAdvantage m q s_dist hr z B ≤ δ)
    {D : (Fin m → Fin n → ZMod q) × (Fin t → (Fin m → ZMod q) × ℤ) → ℝ}
    (hD_bd : ∀ y, D y ∈ Set.Icc 0 1) :
    multiExtLWEAdvantage t n m q s_dist hr z D ≤ (t : ℝ) * δ := by
  calc multiExtLWEAdvantage t n m q s_dist hr z D
      ≤ ∑ j : Fin t, extLWEAdvantage m q s_dist hr z
          (multiExtLWEHybDist t n m q s_dist hr z D j) := extLWEHyb t n m q s_dist hr z hD_bd
    _ ≤ ∑ _j : Fin t, δ := Finset.sum_le_sum fun j _ =>
          hsingle _ (multiExtLWEHybDist_mem_Icc t n m q s_dist hr z hD_bd j)
    _ = (t : ℝ) * δ := by simp

/-- Joint measurability of `multiExtLWEHybDist` in `((z, st), y)` for two-stage adaptive
reductions. -/
lemma multiExtLWEHybDist_stage2_meas (t n m q : ℕ) [NeZero q] {Γ : Type*}
    [MeasurableSpace Γ] (s_dist : PMF (Fin n → ZMod q)) {r : ℝ} (hr : 0 < r)
    (stage2 : Γ → (Fin m → Fin n → ZMod q) × (Fin t → (Fin m → ZMod q) × ℤ) → ℝ)
    (h2_meas : Measurable (Function.uncurry stage2)) (j : Fin t) :
    Measurable (Function.uncurry fun (p : (Fin m → ℤ) × Γ)
      (y : (Fin m → (Fin n → ZMod q) × ZMod q) × ℤ) =>
      multiExtLWEHybDist t n m q s_dist hr p.fst (stage2 p.snd) j y) := by
  cases t with
  | zero => exact Fin.elim0 j
  | succ t' =>
    let restM : ((Fin m → ℤ) × Γ) × ((Fin m → (Fin n → ZMod q) × ZMod q) × ℤ) →
        Measure (Fin t' → (Fin m → ZMod q) × ℤ) := fun q' =>
      Measure.pi fun l' : Fin t' =>
        if (j.succAbove l').val < j.val then extColUnif m q hr q'.1.1
        else extColReal s_dist hr q'.1.1 (fun i => (q'.2.1 i).1)
    have hm_rest : Measurable restM :=
      (measurable_of_countable fun p : (Fin m → ℤ) × (Fin m → Fin n → ZMod q) =>
        Measure.pi fun l' : Fin t' =>
          if (j.succAbove l').val < j.val then extColUnif m q hr p.1
          else extColReal s_dist hr p.1 p.2).comp
        ((measurable_fst.comp measurable_fst).prodMk
          (measurable_pi_iff.mpr fun i => measurable_fst.comp
            ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd))))
    let κ : ProbabilityTheory.Kernel
        (((Fin m → ℤ) × Γ) × ((Fin m → (Fin n → ZMod q) × ZMod q) × ℤ))
        (Fin t' → (Fin m → ZMod q) × ℤ) := ⟨restM, hm_rest⟩
    have _ : ProbabilityTheory.IsMarkovKernel κ := ⟨fun _ => Measure.pi.instIsProbabilityMeasure _⟩
    have hf : StronglyMeasurable (Function.uncurry fun
        (q' : ((Fin m → ℤ) × Γ) × ((Fin m → (Fin n → ZMod q) × ZMod q) × ℤ))
        (rest : Fin t' → (Fin m → ZMod q) × ℤ) =>
        stage2 q'.1.2 ((fun i => (q'.2.1 i).1),
          (Fin.insertNthEquiv (fun _ => (Fin m → ZMod q) × ℤ) j)
            ((fun i => (q'.2.1 i).2, q'.2.2), rest))) :=
      (h2_meas.comp ((measurable_snd.comp (measurable_fst.comp measurable_fst)).prodMk
        ((measurable_of_countable fun p :
            ((Fin m → (Fin n → ZMod q) × ZMod q) × ℤ) × (Fin t' → (Fin m → ZMod q) × ℤ) =>
            ((fun i => (p.1.1 i).1),
              (Fin.insertNthEquiv (fun _ => (Fin m → ZMod q) × ℤ) j)
                ((fun i => (p.1.1 i).2, p.1.2), p.2))).comp
          ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))).stronglyMeasurable
    exact (hf.integral_kernel_prod_right (κ := κ)).measurable

private lemma extLWEHyb_adaptive_step (t n m q : ℕ) [NeZero q] {Γ : Type*} [MeasurableSpace Γ]
    (s_dist : PMF (Fin n → ZMod q)) {r : ℝ} (hr : 0 < r)
    (stage1 : Measure ((Fin m → ℤ) × Γ))
    (stage2 : Γ → (Fin m → Fin n → ZMod q) × (Fin t → (Fin m → ZMod q) × ℤ) → ℝ)
    (h2_meas : Measurable (Function.uncurry stage2))
    (h2_bd : ∀ γ y, stage2 γ y ∈ Set.Icc 0 1) (j : Fin t) :
    let B : (Fin m → ℤ) × Γ → (Fin m → (Fin n → ZMod q) × ZMod q) × ℤ → ℝ :=
      fun p y => multiExtLWEHybDist t n m q s_dist hr p.fst (stage2 p.snd) j y
    |∫ p, (∫ y, stage2 p.snd y ∂multiExtLWEHybrid j.val t n m q s_dist hr p.fst) ∂stage1 -
      ∫ p, (∫ y, stage2 p.snd y ∂multiExtLWEHybrid (j.val + 1) t n m q s_dist hr p.fst) ∂stage1| =
      extLWEAdaptiveAdvantage s_dist hr (stage1.map fun p => (p.fst, p)) B := by
  intro B
  cases t with
  | zero => exact Fin.elim0 j
  | succ t' =>
    have hL (p : (Fin m → ℤ) × Γ) :=
      (multiExtLWEHybrid_step_integrals s_dist hr p.fst (h2_bd p.snd) j).1
    have hR (p : (Fin m → ℤ) × Γ) :=
      (multiExtLWEHybrid_step_integrals s_dist hr p.fst (h2_bd p.snd) j).2
    have hB_meas := multiExtLWEHybDist_stage2_meas (t' + 1) n m q s_dist hr stage2 h2_meas j
    have hB_bd (p : (Fin m → ℤ) × Γ) (y : (Fin m → (Fin n → ZMod q) × ZMod q) × ℤ) :
        B p y ∈ Set.Icc 0 1 :=
      multiExtLWEHybDist_mem_Icc (t' + 1) n m q s_dist hr p.fst (h2_bd p.snd) j y
    simp_rw [hL, hR]
    have hmap_int (ρ_of : (Fin m → ℤ) → Measure ((Fin m → (Fin n → ZMod q) × ZMod q) × ℤ))
        (hρ : ∀ z, IsProbabilityMeasure (ρ_of z)) :
        ∫ q' : (Fin m → ℤ) × ((Fin m → ℤ) × Γ), (∫ y, B q'.snd y ∂ρ_of q'.fst)
            ∂(stage1.map fun p => (p.fst, p)) =
          ∫ p, (∫ y, B p y ∂ρ_of p.fst) ∂stage1 :=
      integral_map (measurable_fst.prodMk measurable_id).aemeasurable
        (measurable_eval_countable B hB_meas ρ_of hρ).aestronglyMeasurable
    rw [extLWEAdaptiveAdvantage,
      hmap_int (fun z => extLWERealAvg m q s_dist hr z) (fun _ => inferInstance),
      hmap_int (fun z => extLWEUnifSample n m q hr z) (fun _ => inferInstance)]

/-- Two-stage adaptive multi-secret hybrid step toward `#16720` (BLPRS13 Lemma 4.8,
[BrakerskiLangloisPeikertRegevStehle2013], pp. 16–17) without modeling PPT runtime bounds: for
any measure `stage1` producing `(z, st)` (when `stage1` is non-integrable or infinite, the outer
Bochner integrals default to `0`) and `[0, 1]`-bounded stage-2 distinguisher `stage2`, the
multi-secret adaptive distinguishing advantage is at most the sum over `j : Fin t` of the
single-secret adaptive advantages of
`fun p y => multiExtLWEHybDist t n m q s_dist hr p.fst (stage2 p.snd) j y`. -/
theorem extLWEHyb_adaptive (t n m q : ℕ) [NeZero q] {Γ : Type*} [MeasurableSpace Γ]
    (s_dist : PMF (Fin n → ZMod q)) {r : ℝ} (hr : 0 < r)
    (stage1 : Measure ((Fin m → ℤ) × Γ))
    (stage2 : Γ → (Fin m → Fin n → ZMod q) × (Fin t → (Fin m → ZMod q) × ℤ) → ℝ)
    (h2_meas : Measurable (Function.uncurry stage2))
    (h2_bd : ∀ γ y, stage2 γ y ∈ Set.Icc 0 1) :
    multiExtLWEAdaptiveAdvantage t n m q s_dist hr stage1 stage2 ≤
      ∑ j : Fin t, extLWEAdaptiveAdvantage s_dist hr (stage1.map fun p => (p.fst, p))
        (fun p y => multiExtLWEHybDist t n m q s_dist hr p.fst (stage2 p.snd) j y) := by
  let H (k : ℕ) : ℝ :=
    ∫ p, (∫ y, stage2 p.snd y ∂multiExtLWEHybrid k t n m q s_dist hr p.fst) ∂stage1
  have hH0 : H 0 = ∫ p, (∫ y, stage2 p.snd y ∂multiExtLWERealSample t n m q s_dist hr p.fst)
      ∂stage1 := by simp only [H, multiExtLWEHybrid_zero_eq_real]
  have hHt : H t = ∫ p, (∫ y, stage2 p.snd y ∂multiExtLWEUnifSample t n m q hr p.fst) ∂stage1 := by
    simp only [H, multiExtLWEHybrid_self_eq_unif]
  rw [multiExtLWEAdaptiveAdvantage, ← hH0, ← hHt, ← Finset.sum_range_sub' H t,
    ← Fin.sum_univ_eq_sum_range (fun k => H k - H (k + 1))]
  calc |∑ j : Fin t, (H j.val - H (j.val + 1))|
      ≤ ∑ j : Fin t, |H j.val - H (j.val + 1)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin t, extLWEAdaptiveAdvantage s_dist hr (stage1.map fun p => (p.fst, p))
          (fun p y => multiExtLWEHybDist t n m q s_dist hr p.fst (stage2 p.snd) j y) :=
        Finset.sum_congr rfl fun j _ =>
          extLWEHyb_adaptive_step t n m q s_dist hr stage1 stage2 h2_meas h2_bd j

/-- Two-stage adaptive multi-secret `t * δ` step toward `#16720` (BLPRS13 Lemma 4.8,
[BrakerskiLangloisPeikertRegevStehle2013], pp. 16–17) without modeling PPT runtime bounds: if
every `[0, 1]`-bounded measurable single-secret stage-2 distinguisher against
`stage1.map (fun p => (p.fst, p))` has advantage at most `δ`, then
`multiExtLWEAdaptiveAdvantage ≤ t * δ`. -/
theorem extLWEHyb_adaptive_le_mul (t n m q : ℕ) [NeZero q] {Γ : Type*} [MeasurableSpace Γ]
    (s_dist : PMF (Fin n → ZMod q)) {r : ℝ} (hr : 0 < r)
    (stage1 : Measure ((Fin m → ℤ) × Γ))
    (stage2 : Γ → (Fin m → Fin n → ZMod q) × (Fin t → (Fin m → ZMod q) × ℤ) → ℝ)
    (h2_meas : Measurable (Function.uncurry stage2))
    (h2_bd : ∀ γ y, stage2 γ y ∈ Set.Icc 0 1) {δ : ℝ}
    (hsingle : ∀ B : (Fin m → ℤ) × Γ → (Fin m → (Fin n → ZMod q) × ZMod q) × ℤ → ℝ,
      (∀ p y, B p y ∈ Set.Icc 0 1) → Measurable (Function.uncurry B) →
      extLWEAdaptiveAdvantage s_dist hr (stage1.map fun p => (p.fst, p)) B ≤ δ) :
    multiExtLWEAdaptiveAdvantage t n m q s_dist hr stage1 stage2 ≤ (t : ℝ) * δ := by
  calc multiExtLWEAdaptiveAdvantage t n m q s_dist hr stage1 stage2
      ≤ ∑ j : Fin t, extLWEAdaptiveAdvantage s_dist hr (stage1.map fun p => (p.fst, p))
          (fun p y => multiExtLWEHybDist t n m q s_dist hr p.fst (stage2 p.snd) j y) :=
        extLWEHyb_adaptive t n m q s_dist hr stage1 stage2 h2_meas h2_bd
    _ ≤ ∑ _j : Fin t, δ := Finset.sum_le_sum fun j _ => hsingle _
        (fun p y => multiExtLWEHybDist_mem_Icc t n m q s_dist hr p.fst (h2_bd p.snd) j y)
        (multiExtLWEHybDist_stage2_meas t n m q s_dist hr stage2 h2_meas j)
    _ = (t : ℝ) * δ := by simp

/-! ## Concrete Inline Examples (`n = 2, m = 3, q = 15, z = ![1, 0, 1]`) -/

private example : HasBasisQuality (![1, 0, 1] : Fin 3 → ℤ) 2 := by
  refine hasBasisQuality_binary (![1, 0, 1] : Fin 3 → ℤ) fun i => ?_
  fin_cases i <;> simp

private lemma example_log_le_one :
    √(Real.log (2 * (3 : ℝ) * (1 + 1 / (1 / 16 : ℝ))) / Real.pi) / (15 : ℝ) ≤ 1 := by
  have hlog102 : Real.log (2 * (3 : ℝ) * (1 + 1 / (1 / 16 : ℝ))) ≤ 102 - 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 102)
    linarith
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hdiv : Real.log (2 * (3 : ℝ) * (1 + 1 / (1 / 16 : ℝ))) / Real.pi ≤ 225 := by
    rw [div_le_iff₀ Real.pi_pos]
    nlinarith
  rw [div_le_one (by norm_num), Real.sqrt_le_iff]
  exact ⟨by norm_num, by linarith⟩

private example (s_dist : PMF (Fin 2 → ZMod 15))
    (D : (Fin 3 → (Fin 2 → ZMod 15) × ZMod 15) × ℤ → ℝ)
    (hD_bd : ∀ y, D y ∈ Set.Icc 0 1) :
    let z : Fin 3 → ℤ := ![1, 0, 1]
    have hz : ∀ i : Fin 3, z i ∈ ({0, 1} : Set ℤ) := fun i => by fin_cases i <;> simp [z]
    let t := √((2 * (1 : ℝ)) ^ 2 + (1 : ℝ) ^ 2)
    have ht : 0 < t := Real.sqrt_pos.mpr (by positivity)
    let U := Classical.choose (hasBasisQuality_binary z hz)
    let B := extLWEReduceDist (n := 2) 15 z 2 1 (s_p := 1) U (by norm_num) D
    Measurable B ∧ (∀ x, B x ∈ Set.Icc 0 1) ∧
      extLWEAdvantage 3 15 s_dist ht z D ≤
        |∫ x, B x ∂((fun s => firstErrorlessRealVec 3 15 s (torusGaussian 1)) ∘ₘ
            s_dist.toMeasure) -
          ∫ x, B x ∂firstErrorlessUnifVec 2 3 15| + 4 * (1 / 16 : ℝ) := by
  intro z hz t ht U B
  exact ⟨measurable_extLWEReduceDist 15 z 2 1 (s_p := 1) U (by norm_num) D,
    extLWEReduceDist_mem_Icc 15 z 2 1 (s_p := 1) U (by norm_num) hD_bd,
    firstErrorlessToExtLWE_binary s_dist hz (by norm_num)
      (by simpa only [min_self, Nat.cast_ofNat] using example_log_le_one) hD_bd⟩

private example (s_dist : PMF (Fin 2 → ZMod 15))
    (stage2 : Unit → (Fin 3 → (Fin 2 → ZMod 15) × ZMod 15) × ℤ → ℝ)
    (h2_bd : ∀ γ y, stage2 γ y ∈ Set.Icc 0 1) :
    let z0 : Fin 3 → ℤ := ![1, 0, 1]
    have hz0 : ∀ i : Fin 3, z0 i ∈ ({0, 1} : Set ℤ) := fun i => by fin_cases i <;> simp [z0]
    let Ufn : (Fin 3 → ℤ) → Matrix (Fin 3) (Fin 3) ℤ :=
      fun _ => Classical.choose (hasBasisQuality_binary z0 hz0)
    let stage1 : Measure ((Fin 3 → ℤ) × Unit) := Measure.dirac (z0, ())
    let t := √((2 * (1 : ℝ)) ^ 2 + (1 : ℝ) ^ 2)
    have ht : 0 < t := Real.sqrt_pos.mpr (by positivity)
    let B := extLWEReduceDistAdaptive (n := 2) 15 2 1 (s_p := 1) Ufn (by norm_num) stage1 stage2
    Measurable B ∧ (∀ x, B x ∈ Set.Icc 0 1) ∧
      extLWEAdaptiveAdvantage s_dist ht stage1 stage2 ≤
        |∫ x, B x ∂((fun s => firstErrorlessRealVec 3 15 s (torusGaussian 1)) ∘ₘ
            s_dist.toMeasure) -
          ∫ x, B x ∂firstErrorlessUnifVec 2 3 15| + 4 * (1 / 16 : ℝ) := by
  intro z0 hz0 Ufn stage1 t ht B
  have hη_s : ZLattice.smoothingParameter (gridLattice 3 15) (1 / 16) ≤ 1 :=
    (CompositeNormalForm.smoothingParameter_gridLattice_le 3 15 (by norm_num)).trans
      example_log_le_one
  have hlog2 : √(Real.log (2 * (2 : ℝ) * (1 + 1 / (1 / 16 : ℝ))) / Real.pi) / (15 : ℝ) ≤
      √(Real.log (2 * (3 : ℝ) * (1 + 1 / (1 / 16 : ℝ))) / Real.pi) / (15 : ℝ) := by
    have hle : Real.log (2 * (2 : ℝ) * (1 + 1 / (1 / 16 : ℝ))) ≤
        Real.log (2 * (3 : ℝ) * (1 + 1 / (1 / 16 : ℝ))) :=
      Real.log_le_log (by norm_num) (by norm_num)
    gcongr
  have hη_α : ZLattice.smoothingParameter (gridLattice (3 - 1) 15) (1 / 16) ≤ 1 :=
    (CompositeNormalForm.smoothingParameter_gridLattice_le 2 15 (by norm_num)).trans
      (hlog2.trans example_log_le_one)
  have h2_meas : Measurable (Function.uncurry stage2) := measurable_of_countable _
  have hqual : ∀ᵐ p ∂stage1, IsQualityBasis p.fst 2 (Ufn p.fst) := by
    rw [ae_dirac_iff (Set.to_countable _).measurableSet]
    exact Classical.choose_spec (hasBasisQuality_binary z0 hz0)
  exact ⟨measurable_extLWEReduceDistAdaptive 15 2 1 (s_p := 1) Ufn (by norm_num) stage1 stage2
      h2_meas,
    extLWEReduceDistAdaptive_mem_Icc 15 2 1 (s_p := 1) Ufn (by norm_num) stage1 h2_bd,
    firstErrorlessToExtLWE_adaptive s_dist (by norm_num) (by norm_num) (by norm_num)
      hη_s hη_α stage1 Ufn hqual stage2 h2_meas h2_bd⟩

end

end Cslib.Crypto.LWE.ExtendedLWE
