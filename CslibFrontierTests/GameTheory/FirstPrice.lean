/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.GameTheory.Mechanism.AllPay
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.Tactic.NormNum

/-!
# Boundary checks for auctions with uniform values

The examples check the first-price and all-pay formulas at small bidder counts and the
Bayes–Nash integrability requirement for a bid outside the support of truthful play.

* `n = 1` and `n = 2` witnesses for `FirstPrice.uniformBid_nonneg`,
  `FirstPrice.equilibriumBid_uniform`, and `AllPay.equilibriumBid_uniform`.
* `Fintype.card ι = 2` witness for `FirstPrice.interimAllocation_uniformBid`.
* `Fintype.card ι = 1` single-bidder checks for `FirstPrice.interimAllocation_uniformBid_uniformBid`
  and `FirstPrice.interimAllocation_uniformBid_of_le` without dividing by `0`.
* An off-path subsidy whose infinite expected utility separates `Mechanism.InterimOptimal`
  from `Mechanism.IsBayesNash` even when truthful payments are integrable.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.GameTheory.FirstPrice

open MeasureTheory Set Cslib.GameTheory.SingleParameter

/-- Boundary checks at `n = 1` and `n = 2` for `FirstPrice.uniformBid_nonneg`,
`FirstPrice.equilibriumBid_uniform`, and `AllPay.equilibriumBid_uniform`. -/
example :
    0 ≤ FirstPrice.uniformBid 1 (1 / 2) ∧
      0 ≤ FirstPrice.uniformBid 2 (1 / 2) ∧
      FirstPrice.equilibriumBid (volume.restrict (Icc (0 : ℝ) 1)) 1 (1 / 2) = 0 ∧
      FirstPrice.equilibriumBid (volume.restrict (Icc (0 : ℝ) 1)) 2 (1 / 2) = 1 / 4 ∧
      AllPay.equilibriumBid (volume.restrict (Icc (0 : ℝ) 1)) 1 (1 / 2) = 0 ∧
      AllPay.equilibriumBid (volume.restrict (Icc (0 : ℝ) 1)) 2 (1 / 2) = 1 / 8 := by
  have hv : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine ⟨FirstPrice.uniformBid_nonneg le_rfl hv.1,
    FirstPrice.uniformBid_nonneg (by decide) hv.1, ?_, ?_, ?_, ?_⟩
  · rw [FirstPrice.equilibriumBid_uniform le_rfl hv, FirstPrice.uniformBid]
    norm_num
  · rw [FirstPrice.equilibriumBid_uniform (by decide) hv, FirstPrice.uniformBid_two]
    norm_num
  · rw [AllPay.equilibriumBid_uniform le_rfl hv]
    norm_num
  · rw [AllPay.equilibriumBid_uniform (by decide) hv]
    norm_num

/-- Two-bidder (`Fintype.card (Fin 2) = 2`) check for `FirstPrice.interimAllocation_uniformBid`:
against a single opponent bidding `v / 2`, a bid of `1 / 4` wins with probability `1 / 2`. -/
example :
    FirstPrice.mechanism.interimAllocation
        (fun _ : Fin 2 => volume.restrict (Icc (0 : ℝ) 1))
        (fun _ => FirstPrice.uniformBid 2) 0 (1 / 4) = 1 / 2 := by
  have h := FirstPrice.interimAllocation_uniformBid (ι := Fin 2) (by decide) 0
    (by norm_num : (0 : ℝ) ≤ 1 / 4)
  rw [Fintype.card_fin] at h
  rw [h]
  norm_num

/-- Single-bidder (`Fintype.card (Fin 1) = 1`) checks: the lone bidder wins with probability `1`
under both `interimAllocation_uniformBid_uniformBid` and `interimAllocation_uniformBid_of_le`. -/
example :
    FirstPrice.mechanism.interimAllocation
        (fun _ : Fin 1 => volume.restrict (Icc (0 : ℝ) 1))
        (fun _ => FirstPrice.uniformBid 1) 0 (FirstPrice.uniformBid 1 (1 / 2)) = 1 ∧
      FirstPrice.mechanism.interimAllocation
        (fun _ : Fin 1 => volume.restrict (Icc (0 : ℝ) 1))
        (fun _ => FirstPrice.uniformBid 1) 0 1 = 1 := by
  refine ⟨?_, ?_⟩
  · simpa [Fintype.card_fin] using
      FirstPrice.interimAllocation_uniformBid_uniformBid (ι := Fin 1) 0
        ⟨by norm_num, by norm_num⟩
  · simpa [Fintype.card_fin] using
      FirstPrice.interimAllocation_uniformBid_of_le (ι := Fin 1) 0 (z := 1) (by simp)

/-- Bidder zero receives the reciprocal of the opponent's bid only by bidding two.
At an opponent bid of zero the subsidy is zero by the real inverse convention. -/
private noncomputable def reciprocalSubsidy : Mechanism (Fin 2) where
  allocation _ _ := 0
  payment b i := if i = 0 ∧ b i = 2 then -(b 1)⁻¹ else 0

/-- Original regression. Truthful bidding passes every real-valued comparison and pays
zero almost surely. Bidding two gives infinite expected utility, so the payment condition
for legal deviations rules out equilibrium. -/
example :
    let μ := fun _ : Fin 2 => volume.restrict (Icc (0 : ℝ) 1)
    reciprocalSubsidy.InterimOptimal μ (fun _ => 1) (fun _ v => v) ∧
      (∀ i, Integrable (fun v => reciprocalSubsidy.payment v i) (Measure.pi μ)) ∧
      (∀ t, (∫⁻ v, ENNReal.ofReal (reciprocalSubsidy.utility 0 t (Function.update v 0 2))
        ∂Measure.pi μ) = ⊤) ∧
      ¬ reciprocalSubsidy.IsBayesNash μ (fun _ => 1) (fun _ v => v) := by
  intro μ
  have : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
    ⟨by simp [Real.volume_Icc]⟩
  have hbox : ∀ᵐ v ∂Measure.pi μ, ∀ i, v i ∈ Icc (0 : ℝ) 1 :=
    ae_mem_box (μ := μ) fun _ => hasValueDensity_uniform
  have hdiv : ¬ Integrable (fun v => (v 1 : ℝ)⁻¹) (Measure.pi μ) := by
    intro h
    have h' : IntegrableOn (fun x : ℝ => x⁻¹) (Icc 0 1) :=
      ((measurePreserving_eval μ 1).integrable_comp measurable_inv.aestronglyMeasurable).mp h
    have h'' := (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr h'
    simp [intervalIntegrable_inv_iff] at h''
  have hpay : ∀ i z, reciprocalSubsidy.interimPayment μ (fun _ v => v) i z = 0 := by
    intro i z
    by_cases h : i = 0 ∧ z = 2
    · obtain ⟨rfl, rfl⟩ := h
      simp [Mechanism.interimPayment, reciprocalSubsidy, integral_neg, integral_undef hdiv]
    · simp [Mechanism.interimPayment, reciprocalSubsidy, h]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i v hv
    refine ⟨hv.1, fun z _ => ?_⟩
    rw [hpay, hpay]
    simp [Mechanism.interimAllocation, reciprocalSubsidy]
  · intro i
    refine (integrable_const (0 : ℝ)).congr ?_
    filter_upwards [hbox] with v hv
    have hne : v i ≠ 2 := ((hv i).2.trans_lt (by norm_num : (1 : ℝ) < 2)).ne
    simp [reciprocalSubsidy, hne]
  · intro t
    simp only [Mechanism.utility, reciprocalSubsidy, Function.update_self, and_self,
      ite_true, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0), mul_zero, zero_sub, neg_neg]
    by_contra h
    exact hdiv ((lintegral_ofReal_ne_top_iff_integrable
      (measurable_pi_apply (1 : Fin 2)).inv.aestronglyMeasurable
      (hbox.mono fun _ hv => inv_nonneg.mpr (hv 1).1)).mp h)
  · intro h
    exact hdiv (by simpa [reciprocalSubsidy] using h.payment 0 2 (by norm_num))

end CslibFrontierTests.GameTheory.FirstPrice
