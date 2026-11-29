/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.GameTheory.Mechanism.AllPay
import CslibFrontier.GameTheory.Mechanism.FirstPrice
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Bayes–Nash equilibrium and the first-price auction

One-dimensional incentive compatibility holds for the interim rules of the second-price auction
with two uniform bidders and fails for a decreasing allocation curve. In the first-price auction
with two uniform bidders, bidding half one's value is a Bayes–Nash equilibrium, a bid of `1/4` wins
with probability `1/2`, truthful bidding is not an equilibrium, and both the first- and the
second-price auction earn `1/3`. With three bidders each bids `2/3` of its value and both auctions
earn `1/2`. A lone bidder bids `0`.
-/

namespace CslibFrontierTests.GameTheory.BayesNash

open MeasureTheory Set Cslib.GameTheory.SingleParameter

/-- The uniform distribution on `[0, 1]`. -/
local notation "𝒰" => (volume.restrict (Icc (0 : ℝ) 1) : Measure ℝ)

/-! ### One-dimensional incentive compatibility -/

/-- The interim rules `x(v) = v`, `p(v) = v² / 2` of the second-price auction with two uniform
bidders ([Hartline2021], Example 2.7.1) are incentive compatible on `[0, 1]`. -/
example : IsTruthfulOn (fun v => v) (fun v => v ^ 2 / 2) (Icc 0 1) := by
  refine isTruthfulOn_of_payment_eq (fun _ _ _ _ h => h) fun v _ => ?_
  simp only [integral_id]
  ring

/-- A decreasing allocation curve is not incentive compatible: the type `1` prefers the outcome of
the type `0`. -/
example : ¬ IsTruthfulOn (fun v => -v) (fun _ => 0) (Icc 0 1) := by
  intro h
  have := h 1 ⟨zero_le_one, le_rfl⟩ 0 ⟨le_rfl, zero_le_one⟩
  norm_num at this

/-! ### Two uniform bidders -/

theorem uniformBid_fin_two :
    (fun _ : Fin 2 => FirstPrice.uniformBid (Fintype.card (Fin 2))) = fun _ v => v / 2 := by
  funext _ v
  rw [Fintype.card_fin, FirstPrice.uniformBid_two]

/-- Bidding half one's value is a Bayes–Nash equilibrium of the first-price auction with two
uniform bidders ([Hartline2021], §2.3). -/
example :
    FirstPrice.mechanism.IsBayesNash (fun _ : Fin 2 => 𝒰) (fun _ => 1) (fun _ v => v / 2) := by
  rw [← uniformBid_fin_two]
  exact FirstPrice.isBayesNash_uniformBid

/-- Against an opponent bidding half its value, a bid of `1/4` wins with probability `1/2` and pays
`1/4` when it wins. -/
example : FirstPrice.mechanism.interimAllocation (fun _ : Fin 2 => 𝒰) (fun _ v => v / 2) 0 (1 / 4) =
      1 / 2 ∧
    FirstPrice.mechanism.interimPayment (fun _ : Fin 2 => 𝒰) (fun _ v => v / 2) 0 (1 / 4) =
      1 / 8 := by
  have h : FirstPrice.mechanism.interimAllocation (fun _ : Fin 2 => 𝒰) (fun _ v => v / 2) 0
      (1 / 4) = 1 / 2 := by
    rw [← uniformBid_fin_two, FirstPrice.interimAllocation_uniformBid 0 (by norm_num),
      Fintype.card_fin]
    norm_num
  refine ⟨h, ?_⟩
  rw [FirstPrice.interimPayment_eq, h]
  norm_num

/-- Truthful bidding is not a Bayes–Nash equilibrium of the first-price auction with two bidders. -/
example : ¬ FirstPrice.mechanism.IsBayesNash (fun _ : Fin 2 => 𝒰) (fun _ => 1) (fun _ v => v) :=
  FirstPrice.not_isBayesNash_id (by rw [Fintype.card_fin]; norm_num)

/-- With two uniform bidders the first-price auction (bids `v / 2`) and the second-price auction
(truthful bids) both earn `1/3` ([Hartline2021], §2.7). -/
example : ∫ v, ∑ i, FirstPrice.mechanism.payment (fun j => v j / 2) i
      ∂Measure.pi (fun _ : Fin 2 => 𝒰) = 1 / 3 ∧
    ∫ v, ∑ i, Vickrey.mechanism.payment v i ∂Measure.pi (fun _ : Fin 2 => 𝒰) = 1 / 3 := by
  refine ⟨?_, ?_⟩
  · have h := FirstPrice.integral_sum_payment_uniformBid (ι := Fin 2)
    simp only [Fintype.card_fin, FirstPrice.uniformBid_two] at h
    rw [h]
    norm_num
  · rw [FirstPrice.integral_sum_payment_vickrey, Fintype.card_fin]
    norm_num

/-! ### Three uniform bidders -/

/-- With three uniform bidders each bids `2/3` of its value, and both auctions earn `1/2`. -/
example : FirstPrice.uniformBid (Fintype.card (Fin 3)) (3 / 4) = 1 / 2 ∧
    ∫ v, ∑ i, FirstPrice.mechanism.payment (fun j => FirstPrice.uniformBid 3 (v j)) i
      ∂Measure.pi (fun _ : Fin 3 => 𝒰) = 1 / 2 ∧
    ∫ v, ∑ i, Vickrey.mechanism.payment v i ∂Measure.pi (fun _ : Fin 3 => 𝒰) = 1 / 2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Fintype.card_fin, FirstPrice.uniformBid]
    norm_num
  · have h := FirstPrice.integral_sum_payment_uniformBid (ι := Fin 3)
    rw [Fintype.card_fin] at h
    rw [h]
    norm_num
  · rw [FirstPrice.integral_sum_payment_vickrey, Fintype.card_fin]
    norm_num

/-! ### One bidder -/

/-- A lone bidder bids `0`: bidding nothing is a Bayes–Nash equilibrium of the first-price auction
with one bidder, and the auction earns nothing. -/
example : FirstPrice.mechanism.IsBayesNash (fun _ : Fin 1 => 𝒰) (fun _ => 1) (fun _ _ => 0) ∧
    ∫ v, ∑ i, FirstPrice.mechanism.payment (fun j => FirstPrice.uniformBid 1 (v j)) i
      ∂Measure.pi (fun _ : Fin 1 => 𝒰) = 0 := by
  have hb : (fun _ : Fin 1 => FirstPrice.uniformBid (Fintype.card (Fin 1))) = fun _ _ => 0 := by
    funext _ v
    rw [Fintype.card_fin, FirstPrice.uniformBid, Nat.cast_one, sub_self, zero_div, zero_mul]
  refine ⟨hb ▸ FirstPrice.isBayesNash_uniformBid, ?_⟩
  have h := FirstPrice.integral_sum_payment_uniformBid (ι := Fin 1)
  rw [Fintype.card_fin] at h
  rw [h]
  norm_num

/-! ### Truthful bidding is a BNE of every DSIC mechanism -/

/-- The Vickrey auction with truthful bidding is a Bayes–Nash equilibrium for two uniform bidders
(`Mechanism.IsDSIC.isBayesNash_id`, instantiated via `FirstPrice.vickrey_isBayesNash_id`). -/
example :
    Vickrey.mechanism.IsBayesNash (fun _ : Fin 2 => 𝒰) (fun _ => 1) (fun _ v => v) :=
  have : IsProbabilityMeasure 𝒰 :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]⟩
  FirstPrice.vickrey_isBayesNash_id hasValueDensity_uniform

/-! ### General i.i.d. first-price equilibrium, conditional expectation, uniqueness, and all-pay -/

/-- Uniform recovery, conditional expectation, and uniqueness of the symmetric first-price
equilibrium for two uniform bidders (`b(v) = v / 2`). -/
example (v : ℝ) (hv : v ∈ Ioc (0 : ℝ) 1) :
    FirstPrice.equilibriumBid 𝒰 2 v = v / 2 ∧
      ∫ w, Vickrey.highestOtherBid w (0 : Fin 2)
        ∂(ProbabilityTheory.cond (Measure.pi fun _ : Fin 2 => 𝒰)
          {w | Vickrey.highestOtherBid w 0 ≤ v}) = v / 2 := by
  have : IsProbabilityMeasure 𝒰 :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]⟩
  have heq : FirstPrice.equilibriumBid 𝒰 2 v = v / 2 := by
    rw [FirstPrice.equilibriumBid_uniform 2 ⟨hv.1.le, hv.2⟩, FirstPrice.uniformBid_two]
  refine ⟨heq, ?_⟩
  have hcond := FirstPrice.equilibriumBid_eq_cond_highestOtherBid (ι := Fin 2)
    hasValueDensity_uniform 0 hv
  rw [Fintype.card_fin, heq] at hcond
  exact hcond.symm

/-- Uniqueness for two uniform bidders: any strictly increasing symmetric BNE on `[0, 1]` equals
`v / 2` everywhere on `[0, 1]`. -/
example {β : ℝ → ℝ} (hβ : StrictMonoOn β (Icc 0 1))
    (hBNE : FirstPrice.mechanism.IsBayesNash (fun _ : Fin 2 => 𝒰) (fun _ => 1) (fun _ => β))
    {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) : β v = v / 2 := by
  have : IsProbabilityMeasure 𝒰 :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]⟩
  have h := FirstPrice.eq_equilibriumBid_of_isBayesNash hasValueDensity_uniform
    (by rw [Fintype.card_fin]; norm_num) hβ hBNE hv
  rw [Fintype.card_fin, FirstPrice.equilibriumBid_uniform 2 hv, FirstPrice.uniformBid_two] at h
  exact h

/-- All-pay auction with two uniform bidders: the symmetric equilibrium bid is `v^2 / 2`, it is a
Bayes–Nash equilibrium, and its expected revenue equals both the first-price and Vickrey revenues
(`1 / 3`). -/
example :
    (∀ v ∈ Icc (0 : ℝ) 1, AllPay.equilibriumBid 𝒰 2 v = v ^ 2 / 2) ∧
      AllPay.mechanism.IsBayesNash (fun _ : Fin 2 => 𝒰) (fun _ => 1)
        (fun _ => AllPay.equilibriumBid 𝒰 2) ∧
      ∫ v, ∑ i : Fin 2, AllPay.mechanism.payment (fun j => AllPay.equilibriumBid 𝒰 2 (v j)) i
        ∂Measure.pi (fun _ : Fin 2 => 𝒰) = 1 / 3 := by
  have : IsProbabilityMeasure 𝒰 :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]⟩
  refine ⟨fun v hv => ?_, ?_, ?_⟩
  · rw [AllPay.equilibriumBid_uniform 2 hv]
    norm_num
    ring
  · simpa only [Fintype.card_fin] using
      AllPay.isBayesNash_equilibriumBid (ι := Fin 2) hasValueDensity_uniform
  · have hrev := AllPay.integral_sum_payment_equilibriumBid_eq_vickrey (ι := Fin 2)
      hasValueDensity_uniform
    rw [Fintype.card_fin] at hrev
    rw [hrev, FirstPrice.integral_sum_payment_vickrey, Fintype.card_fin]
    norm_num

/-! ### Non-uniform prior: rising density `f(v) = 2v` (`F(v) = v²`) on `[0, 1]` -/

/-- The rising density `f(v) = 2v` on `[0, 1]`, giving CDF `F(v) = v²`. -/
private noncomputable def risingDensity (v : ℝ) : NNReal := Real.toNNReal (2 * v)

private noncomputable def rising : Measure ℝ :=
  (volume.restrict (Icc 0 1)).withDensity fun v => (risingDensity v : ENNReal)

private theorem rising_Iic {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    rising.real (Iic v) = v ^ 2 := by
  have hset : Iic v ∩ Icc (0 : ℝ) 1 = Icc 0 v := Set.ext fun w => by
    simp only [mem_inter_iff, mem_Iic, mem_Icc]
    exact ⟨fun ⟨h1, h2, _⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1, h2.trans hv.2⟩⟩
  have hint : IntegrableOn (fun a : ℝ => 2 * a) (Ioc 0 v) :=
    (continuous_const.mul continuous_id : Continuous fun a : ℝ => 2 * a).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc 0 v)] fun a : ℝ => 2 * a :=
    ae_restrict_of_forall_mem measurableSet_Ioc fun a ha => by
      change (0 : ℝ) ≤ 2 * a; linarith [ha.1]
  rw [measureReal_def, rising, withDensity_apply _ measurableSet_Iic,
    Measure.restrict_restrict measurableSet_Iic, hset, setLIntegral_congr Ioc_ae_eq_Icc.symm]
  change (∫⁻ a in Ioc 0 v, ENNReal.ofReal (2 * a)).toReal = v ^ 2
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, ← intervalIntegral.integral_of_le hv.1,
    intervalIntegral.integral_const_mul, integral_id, ENNReal.toReal_ofReal (by nlinarith)]
  ring

private theorem hasValueDensity_rising : HasValueDensity rising risingDensity 1 where
  measurable := (measurable_const.mul measurable_id).real_toNNReal
  eq_withDensity := rfl
  pos := fun _ hv => Real.toNNReal_pos.2 (by linarith [hv.1])

private theorem rising_isProb : IsProbabilityMeasure rising := by
  refine ⟨?_⟩
  have h1 := rising_Iic ⟨zero_le_one, le_rfl⟩
  have htop : rising (Iic 1) ≠ ⊤ := by
    rw [rising, withDensity_apply _ measurableSet_Iic,
      Measure.restrict_restrict measurableSet_Iic,
      show Iic (1 : ℝ) ∩ Icc 0 1 = Icc 0 1 from inter_eq_right.2 fun _ hx => hx.2]
    have hle : ∀ a ∈ Icc (0 : ℝ) 1, (risingDensity a : ENNReal) ≤ 2 := fun a ha => by
      change ENNReal.ofReal (2 * a) ≤ 2
      rw [show (2 : ENNReal) = ENNReal.ofReal 2 by norm_num]
      exact ENNReal.ofReal_le_ofReal (by linarith [ha.2])
    refine ne_of_lt (lt_of_le_of_lt (setLIntegral_mono_ae' measurableSet_Icc
      (Filter.Eventually.of_forall hle)) ?_)
    rw [setLIntegral_const, Real.volume_Icc, sub_zero, ENNReal.ofReal_one, mul_one]
    exact ENNReal.ofNat_lt_top
  have hmem : rising (Iic 1) = 1 := by
    rw [measureReal_def] at h1
    have h1' : (rising (Iic 1)).toReal = 1 := by linarith
    exact (ENNReal.toReal_eq_one_iff _).1 h1'
  have huniv : rising univ = rising (Iic 1) := by
    refine le_antisymm ?_ (measure_mono (subset_univ _))
    have hsub : (univ : Set ℝ) ⊆ Iic 1 ∪ {w | w ∉ Icc 0 1} := fun w _ =>
      (le_or_gt w 1).elim Or.inl fun hgt => Or.inr fun hmem => not_le.2 hgt hmem.2
    exact (measure_mono hsub).trans ((measure_union_le _ _).trans
      (by rw [ae_iff.1 hasValueDensity_rising.ae_mem, add_zero]))
  rw [huniv, hmem]

/-- For two i.i.d. bidders with rising density `f(v) = 2v` (`F(v) = v²`), the first-price
equilibrium bid is `2 v / 3`, the all-pay equilibrium bid is `2 v³ / 3`, both form Bayes–Nash
equilibria, and all three auctions (first-price, all-pay, Vickrey) earn the same expected
revenue. -/
example (v : ℝ) (hv : v ∈ Icc (0 : ℝ) 1) :
    FirstPrice.equilibriumBid rising 2 v = 2 * v / 3 ∧
      AllPay.equilibriumBid rising 2 v = 2 * v ^ 3 / 3 ∧
      FirstPrice.mechanism.IsBayesNash (fun _ : Fin 2 => rising) (fun _ => 1)
        (fun _ => FirstPrice.equilibriumBid rising 2) ∧
      AllPay.mechanism.IsBayesNash (fun _ : Fin 2 => rising) (fun _ => 1)
        (fun _ => AllPay.equilibriumBid rising 2) ∧
      ∫ w, ∑ i : Fin 2, AllPay.mechanism.payment (fun j => AllPay.equilibriumBid rising 2 (w j)) i
          ∂Measure.pi (fun _ : Fin 2 => rising) =
        ∫ w, ∑ i : Fin 2,
            FirstPrice.mechanism.payment (fun j => FirstPrice.equilibriumBid rising 2 (w j)) i
          ∂Measure.pi (fun _ : Fin 2 => rising) := by
  have := rising_isProb
  have hFP : FirstPrice.equilibriumBid rising 2 v = 2 * v / 3 := by
    rcases hv.1.eq_or_lt with rfl | hvpos
    · simp
    have hcongr : ∫ z in (0 : ℝ)..v, rising.real (Iic z) ^ (2 - 1) = ∫ z in (0 : ℝ)..v, z ^ 2 :=
      intervalIntegral.integral_congr fun z hz => by
        rw [uIcc_of_le hv.1] at hz
        rw [pow_one, rising_Iic ⟨hz.1, hz.2.trans hv.2⟩]
    rw [FirstPrice.equilibriumBid, hcongr, integral_pow, rising_Iic hv]
    have hv2 : v ^ 2 ≠ 0 := (pow_pos hvpos 2).ne'
    norm_num
    field_simp
    ring
  refine ⟨hFP, ?_, ?_, ?_, ?_⟩
  · rw [AllPay.equilibriumBid_eq_firstPrice_mul hasValueDensity_rising 2 hv, hFP, rising_Iic hv]
    ring
  · simpa only [Fintype.card_fin] using
      FirstPrice.isBayesNash_equilibriumBid (ι := Fin 2) hasValueDensity_rising
  · simpa only [Fintype.card_fin] using
      AllPay.isBayesNash_equilibriumBid (ι := Fin 2) hasValueDensity_rising
  · simpa only [Fintype.card_fin] using
      AllPay.integral_sum_payment_equilibriumBid_eq_firstPrice (ι := Fin 2) hasValueDensity_rising

end CslibFrontierTests.GameTheory.BayesNash
