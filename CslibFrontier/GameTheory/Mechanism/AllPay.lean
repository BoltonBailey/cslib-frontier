/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Mechanism.FirstPrice
import CslibFrontier.Foundations.MeasureTheory.Integral.IntervalPrimitive
import Mathlib.Tactic.Linarith

/-!
# The all-pay auction

A single item is awarded to the highest bidder (ties going to the smallest index, as in
`SingleParameter.Vickrey.allocation`), and **every** bidder pays its own bid unconditionally,
whether it wins or loses ([Hartline2021], Chapter 2).

For `n` i.i.d. bidders drawn from a common valuation distribution `μ` with density `f` positive on
`(0, h)`, consider the symmetric bidding strategy
`b_AP(v) = v · F(v)^(n − 1) − ∫₀^v F(z)^(n − 1) dz`, where `F(z) = μ((-∞, z])`
(`AllPay.equilibriumBid`). Equivalently, each type `v` bids its expected payment in the
first-price or Vickrey auction (`AllPay.equilibriumBid_eq_firstPrice_mul`). We prove:

* `AllPay.interimOptimal_equilibriumBid` proves the interim inequalities for this strategy via
  `Mechanism.interimOptimal_iff`. Integrability for all deviations is a separate condition.
* `AllPay.eq_equilibriumBid_of_interimOptimal` proves uniqueness on `[0, h]` among strictly
  increasing symmetric strategies satisfying those inequalities when `n ≥ 2`.
* `AllPay.equilibriumBid_uniform`: for `n ≥ 1` bidders under the uniform distribution on `[0, 1]`,
  `b_AP(v) = (n − 1) / n · v^n`.
* `AllPay.integral_sum_payment_equilibriumBid_eq_vickrey` and
  `AllPay.integral_sum_payment_equilibriumBid_eq_firstPrice`: **revenue equivalence** of the
  all-pay, first-price, and Vickrey auctions for general i.i.d. priors with densities.

## Main definitions

* `SingleParameter.AllPay.mechanism`: the all-pay auction.
* `SingleParameter.AllPay.equilibriumBid μ n`: the symmetric all-pay bid function
  `v ↦ v · F(v)^(n − 1) − ∫₀^v F(z)^(n − 1) dz`.

## Main results

* `SingleParameter.AllPay.interimPayment_eq`: the interim payment at bid `z` is `z`.
* `SingleParameter.AllPay.interimOptimal_equilibriumBid`: interim optimality for general
  i.i.d. priors with densities.
* `SingleParameter.AllPay.eq_equilibriumBid_of_interimOptimal`: uniqueness among strictly increasing
  symmetric interim-optimal strategies on `[0, h]` for `n ≥ 2`.
* `SingleParameter.AllPay.equilibriumBid_uniform`: uniform specialization `(n − 1) / n · v^n` for
  `n ≥ 1`.
* `SingleParameter.AllPay.integral_sum_payment_equilibriumBid_eq_vickrey`,
  `SingleParameter.AllPay.integral_sum_payment_equilibriumBid_eq_firstPrice`: general i.i.d.
  revenue equivalence with the Vickrey and first-price auctions.

## References

* [J. D. Hartline, *Mechanism Design and Approximation*][Hartline2021]
-/

open MeasureTheory Set

public section

namespace Cslib.GameTheory.SingleParameter.AllPay

open Vickrey FirstPrice

variable {ι : Type*} [LinearOrder ι]

/-- The **all-pay auction**: the highest bidder wins (ties going to the smallest index, as in
`Vickrey.allocation`), and every bidder pays its own bid unconditionally ([Hartline2021],
Chapter 2). -/
@[expose] noncomputable def mechanism : Mechanism ι where
  allocation := Vickrey.allocation
  payment b i := b i

/-- The **symmetric Bayes–Nash equilibrium bid function** of the `n`-bidder all-pay auction for a
common valuation distribution `μ`:
`b_AP(v) = v · F(v)^(n − 1) − ∫₀^v F(z)^(n − 1) dz`, where `F(z) = μ((-∞, z])`. -/
@[expose] noncomputable def equilibriumBid (μ : Measure ℝ) (n : ℕ) (v : ℝ) : ℝ :=
  v * μ.real (Iic v) ^ (n - 1) - ∫ z in (0 : ℝ)..v, μ.real (Iic z) ^ (n - 1)

@[simp]
theorem equilibriumBid_zero (μ : Measure ℝ) (n : ℕ) : equilibriumBid μ n 0 = 0 := by
  simp [equilibriumBid]

@[simp]
theorem equilibriumBid_one (μ : Measure ℝ) (v : ℝ) : equilibriumBid μ 1 v = 0 := by
  simp [equilibriumBid]

/-- On `[0, h]`, the all-pay equilibrium bid equals the first-price equilibrium bid multiplied by
the winning probability `F(v)^(n − 1)`. -/
theorem equilibriumBid_eq_firstPrice_mul {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → NNReal} {h : ℝ} (hμ : HasValueDensity μ f h) (n : ℕ) {v : ℝ} (hv : v ∈ Icc 0 h) :
    equilibriumBid μ n v = FirstPrice.equilibriumBid μ n v * μ.real (Iic v) ^ (n - 1) := by
  rcases hv.1.eq_or_lt with rfl | hvpos
  · simp
  have hGpos : 0 < μ.real (Iic v) ^ (n - 1) :=
    pow_pos (hasValueDensity_measureReal_Iic_pos hμ hvpos) _
  unfold equilibriumBid FirstPrice.equilibriumBid
  rw [sub_mul, div_mul_cancel₀ _ hGpos.ne']

theorem measurable_equilibriumBid (μ : Measure ℝ) [IsFiniteMeasure μ] (n : ℕ) :
    Measurable (equilibriumBid μ n) := by
  have hF : Measurable fun z : ℝ => μ.real (Iic z) :=
    Monotone.measurable fun _ _ hab => measureReal_mono (Iic_subset_Iic.2 hab)
  have hG : Measurable fun z : ℝ => μ.real (Iic z) ^ (n - 1) := hF.pow_const (n - 1)
  exact (measurable_id.mul hG).sub
    (measurable_intervalIntegral (G := fun _ z => μ.real (Iic z) ^ (n - 1))
      (hG.comp measurable_snd) measurable_const measurable_id)

/-- On `[0, h]`, the all-pay equilibrium bid lies in `[0, v]`. -/
theorem equilibriumBid_bounds {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → NNReal} {h : ℝ}
    (hμ : HasValueDensity μ f h) (n : ℕ) {v : ℝ} (hv : v ∈ Icc 0 h) :
    0 ≤ equilibriumBid μ n v ∧ equilibriumBid μ n v ≤ v := by
  rw [equilibriumBid_eq_firstPrice_mul hμ n hv]
  have hb := FirstPrice.equilibriumBid_bounds hμ n hv
  have hG0 : 0 ≤ μ.real (Iic v) ^ (n - 1) := pow_nonneg measureReal_nonneg _
  have hG1 : μ.real (Iic v) ^ (n - 1) ≤ 1 :=
    pow_le_one₀ measureReal_nonneg ((measureReal_mono (subset_univ _)).trans_eq probReal_univ)
  exact ⟨mul_nonneg hb.1 hG0, (mul_le_of_le_one_right hb.1 hG1).trans hb.2⟩

/-- For `n ≥ 2` bidders, `AllPay.equilibriumBid μ n` is strictly increasing on `[0, h]`. -/
theorem strictMonoOn_equilibriumBid {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → NNReal}
    {h : ℝ} (hμ : HasValueDensity μ f h) {n : ℕ} (hn : 1 < n) :
    StrictMonoOn (equilibriumBid μ n) (Icc 0 h) := by
  intro u hu v hv huv
  rw [equilibriumBid_eq_firstPrice_mul hμ n hu, equilibriumBid_eq_firstPrice_mul hμ n hv]
  have hFP_lt : FirstPrice.equilibriumBid μ n u < FirstPrice.equilibriumBid μ n v :=
    FirstPrice.strictMonoOn_equilibriumBid hμ hn hu hv huv
  have hG_lt : μ.real (Iic u) ^ (n - 1) < μ.real (Iic v) ^ (n - 1) :=
    pow_lt_pow_left₀ (hasValueDensity_strictMonoOn_measureReal_Iic hμ hu hv huv)
      measureReal_nonneg (Nat.sub_ne_zero_of_lt hn)
  have hFP_u : 0 ≤ FirstPrice.equilibriumBid μ n u := (FirstPrice.equilibriumBid_bounds hμ n hu).1
  have hG_v : 0 < μ.real (Iic v) ^ (n - 1) :=
    pow_pos (hasValueDensity_measureReal_Iic_pos hμ (hu.1.trans_lt huv)) _
  exact lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left hG_lt.le hFP_u)
    (mul_lt_mul_of_pos_right hFP_lt hG_v)

/-- `AllPay.equilibriumBid μ n` is continuous on `[0, h]`. -/
theorem continuousOn_equilibriumBid {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → NNReal}
    {h : ℝ} (hμ : HasValueDensity μ f h) (n : ℕ) :
    ContinuousOn (equilibriumBid μ n) (Icc 0 h) :=
  ((FirstPrice.continuousOn_equilibriumBid hμ n).mul
    ((hasValueDensity_continuousOn_measureReal_Iic hμ).pow (n - 1))).congr
    fun _ hv => equilibriumBid_eq_firstPrice_mul hμ n hv

/-- **Uniform specialization**: for `n ≥ 1` bidders and the uniform distribution on `[0, 1]`, the
all-pay equilibrium bid is `(n − 1) / n · v ^ n` on `[0, 1]`. -/
theorem equilibriumBid_uniform {n : ℕ} (hn : 1 ≤ n) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    equilibriumBid (volume.restrict (Icc (0 : ℝ) 1)) n v = ((n : ℝ) - 1) / n * v ^ n := by
  have : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]⟩
  have hIic : (volume.restrict (Icc (0 : ℝ) 1)).real (Iic v) = v := by
    have hset : Iic v ∩ Icc (0 : ℝ) 1 = Icc 0 v := Set.ext fun x => by
      simp only [mem_inter_iff, mem_Iic, mem_Icc]
      exact ⟨fun ⟨h1, h2, _⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1, h2.trans hv.2⟩⟩
    rw [measureReal_def, Measure.restrict_apply measurableSet_Iic, hset, Real.volume_Icc,
      sub_zero, ENNReal.toReal_ofReal hv.1]
  rw [equilibriumBid_eq_firstPrice_mul hasValueDensity_uniform n hv,
    FirstPrice.equilibriumBid_uniform hn hv, hIic, uniformBid, mul_assoc, ← pow_succ',
    Nat.sub_add_cancel hn]

variable [Fintype ι]

/-- In the all-pay auction, every bidder pays its own bid unconditionally, so its interim payment
at bid `z` is `z`. -/
theorem interimPayment_eq (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (β : ι → ℝ → ℝ) (i : ι) (z : ℝ) :
    mechanism.interimPayment μ β i z = z := by
  simp only [Mechanism.interimPayment, mechanism, Function.update_self, integral_const,
    probReal_univ, one_smul]

/-- **General i.i.d. all-pay interim optimality**: for `n` i.i.d. bidders drawn from a common
distribution `μ` with density `f` positive on `(0, h)`, every bidder playing `AllPay.equilibriumBid
μ n` satisfies the interim optimality inequalities of `AllPay.mechanism`. -/
theorem interimOptimal_equilibriumBid {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → NNReal}
    {h : ℝ} (hμ : HasValueDensity μ f h) :
    mechanism.InterimOptimal (fun _ : ι => μ) (fun _ => h)
      (fun _ => equilibriumBid μ (Fintype.card ι)) :=
  interimOptimal_of_vickrey_allocation rfl hμ (equilibriumBid_zero μ _)
    (fun v hv => (equilibriumBid_bounds hμ _ hv).1)
    (fun hn => strictMonoOn_equilibriumBid hμ hn) (continuousOn_equilibriumBid hμ _)
    (fun _ _ _ => by rw [interimPayment_eq, interimPayment_eq, equilibriumBid_zero, zero_add]; rfl)
    (fun _ _ _ hz => by rw [interimPayment_eq, interimPayment_eq, equilibriumBid_zero]; exact hz)
    (fun _ _ _ hz => by rw [interimPayment_eq, interimPayment_eq]; exact hz)

/-- **Uniqueness of the symmetric all-pay equilibrium**: with `n ≥ 2` i.i.d. bidders drawn from
`μ` (with a density positive on `(0, h)`), any symmetric Bayes–Nash equilibrium `β` of the all-pay
auction that is strictly increasing on `[0, h]` agrees with `AllPay.equilibriumBid μ n` on all of
`[0, h]`. -/
theorem eq_equilibriumBid_of_interimOptimal {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → NNReal} {h : ℝ} (hμ : HasValueDensity μ f h) (hn : 1 < Fintype.card ι)
    {β : ℝ → ℝ} (hβ : StrictMonoOn β (Icc 0 h))
    (hBNE : mechanism.InterimOptimal (fun _ : ι => μ) (fun _ => h) (fun _ => β))
    {v : ℝ} (hv : v ∈ Icc 0 h) :
    β v = equilibriumBid μ (Fintype.card ι) v := by
  have hh := hμ.h_pos
  obtain ⟨i⟩ : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have hβ0 : β 0 = 0 := by
    have h0nonneg : 0 ≤ β 0 := hBNE.nonneg (i := i) ⟨le_rfl, hh.le⟩
    have hdev := (hBNE i 0 ⟨le_rfl, hh.le⟩).2 0 le_rfl
    rw [interimPayment_eq, interimPayment_eq] at hdev
    linarith
  have hP := interimPayment_eq_of_interimOptimal_strictMonoOn rfl hμ hβ hBNE i hv
  rw [interimPayment_eq, interimPayment_eq, hβ0, zero_add] at hP
  exact hP

/-- The all-pay payment under `equilibriumBid` is integrable for any i.i.d. prior with a density
on `[0, h]`. -/
theorem integrable_payment_equilibriumBid {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → NNReal} {h : ℝ} (hμ : HasValueDensity μ f h) (i : ι) :
    Integrable (fun v : ι → ℝ =>
        mechanism.payment (fun j => equilibriumBid μ (Fintype.card ι) (v j)) i)
      (Measure.pi fun _ : ι => μ) := by
  refine Integrable.of_bound
    ((measurable_equilibriumBid μ _).comp (measurable_pi_apply i)).aestronglyMeasurable h ?_
  filter_upwards [ae_mem_box fun _ : ι => hμ] with v hv
  have hb := equilibriumBid_bounds hμ (Fintype.card ι) (hv i)
  dsimp only [mechanism]
  rw [Real.norm_eq_abs, abs_of_nonneg hb.1]
  exact hb.2.trans (hv i).2

/-- **Revenue equivalence of the all-pay and Vickrey auctions** for general i.i.d. priors with
densities: the all-pay auction in its symmetric equilibrium `AllPay.equilibriumBid μ n` earns the
same expected revenue as the truthful Vickrey auction. -/
theorem integral_sum_payment_equilibriumBid_eq_vickrey {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → NNReal} {h : ℝ} (hμ : HasValueDensity μ f h) :
    ∫ v, ∑ i, mechanism.payment (fun j => equilibriumBid μ (Fintype.card ι) (v j)) i
        ∂Measure.pi (fun _ : ι => μ) =
      ∫ v, ∑ i, Vickrey.mechanism.payment v i ∂Measure.pi (fun _ : ι => μ) :=
  integral_sum_payment_eq_vickrey_of_interimOptimal rfl hμ
    (interimOptimal_equilibriumBid hμ) (fun hn => strictMonoOn_equilibriumBid hμ hn)
    (integrable_payment_equilibriumBid hμ) fun i => by
      rw [interimPayment_eq, equilibriumBid_zero]

/-- **Revenue equivalence of the all-pay and first-price auctions** for general i.i.d. priors with
densities. -/
theorem integral_sum_payment_equilibriumBid_eq_firstPrice {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → NNReal} {h : ℝ} (hμ : HasValueDensity μ f h) :
    ∫ v, ∑ i, mechanism.payment (fun j => equilibriumBid μ (Fintype.card ι) (v j)) i
        ∂Measure.pi (fun _ : ι => μ) =
      ∫ v, ∑ i, FirstPrice.mechanism.payment
          (fun j => FirstPrice.equilibriumBid μ (Fintype.card ι) (v j)) i
        ∂Measure.pi (fun _ : ι => μ) := by
  rw [integral_sum_payment_equilibriumBid_eq_vickrey hμ,
    ← FirstPrice.integral_sum_payment_equilibriumBid_eq_vickrey hμ]

end Cslib.GameTheory.SingleParameter.AllPay
