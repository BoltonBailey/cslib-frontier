/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Mechanism.Bayesian
public import CslibFrontier.GameTheory.Mechanism.FirstPrice
public import CslibFrontier.GameTheory.Mechanism.LinearValuation
public import CslibFrontier.GameTheory.Mechanism.SponsoredSearch.FirstPrice.Bernstein
public import CslibFrontier.GameTheory.Mechanism.VCG
import CslibFrontier.Foundations.MeasureTheory.Integral.DyadicThresholds
import CslibFrontier.Foundations.MeasureTheory.Integral.IntervalPrimitive
import CslibFrontier.Foundations.MeasureTheory.Integral.PiUpdate
import CslibFrontier.GameTheory.Mechanism.SponsoredSearch.VCG
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Ring

/-!
# Symmetric i.i.d. interim optimality and revenue equivalence for multi-slot GFP

Bayesian analysis of `gfpMechanism μ` for `n` i.i.d. bidders with density positive on `(0, h)`
([LahaiePennockSaberiVohra2007], §28.3.2, p. 705).

## Main definitions

* `Cslib.GameTheory.SponsoredSearch.gfpEquilibriumBid`: symmetric i.i.d. Bayes–Nash equilibrium
  bid function for multi-slot GFP.

## Main results

* `Cslib.GameTheory.SponsoredSearch.gfpMechanism_one_eq_firstPrice`, `measurable_gfpAllocation`,
  `gfp_interimPayment_eq`: single-slot coincidence, measurability, and interim payment identity.
* `Cslib.GameTheory.SponsoredSearch.interimAllocation_gfp_of_strictMonoOn`,
  `interimAllocation_gfp_of_strictMonoOn_ge`: exact interim CTR against strictly increasing rivals.
* `Cslib.GameTheory.SponsoredSearch.interimOptimal_gfpEquilibriumBid`,
  `eq_gfpEquilibriumBid_of_interimOptimal`, `gfpEquilibriumBid_isOptimal`,
  `not_interimOptimal_gfp_id`: interim optimality inequalities, uniqueness among strictly
  increasing symmetric strategies satisfying them, ex-post efficiency, and Bayesian
  non-truthfulness (§28.3.2, p. 705). Integrability of deviations is separate.
* `Cslib.GameTheory.SponsoredSearch.integral_sum_payment_gfpEquilibriumBid_eq_myerson`,
  `integral_sum_payment_gfpEquilibriumBid_eq_vcg`: revenue equivalence with Myerson and VCG.

## References

* [S. Lahaie, D. M. Pennock, A. Saberi, and R. V. Vohra, *Sponsored Search Auctions*, Ch. 28 in
  *Algorithmic Game Theory*][LahaiePennockSaberiVohra2007]
-/

open MeasureTheory Set
open Cslib.ForMathlib.MeasureTheory (measurable_intervalIntegral)

public section

namespace Cslib.GameTheory.SponsoredSearch

open Cslib.GameTheory.SingleParameter

variable {k : ℕ}

/-- With a single slot of CTR `1`, `gfpMechanism ![1]` coincides with the standard single-item
first-price auction `SingleParameter.FirstPrice.mechanism`. -/
theorem gfpMechanism_one_eq_firstPrice {ι : Type*} [Fintype ι] [LinearOrder ι] :
    gfpMechanism (ι := ι) (![1] : Fin 1 → ℝ) = SingleParameter.FirstPrice.mechanism := by
  have halloc : gfpAllocation (ι := ι) (![1] : Fin 1 → ℝ) = SingleParameter.Vickrey.allocation := by
    funext b i
    simp only [gfpAllocation, slotCtr, SingleParameter.Vickrey.allocation]
    split_ifs with h1 h2 h2
    · simp only [Fin.eq_zero ⟨bidRank b i, h1⟩, Matrix.cons_val_zero]
    · exact absurd ((bidRank_eq_zero_iff_wins b i).1 (by omega)) h2
    · exact absurd (Nat.lt_one_iff.2 ((bidRank_eq_zero_iff_wins b i).2 h2)) h1
    · rfl
  simp only [gfpMechanism, SingleParameter.FirstPrice.mechanism, halloc]

/-- `gfpAllocation μ · i` is measurable as a function of the bid profile. -/
theorem measurable_gfpAllocation {ι : Type*} [Fintype ι] [LinearOrder ι] (μ : Fin k → ℝ) (i : ι) :
    Measurable (fun b : ι → ℝ => gfpAllocation μ b i) := by
  refine (measurable_of_countable (slotCtr μ)).comp ?_
  rw [show (fun b : ι → ℝ => bidRank b i) = fun b =>
      ∑ j : ι, if b i < b j ∨ (b i = b j ∧ j < i) then (1 : ℕ) else 0 from funext fun b => by
    open Classical in
    simp only [bidRank, PriorityOrder.rank, PriorityOrder.rankIn, Finset.card_filter]
    exact Finset.sum_congr rfl fun _ _ => if_congr Iff.rfl rfl rfl]
  exact Finset.measurable_sum Finset.univ fun j _ => Measurable.ite
    ((measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)).union
      ((measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j)).inter
        (MeasurableSet.const (j < i)))) measurable_const measurable_const

/-- Under GFP, the interim payment at bid `z` is `z` times the interim expected CTR at `z`. -/
theorem gfp_interimPayment_eq {ι : Type*} [Fintype ι] [LinearOrder ι] (μ : Fin k → ℝ)
    (ν : ι → Measure ℝ) (β : ι → ℝ → ℝ) (i : ι) (z : ℝ) :
    (gfpMechanism μ).interimPayment ν β i z = z * (gfpMechanism μ).interimAllocation ν β i z := by
  simp only [Mechanism.interimPayment, Mechanism.interimAllocation, gfpMechanism,
    Function.update_self]
  exact integral_const_mul z _

private theorem cdf_mem_Icc (ν : Measure ℝ) [IsProbabilityMeasure ν] (x : ℝ) :
    ν.real (Iic x) ∈ Icc 0 1 :=
  ⟨measureReal_nonneg, (measureReal_mono (subset_univ _)).trans_eq probReal_univ⟩

private theorem interimCtrPoly_cdf_pos {μ : Fin k → ℝ} (hμ_nn : ∀ i, 0 ≤ μ i)
    (hμ0 : 0 < slotCtr μ 0) {ν : Measure ℝ} [IsProbabilityMeasure ν] {f : ℝ → NNReal} {h : ℝ}
    (hν : HasValueDensity ν f h) (n : ℕ) (hn : 1 ≤ n) {v : ℝ} (hv : 0 < v) :
    0 < interimCtrPoly μ n (ν.real (Iic v)) :=
  interimCtrPoly_pos hμ_nn hμ0 hn
    ⟨FirstPrice.hasValueDensity_measureReal_Iic_pos hν hv, (cdf_mem_Icc ν v).2⟩

private theorem monotoneOn_interimCtrPoly_comp {μ : Fin k → ℝ} (hμ : Antitone μ)
    (hμ_nn : ∀ i, 0 ≤ μ i) (ν : Measure ℝ) [IsProbabilityMeasure ν] (n : ℕ) :
    Monotone (fun z : ℝ => interimCtrPoly μ n (ν.real (Iic z))) := fun _ _ hab =>
  monotoneOn_interimCtrPoly hμ hμ_nn n (cdf_mem_Icc ν _) (cdf_mem_Icc ν _)
    (measureReal_mono (Iic_subset_Iic.2 hab))

private theorem ae_pi_eval_ne {ι : Type*} [Fintype ι] {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {f : ℝ → NNReal} {h : ℝ} (hν : HasValueDensity ν f h) (c : ℝ) :
    ∀ᵐ w : ι → ℝ ∂Measure.pi (fun _ : ι => ν), ∀ j : ι, w j ≠ c := by
  have := hν.nullSingletonClass
  exact ae_all_iff.2 fun j =>
    (Measure.quasiMeasurePreserving_eval (fun _ : ι => ν) j).ae
      (show ∀ᵐ x ∂ν, x ≠ c by simp [ae_iff])

private theorem exists_slotCtr_drop {μ : Fin k → ℝ} (hμ0 : 0 < slotCtr μ 0) {n : ℕ} (hn : 2 ≤ n)
    (hcase : k < n ∨ (2 ≤ k ∧ StrictAnti μ)) :
    ∃ m : ℕ, m + 1 < n ∧ slotCtr μ (m + 1) < slotCtr μ m := by
  have hk0 : 0 < k := Nat.pos_of_ne_zero fun h => by simp [slotCtr, h] at hμ0
  rcases hcase with hkn | ⟨hk2, hstrict⟩
  · by_contra hno
    push Not at hno
    have hinc : ∀ m ≤ k, slotCtr μ 0 ≤ slotCtr μ m := fun m => Nat.rec (fun _ => le_rfl)
      (fun m ih hm => (ih (by omega)).trans (hno m (by omega))) m
    linarith [hinc k le_rfl, show slotCtr μ k = 0 by simp [slotCtr]]
  · exact ⟨0, by omega, by
      simp [slotCtr, show 0 < k by omega, show 1 < k by omega,
        hstrict (Fin.mk_lt_mk.2 Nat.zero_lt_one)]⟩

/-- **Exact interim allocation under a strictly increasing symmetric strategy**: against `n - 1`
i.i.d. bidders drawn from `ν` (with density positive on `(0, h)`) playing `β` (`StrictMonoOn β
(Icc 0 h)`), bidder `i`'s interim expected CTR at bid `β v` (`v ∈ [0, h]`) is the Bernstein
polynomial `interimCtrPoly μ n (ν.real (Iic v))`. -/
theorem interimAllocation_gfp_of_strictMonoOn {ι : Type*} [Fintype ι] [LinearOrder ι]
    (μ : Fin k → ℝ) {ν : Measure ℝ} [IsProbabilityMeasure ν] {f : ℝ → NNReal} {h : ℝ}
    (hν : HasValueDensity ν f h) {β : ℝ → ℝ} (hβ : StrictMonoOn β (Icc 0 h)) (i : ι)
    {v : ℝ} (hv : v ∈ Icc 0 h) :
    (gfpMechanism μ).interimAllocation (fun _ : ι => ν) (fun _ => β) i (β v) =
      interimCtrPoly μ (Fintype.card ι) (ν.real (Iic v)) := by
  let p : ℝ := ν.real (Iic v)
  let μπ := Measure.pi fun _ : ι => ν
  let E (S : Finset ι) : Set (ι → ℝ) :=
    Set.univ.pi fun j => if j = i then Set.univ else if j ∈ S then Ioi v else Iic v
  have hE_meas (S : Finset ι) : MeasurableSet (E S) :=
    MeasurableSet.univ_pi fun j => by split_ifs <;> measurability
  have hae : (fun w => gfpAllocation μ (Function.update (fun j => β (w j)) i (β v)) i) =ᵐ[μπ]
      fun w => ∑ S ∈ (Finset.univ.erase i).powerset,
        (E S).indicator (fun _ => slotCtr μ S.card) w := by
    filter_upwards [ae_mem_box fun _ : ι => hν, ae_pi_eval_ne hν v] with w hw hne
    let S₀ : Finset ι := (Finset.univ.erase i).filter fun j => v < w j
    have hmem_E {S : Finset ι} (hS : S ⊆ Finset.univ.erase i) : w ∈ E S ↔ S = S₀ := by
      simp only [E, S₀, Finset.ext_iff, Set.mem_univ_pi, Finset.mem_filter, Finset.mem_erase,
        Finset.mem_univ, and_true]
      refine ⟨fun hwS j => ⟨fun hj => ⟨Finset.ne_of_mem_erase (hS hj), by
          simpa [Finset.ne_of_mem_erase (hS hj), hj] using hwS j⟩,
        fun ⟨hji, hgt⟩ => by_contra fun hj => hgt.not_ge (by simpa [hji, hj] using hwS j)⟩,
        fun hEq j => by split_ifs with hji hj <;> simp_all⟩
    have hrank_eq : bidRank (Function.update (fun j => β (w j)) i (β v)) i = S₀.card := by
      open Classical in
      refine congrArg Finset.card (Finset.ext fun j => ?_)
      rcases eq_or_ne j i with rfl | hji
      · simp [S₀, PriorityOrder.beats_irrefl]
      · simp [S₀, PriorityOrder.Beats, hji, hβ.lt_iff_lt hv (hw j),
          hβ.injOn.eq_iff hv (hw j), (hne j).symm]
    rw [Finset.sum_eq_single_of_mem S₀ (Finset.mem_powerset.2 (Finset.filter_subset _ _))
      (fun S hS hneS => Set.indicator_of_notMem ((hmem_E (Finset.mem_powerset.1 hS)).not.2 hneS) _),
      Set.indicator_of_mem ((hmem_E (Finset.filter_subset _ _)).2 rfl), gfpAllocation, hrank_eq]
  have hmeas_E {S : Finset ι} (hS : S ⊆ Finset.univ.erase i) :
      μπ.real (E S) = (1 - p) ^ S.card * p ^ (Fintype.card ι - 1 - S.card) := by
    rw [measureReal_def, Measure.pi_pi, ENNReal.toReal_prod,
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    simp only [↓reduceIte, measure_univ, ENNReal.toReal_one, one_mul, ← measureReal_def]
    rw [← Finset.prod_sdiff hS, mul_comm, ← Finset.card_univ,
      ← Finset.card_erase_of_mem (Finset.mem_univ i), ← Finset.card_sdiff_of_subset hS,
      ← Finset.prod_const, ← Finset.prod_const]
    congr 1 <;> refine Finset.prod_congr rfl fun j hj => ?_
    · simp [Finset.ne_of_mem_erase (hS hj), hj, ← compl_Iic,
        probReal_compl_eq_one_sub measurableSet_Iic, p]
    · simp [Finset.ne_of_mem_erase (Finset.mem_sdiff.1 hj).1, (Finset.mem_sdiff.1 hj).2, p]
  simp only [Mechanism.interimAllocation, gfpMechanism]
  let n := Fintype.card ι
  rw [integral_congr_ae hae,
    integral_finsetSum _ fun S _ => (integrable_const _).indicator (hE_meas S),
    Finset.sum_congr rfl fun S hS => by
      rw [integral_indicator_const _ (hE_meas S), smul_eq_mul,
        hmeas_E (Finset.mem_powerset.1 hS), mul_assoc],
    ← Finset.sum_fiberwise_of_maps_to (t := Finset.range n) (g := Finset.card) fun S hS =>
      Finset.mem_range.2 ((Finset.card_le_card (Finset.mem_powerset.1 hS)).trans_lt
        (Finset.card_erase_lt_of_mem (Finset.mem_univ i))),
    interimCtrPoly, Fin.sum_univ_eq_sum_range (f := fun r : ℕ =>
      slotCtr μ r * ((n - 1).choose r : ℝ) * (1 - p) ^ r * p ^ (n - 1 - r))]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← Finset.powersetCard_eq_filter,
    Finset.sum_congr rfl fun S hS => by rw [(Finset.mem_powersetCard.1 hS).2],
    Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard,
    Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]
  ring

/-- Any bid `z ≥ β h` against i.i.d. bidders playing a strictly increasing `β` on `[0, h]` wins
slot `0` almost surely, yielding interim expected CTR `slotCtr μ 0`. -/
theorem interimAllocation_gfp_of_strictMonoOn_ge {ι : Type*} [Fintype ι] [LinearOrder ι]
    (μ : Fin k → ℝ) {ν : Measure ℝ} [IsProbabilityMeasure ν] {f : ℝ → NNReal} {h : ℝ}
    (hν : HasValueDensity ν f h) {β : ℝ → ℝ} (hβ : StrictMonoOn β (Icc 0 h)) (i : ι)
    {z : ℝ} (hz : β h ≤ z) :
    (gfpMechanism μ).interimAllocation (fun _ : ι => ν) (fun _ => β) i z = slotCtr μ 0 := by
  have hae : (fun w : ι → ℝ => gfpAllocation μ (Function.update (fun j => β (w j)) i z) i) =ᵐ[
      Measure.pi fun _ : ι => ν] fun _ => slotCtr μ 0 := by
    filter_upwards [ae_mem_box fun _ : ι => hν, ae_pi_eval_ne hν h] with w hw hwh
    have hwins : SingleParameter.Vickrey.Wins (Function.update (fun j => β (w j)) i z) i := by
      intro j hj
      rw [Function.update_self, Function.update_of_ne hj]
      have hblt : β (w j) < z :=
        (hβ (hw j) ⟨(hw j).1.trans (hw j).2, le_rfl⟩ (lt_of_le_of_ne (hw j).2 (hwh j))).trans_le hz
      exact ⟨hblt.le, fun _ => hblt⟩
    simp only [gfpAllocation, (bidRank_eq_zero_iff_wins _ i).2 hwins]
  simp only [Mechanism.interimAllocation, gfpMechanism]
  rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]

/-- The **symmetric Bayes–Nash equilibrium bid function** of the `n`-bidder, `k`-slot GFP auction
with CTRs `μ` and common valuation distribution `ν` ([LahaiePennockSaberiVohra2007], §28.3.2,
p. 705): `β(v) = v - (∫₀^v X(z) dz) / X(v)` for `v > 0` (and `0` for `v ≤ 0`), where
`X(z) = interimCtrPoly μ n (ν.real (Iic z))`. -/
@[expose] noncomputable def gfpEquilibriumBid (μ : Fin k → ℝ) (ν : Measure ℝ) (n : ℕ) (v : ℝ) :
    ℝ :=
  if v ≤ 0 then 0
  else v - (∫ z in (0 : ℝ)..v, interimCtrPoly μ n (ν.real (Iic z))) /
    interimCtrPoly μ n (ν.real (Iic v))

@[simp]
theorem gfpEquilibriumBid_zero (μ : Fin k → ℝ) (ν : Measure ℝ) (n : ℕ) :
    gfpEquilibriumBid μ ν n 0 = 0 := by
  simp [gfpEquilibriumBid]

theorem measurable_gfpEquilibriumBid (μ : Fin k → ℝ) (ν : Measure ℝ) [IsFiniteMeasure ν] (n : ℕ) :
    Measurable (gfpEquilibriumBid μ ν n) := by
  have hX : Measurable fun z : ℝ => interimCtrPoly μ n (ν.real (Iic z)) :=
    (continuous_interimCtrPoly μ n).measurable.comp
      (Monotone.measurable fun _ _ hab => measureReal_mono (Iic_subset_Iic.2 hab))
  exact Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const
    (measurable_id.sub
      ((measurable_intervalIntegral (G := fun _ z => interimCtrPoly μ n (ν.real (Iic z)))
        (hX.comp measurable_snd) measurable_const measurable_id).div hX))

/-- On `[0, h]`, `gfpEquilibriumBid` is nonnegative and never exceeds the bidder's value (`bid
shading`). -/
theorem gfpEquilibriumBid_bounds {μ : Fin k → ℝ} (hμ : Antitone μ) (hμ_nn : ∀ i, 0 ≤ μ i)
    (hμ0 : 0 < slotCtr μ 0) {ν : Measure ℝ} [IsProbabilityMeasure ν] {f : ℝ → NNReal} {h : ℝ}
    (hν : HasValueDensity ν f h) {n : ℕ} (hn : 1 ≤ n) {v : ℝ} (hv : v ∈ Icc 0 h) :
    0 ≤ gfpEquilibriumBid μ ν n v ∧ gfpEquilibriumBid μ ν n v ≤ v := by
  rcases hv.1.eq_or_lt with rfl | hvpos
  · simp
  have hXpos := interimCtrPoly_cdf_pos hμ_nn hμ0 hν n hn hvpos
  have hXmono := monotoneOn_interimCtrPoly_comp hμ hμ_nn ν n
  have hnonneg : 0 ≤ ∫ z in (0 : ℝ)..v, interimCtrPoly μ n (ν.real (Iic z)) :=
    intervalIntegral.integral_nonneg hv.1 fun _ _ => interimCtrPoly_nonneg hμ_nn n (cdf_mem_Icc ν _)
  have hle : ∫ z in (0 : ℝ)..v, interimCtrPoly μ n (ν.real (Iic z)) ≤
      v * interimCtrPoly μ n (ν.real (Iic v)) := by
    simpa only [sub_zero] using ((hXmono.monotoneOn _).intervalIntegral_bounds hv.1).2
  simp only [gfpEquilibriumBid, not_le.2 hvpos, ↓reduceIte]
  exact ⟨sub_nonneg.2 ((div_le_iff₀ hXpos).2 hle), sub_le_self _ (div_nonneg hnonneg hXpos.le)⟩

/-- For `n ≥ 2` bidders and non-constant CTRs, `gfpEquilibriumBid` is strictly increasing on
`[0, h]`. -/
theorem strictMonoOn_gfpEquilibriumBid {μ : Fin k → ℝ} (hμ : Antitone μ) (hμ_nn : ∀ i, 0 ≤ μ i)
    (hμ0 : 0 < slotCtr μ 0) {ν : Measure ℝ} [IsProbabilityMeasure ν] {f : ℝ → NNReal} {h : ℝ}
    (hν : HasValueDensity ν f h) {n : ℕ} (hn : 2 ≤ n)
    (hdrop : ∃ m : ℕ, m + 1 < n ∧ slotCtr μ (m + 1) < slotCtr μ m) :
    StrictMonoOn (gfpEquilibriumBid μ ν n) (Icc 0 h) := by
  let X : ℝ → ℝ := fun z => interimCtrPoly μ n (ν.real (Iic z))
  have hXpos {z : ℝ} (hz : 0 < z) : 0 < X z := interimCtrPoly_cdf_pos hμ_nn hμ0 hν n (by omega) hz
  have hXmono : Monotone X := monotoneOn_interimCtrPoly_comp hμ hμ_nn ν n
  have hXstrict : StrictMonoOn X (Icc 0 h) := fun _ ha _ hb hab =>
    strictMonoOn_interimCtrPoly hμ hμ_nn hn hdrop (cdf_mem_Icc ν _) (cdf_mem_Icc ν _)
      (FirstPrice.hasValueDensity_strictMonoOn_measureReal_Iic hν ha hb hab)
  have hadd (a b c : ℝ) : (∫ z in a..b, X z) + ∫ z in b..c, X z = ∫ z in a..c, X z :=
    intervalIntegral.integral_add_adjacent_intervals
      (hXmono.intervalIntegrable (μ := volume)) (hXmono.intervalIntegrable (μ := volume))
  have hbd {a b : ℝ} (hab : a ≤ b) := (hXmono.monotoneOn _).intervalIntegral_bounds hab
  intro u hu v hv huv
  rcases hu.1.eq_or_lt with rfl | hupos
  · rw [gfpEquilibriumBid_zero]
    have hlt := mul_lt_mul_of_pos_left
      (hXstrict (a := v / 2) ⟨by linarith, by linarith [hv.2]⟩ hv (by linarith))
      (by linarith : (0 : ℝ) < v / 2)
    simp only [gfpEquilibriumBid, not_le.2 huv, ↓reduceIte]
    exact sub_pos.2 ((div_lt_iff₀ (hXpos huv)).2 <| by
      linarith [hadd 0 (v / 2) v, (hbd (by linarith : (0 : ℝ) ≤ v / 2)).2,
        (hbd (by linarith : v / 2 ≤ v)).2])
  · have hIu_pos : 0 < ∫ z in (0 : ℝ)..u, X z := by
      have h1 : 0 ≤ ∫ z in (0 : ℝ)..u / 2, X z := intervalIntegral.integral_nonneg (by linarith)
        fun _ _ => interimCtrPoly_nonneg hμ_nn n (cdf_mem_Icc ν _)
      linarith [hadd 0 (u / 2) u, (hbd (by linarith : u / 2 ≤ u)).1,
        mul_pos (by linarith : (0 : ℝ) < u / 2) (hXpos (by linarith : (0 : ℝ) < u / 2))]
    simp only [gfpEquilibriumBid, not_le.2 hupos, not_le.2 (hupos.trans huv), ↓reduceIte]
    change u - (∫ z in (0 : ℝ)..u, X z) / X u < v - (∫ z in (0 : ℝ)..v, X z) / X v
    rw [← hadd 0 u v, add_div]
    linarith [(div_le_iff₀ (hXpos (hupos.trans huv))).2 (hbd huv.le).2,
      div_lt_div_of_pos_left hIu_pos (hXpos hupos) (hXstrict hu hv huv)]

/-- `gfpEquilibriumBid` is continuous on `[0, h]`. -/
theorem continuousOn_gfpEquilibriumBid {μ : Fin k → ℝ} (hμ : Antitone μ) (hμ_nn : ∀ i, 0 ≤ μ i)
    (hμ0 : 0 < slotCtr μ 0) {ν : Measure ℝ} [IsProbabilityMeasure ν] {f : ℝ → NNReal} {h : ℝ}
    (hν : HasValueDensity ν f h) {n : ℕ} (hn : 1 ≤ n) :
    ContinuousOn (gfpEquilibriumBid μ ν n) (Icc 0 h) := by
  let X : ℝ → ℝ := fun z => interimCtrPoly μ n (ν.real (Iic z))
  have hh := hν.h_pos.le
  have hXcont : ContinuousOn X (Icc 0 h) := (continuous_interimCtrPoly μ n).comp_continuousOn
    (FirstPrice.hasValueDensity_continuousOn_measureReal_Iic hν)
  have hIcont : ContinuousOn (fun v : ℝ => ∫ z in (0 : ℝ)..v, X z) (Icc 0 h) :=
    uIcc_of_le hh ▸ intervalIntegral.continuousOn_primitive_interval <| uIcc_of_le hh ▸
      (intervalIntegrable_iff_integrableOn_Icc_of_le hh).1
        ((monotoneOn_interimCtrPoly_comp hμ hμ_nn ν n).intervalIntegrable (μ := volume))
  intro v hv
  rcases hv.1.eq_or_lt with rfl | hvpos
  · rw [ContinuousWithinAt, gfpEquilibriumBid_zero]
    have hbd (x : ℝ) (hx : x ∈ Icc 0 h) := gfpEquilibriumBid_bounds hμ hμ_nn hμ0 hν hn hx
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (continuousWithinAt_id (s := Icc 0 h) (x := 0))
      (Filter.eventually_of_mem self_mem_nhdsWithin fun x hx => (hbd x hx).1)
      (Filter.eventually_of_mem self_mem_nhdsWithin fun x hx => (hbd x hx).2)
  · refine (continuousWithinAt_id.sub ((hIcont v hv).div (hXcont v hv)
        (interimCtrPoly_cdf_pos hμ_nn hμ0 hν n hn hvpos).ne')).congr_of_eventuallyEq ?_
        (by simp [gfpEquilibriumBid, not_le.2 hvpos, X])
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hvpos)] with x hx
    simp [gfpEquilibriumBid, not_le.2 hx, X]

private theorem intervalIntegral_interimAllocation_gfp {ι : Type*} [Fintype ι] [LinearOrder ι]
    (μ : Fin k → ℝ) {ν : Measure ℝ} [IsProbabilityMeasure ν] {f : ℝ → NNReal} {h : ℝ}
    (hν : HasValueDensity ν f h) {β : ℝ → ℝ} (hβ : StrictMonoOn β (Icc 0 h)) (i : ι)
    {v : ℝ} (hv : v ∈ Icc 0 h) :
    ∫ z in (0 : ℝ)..v, (gfpMechanism μ).interimAllocation (fun _ : ι => ν) (fun _ => β) i (β z) =
      ∫ z in (0 : ℝ)..v, interimCtrPoly μ (Fintype.card ι) (ν.real (Iic z)) :=
  intervalIntegral.integral_congr fun _ hz => interimAllocation_gfp_of_strictMonoOn μ hν hβ i
    ⟨(uIcc_of_le hv.1 ▸ hz).1, (uIcc_of_le hv.1 ▸ hz).2.trans hv.2⟩

/-- **Symmetric i.i.d. interim optimality for multi-slot GFP**
([LahaiePennockSaberiVohra2007], §28.3.2, p. 705): for `n ≥ 2` i.i.d. bidders drawn from `ν`
(with density positive on `(0, h)`) and weakly decreasing nonnegative CTRs with `0 < slotCtr μ 0`
and either `k < n` or `(2 ≤ k ∧ StrictAnti μ)`, every bidder playing `gfpEquilibriumBid μ ν n`
satisfies the interim optimality inequalities of `gfpMechanism μ`. -/
theorem interimOptimal_gfpEquilibriumBid {ι : Type*} [Fintype ι] [LinearOrder ι]
    {μ : Fin k → ℝ} (hμ : Antitone μ) (hμ_nn : ∀ i, 0 ≤ μ i) (hμ0 : 0 < slotCtr μ 0)
    (hcase : k < Fintype.card ι ∨ (2 ≤ k ∧ StrictAnti μ))
    (hn : 2 ≤ Fintype.card ι)
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {f : ℝ → NNReal} {h : ℝ}
    (hν : HasValueDensity ν f h) :
    (gfpMechanism μ).InterimOptimal (fun _ : ι => ν) (fun _ => h)
      (fun _ => gfpEquilibriumBid μ ν (Fintype.card ι)) := by
  have hh := hν.h_pos.le
  have hstrict := strictMonoOn_gfpEquilibriumBid hμ hμ_nn hμ0 hν hn
    (exists_slotCtr_drop hμ0 hn hcase)
  have hcont := continuousOn_gfpEquilibriumBid (n := Fintype.card ι) hμ hμ_nn hμ0 hν (by omega)
  let β := gfpEquilibriumBid μ ν (Fintype.card ι)
  rw [Mechanism.interimOptimal_iff]
  intro i
  refine ⟨fun v hv => (gfpEquilibriumBid_bounds hμ hμ_nn hμ0 hν (by omega) hv).1,
    fun u hu v hv huv => by
      dsimp only
      rw [interimAllocation_gfp_of_strictMonoOn μ hν hstrict i hu,
        interimAllocation_gfp_of_strictMonoOn μ hν hstrict i hv]
      exact monotoneOn_interimCtrPoly_comp hμ hμ_nn ν (Fintype.card ι) huv,
    fun v hv => ?_, fun v _ z hz => ?_⟩
  · rw [gfp_interimPayment_eq, gfp_interimPayment_eq, gfpEquilibriumBid_zero, zero_mul, zero_add,
      interimAllocation_gfp_of_strictMonoOn μ hν hstrict i hv,
      intervalIntegral_interimAllocation_gfp μ hν hstrict i hv]
    rcases hv.1.eq_or_lt with rfl | hvpos
    · simp
    · simp only [gfpEquilibriumBid, not_le.2 hvpos, ↓reduceIte]
      rw [sub_mul, div_mul_cancel₀ _
        (interimCtrPoly_cdf_pos hμ_nn hμ0 hν (Fintype.card ι) (by omega) hvpos).ne']
  · rcases le_or_gt z (β h) with hzh | hzh
    · obtain ⟨w, hw, hwz⟩ := intermediate_value_Icc hh hcont
        ⟨(gfpEquilibriumBid_zero _ _ _).symm ▸ hz, hzh⟩
      exact ⟨w, hw, by rw [hwz]⟩
    · refine ⟨h, ⟨hh, le_rfl⟩, ?_⟩
      rw [gfp_interimPayment_eq, gfp_interimPayment_eq,
        interimAllocation_gfp_of_strictMonoOn_ge μ hν hstrict i hzh.le,
        interimAllocation_gfp_of_strictMonoOn_ge μ hν hstrict i le_rfl]
      nlinarith [hμ0]

/-- **Uniqueness of the strictly increasing symmetric GFP Bayes–Nash equilibrium**: when `k < n`
(so type `0` has interim CTR `0`, or whenever `β 0 = 0`), any strictly increasing symmetric BNE on
`[0, h]` agrees with `gfpEquilibriumBid μ ν n` on `[0, h]`. -/
theorem eq_gfpEquilibriumBid_of_interimOptimal {ι : Type*} [Fintype ι] [LinearOrder ι]
    {μ : Fin k → ℝ} (hμ : Antitone μ) (hμ_nn : ∀ i, 0 ≤ μ i) (hμ0 : 0 < slotCtr μ 0)
    (hn : 2 ≤ Fintype.card ι)
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {f : ℝ → NNReal} {h : ℝ}
    (hν : HasValueDensity ν f h) {β : ℝ → ℝ} (hβ : StrictMonoOn β (Icc 0 h))
    (hBNE : (gfpMechanism μ).InterimOptimal (fun _ : ι => ν) (fun _ => h) (fun _ => β))
    (hβ0_or : β 0 = 0 ∨ k < Fintype.card ι) {v : ℝ} (hv : v ∈ Icc 0 h) :
    β v = gfpEquilibriumBid μ ν (Fintype.card ι) v := by
  have hh := hν.h_pos
  obtain ⟨i⟩ : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have hP0 : (gfpMechanism μ).interimPayment (fun _ : ι => ν) (fun _ => β) i (β 0) = 0 := by
    rw [gfp_interimPayment_eq, interimAllocation_gfp_of_strictMonoOn μ hν hβ i ⟨le_rfl, hh.le⟩]
    rcases hβ0_or with h0 | hkn
    · rw [h0, zero_mul]
    · have := hν.nullSingletonClass
      have hnull : ν (Iic 0) = 0 := measure_mono_null
        (fun w hw => (eq_or_ne w 0).imp_right fun hne hm => hne (le_antisymm hw hm.1))
        (measure_union_null (measure_singleton 0) (ae_iff.1 hν.ae_mem))
      have hpoly0 : interimCtrPoly μ (Fintype.card ι) 0 = 0 := Finset.sum_eq_zero fun r _ => by
        by_cases hlast : r.val = Fintype.card ι - 1
        · simp [slotCtr, show ¬ r.val < k by omega]
        · simp [zero_pow (show Fintype.card ι - 1 - r.val ≠ 0 by omega)]
      rw [measureReal_def, hnull, ENNReal.toReal_zero, hpoly0, mul_zero]
  have hpos (w : ℝ) (hw : w ∈ Ioc 0 h) : β w = gfpEquilibriumBid μ ν (Fintype.card ι) w := by
    have hP := hBNE.interimPayment_eq (i := i) ⟨hw.1.le, hw.2⟩
    rw [gfp_interimPayment_eq, hP0, zero_add,
      interimAllocation_gfp_of_strictMonoOn μ hν hβ i ⟨hw.1.le, hw.2⟩,
      intervalIntegral_interimAllocation_gfp μ hν hβ i ⟨hw.1.le, hw.2⟩] at hP
    have hXpos := interimCtrPoly_cdf_pos hμ_nn hμ0 hν (Fintype.card ι) (by omega) hw.1
    simp only [gfpEquilibriumBid, not_le.2 hw.1, ↓reduceIte]
    rw [eq_sub_iff_add_eq, ← mul_right_inj' hXpos.ne', mul_add, mul_div_cancel₀ _ hXpos.ne']
    linarith
  rcases hv.1.eq_or_lt with rfl | hvpos
  · rw [gfpEquilibriumBid_zero]
    rcases hβ0_or with h0 | _
    · exact h0
    · by_contra hne
      have h0pos : 0 < β 0 := (hBNE.nonneg (i := i) ⟨le_rfl, hh.le⟩).lt_of_ne' hne
      have hw : min (β 0) h / 2 ∈ Ioc 0 h :=
        ⟨half_pos (lt_min h0pos hh), (half_le_self (lt_min h0pos hh).le).trans (min_le_right _ _)⟩
      linarith [hβ ⟨le_rfl, hh.le⟩ ⟨hw.1.le, hw.2⟩ hw.1, min_le_left (β 0) h,
        hpos _ hw ▸ (gfpEquilibriumBid_bounds hμ hμ_nn hμ0 hν (by omega) ⟨hw.1.le, hw.2⟩).2]
  · exact hpos v ⟨hvpos, hv.2⟩

/-- **Ex-post allocative efficiency of the symmetric GFP Bayes–Nash equilibrium**
([LahaiePennockSaberiVohra2007], §28.3.2, p. 705): for every valuation profile `v` in `[0, h]^n`,
the equilibrium bid profile `gfpEquilibriumBid μ ν n ∘ v` induces the exact same slot assignment as
truthful ranking and maximizes social welfare `welfare μ v`. -/
theorem gfpEquilibriumBid_isOptimal {ι : Type*} [Fintype ι] [LinearOrder ι]
    (hk : k ≤ Fintype.card ι) {μ : Fin k → ℝ} (hμ : Antitone μ) (hμ_nn : ∀ i, 0 ≤ μ i)
    (hμ0 : 0 < slotCtr μ 0) (hcase : k < Fintype.card ι ∨ (2 ≤ k ∧ StrictAnti μ))
    (hn : 2 ≤ Fintype.card ι)
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {f : ℝ → NNReal} {h : ℝ}
    (hν : HasValueDensity ν f h) {v : ι → ℝ} (hv : ∀ j, v j ∈ Icc 0 h) :
    gfpAssign hk (fun j => gfpEquilibriumBid μ ν (Fintype.card ι) (v j)) = gfpAssign hk v ∧
    IsOptimal μ v (gfpAssign hk (fun j => gfpEquilibriumBid μ ν (Fintype.card ι) (v j))) := by
  have hstrict := strictMonoOn_gfpEquilibriumBid hμ hμ_nn hμ0 hν hn
    (exists_slotCtr_drop hμ0 hn hcase)
  have heq : gfpAssign hk (fun j => gfpEquilibriumBid μ ν (Fintype.card ι) (v j)) =
      gfpAssign hk v := by
    ext i
    rw [gfpAssign_eq_iff, bidRank_comp_strictMonoOn hstrict hv, bidRank_gfpAssign]
  exact ⟨heq, heq ▸ (isAssortative_gfpAssign hk v).isOptimal hμ hμ_nn⟩

/-- **Bayesian non-truthfulness of multi-slot GFP** ([LahaiePennockSaberiVohra2007], §28.3.1,
p. 704): with `n ≥ 2` i.i.d. bidders and `0 < slotCtr μ 0`, truthful bidding is not a Bayes–Nash
equilibrium of `gfpMechanism μ` (type `h` gets interim utility `0` by bidding `h`, and strictly
positive utility by shading its bid to `h / 2`). -/
theorem not_interimOptimal_gfp_id {ι : Type*} [Fintype ι] [LinearOrder ι]
    {μ : Fin k → ℝ} (hμ_nn : ∀ i, 0 ≤ μ i) (hμ0 : 0 < slotCtr μ 0)
    (hn : 2 ≤ Fintype.card ι) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {f : ℝ → NNReal} {h : ℝ} (hν : HasValueDensity ν f h) :
    ¬ (gfpMechanism μ).InterimOptimal (fun _ : ι => ν) (fun _ => h) (fun _ v => v) := by
  intro hBNE
  have hh := hν.h_pos
  obtain ⟨i⟩ : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have hdev := (hBNE i h ⟨hh.le, le_rfl⟩).2 (h / 2) (by linarith)
  rw [gfp_interimPayment_eq, gfp_interimPayment_eq,
    interimAllocation_gfp_of_strictMonoOn μ hν (β := fun v => v) (strictMono_id.strictMonoOn _) i
      ⟨by linarith, by linarith⟩] at hdev
  nlinarith [interimCtrPoly_cdf_pos hμ_nn hμ0 hν (Fintype.card ι) (by omega)
    (by linarith : (0 : ℝ) < h / 2)]

private theorem measurable_gfpAllocation_gfpEquilibriumBid {ι : Type*} [Fintype ι] [LinearOrder ι]
    (μ : Fin k → ℝ) (ν : Measure ℝ) [IsFiniteMeasure ν] (i : ι) :
    Measurable fun v : ι → ℝ =>
      gfpAllocation μ (fun j => gfpEquilibriumBid μ ν (Fintype.card ι) (v j)) i :=
  (measurable_gfpAllocation μ i).comp
    (measurable_pi_iff.2 fun j => (measurable_gfpEquilibriumBid μ ν _).comp (measurable_pi_apply j))

/-- Integrability of GFP equilibrium payments under any i.i.d. prior with density on `[0, h]`. -/
theorem integrable_payment_gfpEquilibriumBid {ι : Type*} [Fintype ι] [LinearOrder ι]
    {μ : Fin k → ℝ} (hμ : Antitone μ) (hμ_nn : ∀ i, 0 ≤ μ i) (hμ0 : 0 < slotCtr μ 0)
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {f : ℝ → NNReal} {h : ℝ}
    (hν : HasValueDensity ν f h) (i : ι) :
    Integrable (fun v : ι → ℝ =>
        (gfpMechanism μ).payment (fun j => gfpEquilibriumBid μ ν (Fintype.card ι) (v j)) i)
      (Measure.pi fun _ : ι => ν) := by
  have hn : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.2 ⟨i⟩
  refine Integrable.of_bound
    (((measurable_gfpEquilibriumBid μ ν _).comp (measurable_pi_apply i)).mul
      (measurable_gfpAllocation_gfpEquilibriumBid μ ν i)).aestronglyMeasurable
    (h * slotCtr μ 0) ?_
  filter_upwards [ae_mem_box fun _ : ι => hν] with v hv
  have hb := gfpEquilibriumBid_bounds hμ hμ_nn hμ0 hν hn (hv i)
  have ha_nn : 0 ≤ gfpAllocation μ (fun j => gfpEquilibriumBid μ ν (Fintype.card ι) (v j)) i :=
    slotCtr_nonneg hμ_nn _
  dsimp only [gfpMechanism]
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hb.1 ha_nn)]
  exact mul_le_mul (hb.2.trans (hv i).2) (slotCtr_antitone hμ hμ_nn (Nat.zero_le _)) ha_nn
    hν.h_pos.le

/-- **Revenue equivalence of multi-slot GFP with Myerson's DSIC slot auction**
([LahaiePennockSaberiVohra2007], §28.3.2, p. 705): for `n ≥ 2` i.i.d. bidders with density on
`[0, h]`, the expected revenue of GFP in its symmetric Bayes–Nash equilibrium equals the expected
revenue of the normalized DSIC Myerson slot auction `SingleParameter.myerson (gfpAllocation μ)`. -/
theorem integral_sum_payment_gfpEquilibriumBid_eq_myerson {ι : Type*} [Fintype ι] [LinearOrder ι]
    {μ : Fin k → ℝ} (hμ : Antitone μ) (hμ_nn : ∀ i, 0 ≤ μ i) (hμ0 : 0 < slotCtr μ 0)
    (hcase : k < Fintype.card ι ∨ (2 ≤ k ∧ StrictAnti μ)) (hn : 2 ≤ Fintype.card ι)
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {f : ℝ → NNReal} {h : ℝ}
    (hν : HasValueDensity ν f h) :
    ∫ v, ∑ i, (gfpMechanism μ).payment (fun j => gfpEquilibriumBid μ ν (Fintype.card ι) (v j)) i
        ∂Measure.pi (fun _ : ι => ν) =
      ∫ v, ∑ i, (SingleParameter.myerson (gfpAllocation μ)).payment v i
        ∂Measure.pi (fun _ : ι => ν) := by
  have hBNE := interimOptimal_gfpEquilibriumBid hμ hμ_nn hμ0 hcase hn hν
  have hstrict := strictMonoOn_gfpEquilibriumBid hμ hμ_nn hμ0 hν hn
    (exists_slotCtr_drop hμ0 hn hcase)
  have hB : ∀ b : ι → ℝ, 0 ≤ b → ∀ i, |gfpAllocation μ b i| ≤ slotCtr μ 0 := fun b _ i => by
    dsimp only [gfpAllocation]
    rw [abs_of_nonneg (slotCtr_nonneg hμ_nn _)]
    exact slotCtr_antitone hμ hμ_nn (Nat.zero_le _)
  rw [hBNE.integral_sum_payment_eq (fun _ => hν)
      (integrable_payment_gfpEquilibriumBid hμ hμ_nn hμ0 hν)
      (measurable_gfpAllocation_gfpEquilibriumBid μ ν) hB,
    (SingleParameter.myerson_isDSIC (isMonotone_gfpAllocation hμ hμ_nn)).integral_sum_payment_eq
      (SingleParameter.myerson_isNormalized _) (fun _ => hν) (measurable_gfpAllocation μ) hB]
  simp only [gfp_interimPayment_eq, gfpEquilibriumBid_zero, zero_mul, Finset.sum_const_zero,
    zero_add]
  refine integral_congr_ae ((ae_mem_box fun _ : ι => hν).mono fun v hv =>
    Finset.sum_congr rfl fun i _ => congrArg (virtualValue ν f (v i) * ·) ?_)
  dsimp only [gfpMechanism, SingleParameter.myerson, gfpAllocation]
  rw [bidRank_comp_strictMonoOn hstrict hv i]

/-- Under pairwise distinct values, the assortative assignment `Fin k ↪ ι` is unique. -/
private theorem eq_gfpAssign_of_isAssortative_injective {ι : Type*} [Fintype ι] [LinearOrder ι]
    (hk : k ≤ Fintype.card ι) {v : ι → ℝ} (hinj : Function.Injective v)
    {σ : Fin k ↪ ι} (hσ : IsAssortative v σ) : σ = gfpAssign hk v := by
  ext i
  rw [eq_comm, gfpAssign_eq_iff]
  open Classical in
  have hfilt : (Finset.univ.filter fun j : ι => PriorityOrder.Beats v j (σ i)) =
      (Finset.Iio i).map σ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Finset.mem_Iio]
    refine ⟨?_, fun ⟨r, hri, hr⟩ => hr ▸ Or.inl (lt_of_le_of_ne (hσ.antitone hri.le)
      fun h => hri.ne (σ.injective (hinj h.symm)))⟩
    rintro (hlt | ⟨heq, hji⟩)
    · rcases Classical.em (j ∈ Set.range σ) with ⟨r, rfl⟩ | hjr
      · exact ⟨r, not_le.1 fun h => hlt.not_ge (hσ.antitone h), rfl⟩
      · exact absurd hlt (hσ.unassigned_le i j hjr).not_gt
    · exact absurd (hinj heq.symm) hji.ne
  simpa only [bidRank, PriorityOrder.rank, PriorityOrder.rankIn, Finset.card_map, Fin.card_Iio]
    using congrArg Finset.card hfilt

/-- For an i.i.d. prior with density, almost every valuation profile has pairwise distinct
entries. -/
private theorem ae_injective_of_hasValueDensity {ι : Type*} [Fintype ι]
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {f : ℝ → NNReal} {h : ℝ}
    (hν : HasValueDensity ν f h) :
    ∀ᵐ v : ι → ℝ ∂Measure.pi (fun _ : ι => ν), Function.Injective v := by
  classical
  have := hν.nullSingletonClass
  have hpair (a b : ι) (hab : a ≠ b) :
      ∀ᵐ v : ι → ℝ ∂Measure.pi (fun _ : ι => ν), v a ≠ v b := by
    have hmp := measurePreserving_update (fun _ : ι => ν) a
    have hD : MeasurableSet {v : ι → ℝ | v a = v b} :=
      measurableSet_eq_fun (measurable_pi_apply a) (measurable_pi_apply b)
    rw [ae_iff]
    simp only [Classical.not_not]
    rw [← hmp.measure_preimage hD.nullMeasurableSet, Measure.prod_apply (hmp.measurable hD)]
    have hslice (v : ι → ℝ) : Prod.mk v ⁻¹'
        ((fun p : (ι → ℝ) × ℝ => Function.update p.1 a p.2) ⁻¹' {w | w a = w b}) = {v b} := by
      ext z
      simp [hab.symm]
    simp_rw [hslice, measure_singleton, lintegral_zero]
  exact (ae_all_iff.2 fun a => ae_all_iff.2 fun b =>
    ae_all_iff.2 fun hab => hpair a b hab).mono fun v hv a b hab =>
    by_contra fun hne => hv a b hne hab

open Cslib.GameTheory.Mechanism in
/-- **Revenue equivalence of multi-slot GFP with the VCG mechanism**
([LahaiePennockSaberiVohra2007], §28.3.2, p. 705): for `n ≥ 2` i.i.d. bidders with density on
`[0, h]`, `k ≤ n` slots with strictly decreasing positive CTRs, and *any* welfare-maximizing
outcome rule `f` on `Fin k ↪ ι`, the expected revenue of GFP in its symmetric Bayes–Nash
equilibrium equals the expected revenue of `Cslib.GameTheory.Mechanism.vcg f` (and equals the
expected sum of minimal locally envy-free slot prices `minEnvyFreePrice`). -/
theorem integral_sum_payment_gfpEquilibriumBid_eq_vcg {ι : Type*} [Fintype ι] [LinearOrder ι]
    [Fintype (Fin k ↪ ι)] [Nonempty (Fin k ↪ ι)]
    (hk : k ≤ Fintype.card ι) {μ : Fin k → ℝ} (hμ : StrictAnti μ) (hμ_pos : ∀ i, 0 < μ i)
    (hcase : k < Fintype.card ι ∨ 2 ≤ k) (hn : 2 ≤ Fintype.card ι)
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {fd : ℝ → NNReal} {h : ℝ}
    (hν : HasValueDensity ν fd h)
    (f : (ι → (Fin k ↪ ι) → ℝ) → Fin k ↪ ι)
    (hf : ∀ (p : ι → (Fin k ↪ ι) → ℝ) (ω : Fin k ↪ ι), ∑ j, p j ω ≤ ∑ j, p j (f p)) :
    ∫ v, ∑ i, (gfpMechanism μ).payment (fun j => gfpEquilibriumBid μ ν (Fintype.card ι) (v j)) i
        ∂Measure.pi (fun _ : ι => ν) =
      ∫ v, ∑ i, (Cslib.GameTheory.Mechanism.vcg f).payment
          (Cslib.GameTheory.Mechanism.linearProfile (slotAlloc μ) v) i
        ∂Measure.pi (fun _ : ι => ν) := by
  have hμ_nn : ∀ i, 0 ≤ μ i := fun i => (hμ_pos i).le
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · rw [integral_congr_ae (Filter.Eventually.of_forall fun _ => Finset.sum_eq_zero fun _ _ => by
        simp [gfpMechanism, gfpAllocation, slotCtr]), integral_zero,
      integral_congr_ae ((ae_nonneg fun _ : ι => hν).mono fun _ hv => Finset.sum_eq_zero fun _ _ =>
        vcg_payment_unassigned_eq_zero f rfl ⟨fun a => a.elim0, fun a => a.elim0⟩
          hμ.antitone hμ_nn hv fun ⟨r, _⟩ => r.elim0), integral_zero]
  have hμ0 : 0 < slotCtr μ 0 := by simp [slotCtr, hk0, hμ_pos ⟨0, hk0⟩]
  rw [integral_sum_payment_gfpEquilibriumBid_eq_myerson hμ.antitone hμ_nn hμ0
    (hcase.imp id fun hk2 => ⟨hk2, hμ⟩) hn hν]
  let M := (vcg f).toSingleParameter (slotAlloc μ)
  have hM_opt (b : ι → ℝ) : IsOptimal μ b (f (linearProfile (slotAlloc μ) b)) := fun τ => by
    simpa only [linearProfile_apply, linearValuation_apply, mul_comm (b _), sum_slotAlloc_mul] using
      hf (linearProfile (slotAlloc μ) b) τ
  have hM_norm : M.IsNormalized := fun i b hb => by
    let b' := Function.update b i 0
    have hb' : ∀ j, 0 ≤ b' j :=
      (Function.forall_update_iff b fun _ a => 0 ≤ a).2 ⟨le_rfl, fun j _ => hb j⟩
    let σ' := f (linearProfile (slotAlloc μ) b')
    have hσ' : IsAssortative b' σ' := (hM_opt b').isAssortative hμ hμ_pos
    rcases em (i ∈ Set.range σ') with ⟨t, ht⟩ | hir
    · change (vcg f).payment (linearProfile (slotAlloc μ) b') i = 0
      rw [← ht, vcg_payment_slot_eq_minEnvyFreePrice f rfl hσ' hμ.antitone hμ_nn hb' t,
        minEnvyFreePrice_eq_sum]
      refine Finset.sum_eq_zero fun r hr => mul_eq_zero_of_right _ ?_
      have h0 : b' (σ' t) = 0 := ht ▸ Function.update_self i 0 b
      simp only [nextSlotValue]
      split_ifs with hsucc
      · exact le_antisymm
          (h0 ▸ hσ'.antitone (Nat.le_succ_of_le (Finset.mem_Ici.1 hr : t ≤ r))) (hb' _)
      · exact le_antisymm (maxUnassignedValue_le (fun _ j hj => h0 ▸ hσ'.unassigned_le t j hj)
          fun _ => le_rfl) (maxUnassignedValue_nonneg hb' σ')
    · exact vcg_payment_unassigned_eq_zero f rfl hσ' hμ.antitone hμ_nn hb' hir
  have halloc_eq {w : ι → ℝ} (hw : Function.Injective w) (i : ι) :
      M.allocation w i = gfpAllocation μ w i := by
    change slotAlloc μ (f (linearProfile (slotAlloc μ) w)) i = _
    rw [eq_gfpAssign_of_isAssortative_injective hk hw ((hM_opt w).isAssortative hμ hμ_pos),
      ← gfpAllocation_eq_slotAlloc hk]
  refine integral_congr_ae
    (((ae_nonneg fun _ : ι => hν).and (ae_injective_of_hasValueDensity hν)).mono
      fun v ⟨hv_nn, hv_inj⟩ => Finset.sum_congr rfl fun i _ => ?_)
  change myersonPayment (gfpAllocation μ) v i = M.payment v i
  rw [(show M.IsDSIC from (vcg_isDSIC hf).toSingleParameter (slotAlloc μ)).payment_eq_myersonPayment
    hM_norm i hv_nn]
  simp only [myersonPayment, halloc_eq hv_inj i]
  congr 1
  refine intervalIntegral.integral_congr_ae ?_
  have hae_z : ∀ᵐ z : ℝ ∂volume, z ∉ ((Finset.univ.erase i).image v : Set ℝ) := ae_iff.2 <| by
    simpa only [Classical.not_not, Set.ofPred_mem_eq] using
      (Finset.finite_toSet ((Finset.univ.erase i).image v)).measure_zero volume
  filter_upwards [hae_z] with z hz _
  simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true,
    not_exists, not_and] at hz
  refine (halloc_eq (fun a b hab => ?_) i).symm
  by_cases ha : a = i <;> by_cases hb : b = i
  · exact ha.trans hb.symm
  · exact (hz b hb (by simpa [ha, hb] using hab.symm)).elim
  · exact (hz a ha (by simpa [ha, hb] using hab)).elim
  · exact hv_inj (by simpa [ha, hb] using hab)

end Cslib.GameTheory.SponsoredSearch
