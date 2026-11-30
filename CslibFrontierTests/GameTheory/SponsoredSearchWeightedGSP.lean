/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.GameTheory.Mechanism.SponsoredSearch.WeightedGSP
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests and boundary witnesses for separable-CTR sponsored search and Myerson's slot auction

Concrete `module`-client checks exercising
`CslibFrontier.GameTheory.Mechanism.SponsoredSearch.WeightedGSP`:

1. Exercise 28.1 (`exists_isGSPEquilibrium_not_isLocallyEnvyFree`) instantiated on `μ = ![1, 1/2]`
   and `μ = ![3, 1]`.
2. Separable CTRs and Exercise 28.2: 3 bidders, 2 slots with `μ = ![1, 1/2]`,
   `β = ![1/2, 1, 1/4]`, `v = ![12, 10, 8]` (where bidder 0 has higher per-click value `12 > 10`
   but bidder 1 has higher quality-weighted value `10 > 6`), confirming `emb01` is suboptimal
   while `emb10` is separably optimal with exact VCG payments `![4, 1]` and `0` unassigned.
3. Weighted ranking auctions, Eq. (28.8), and Exercise 28.3: explicit step-sum DSIC payments on
   asymmetric weights `w = ![1, 2, 1]`, Google rank-by-revenue (`w = β`) matching VCG, Overture
   unit-weight (`β = 1, w = 1`) step-sum formula, and `k = 0` boundary.
4. Quality-weighted GSP (`wⱼ = βⱼ`) and Exercise 28.4(a,b,c): `weightedMinEnvyFreeBid` equilibrium
   with revenue `5` (= VCG), a strictly higher-revenue locally envy-free equilibrium with revenue
   `6 > 5`, and `isWeightedGSPEquilibrium_of_isLocallyEnvyFree` /
   `weightedGspRevenue_minEnvyFreeBid_le`.
5. §28.3.1 Myerson optimal slot auction: i.i.d. uniform `[0, 1]` 3-bidder 2-slot reserve-price
   payments (`r = 1/2`), both when 2 bidders clear the reserve and when only 1 bidder clears the
   reserve (withholding slot 1), plus revenue dominance over no-reserve DSIC slot auctions via
   `integral_sum_payment_le_myersonSlot`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.GameTheory.SponsoredSearchWeightedGSP

open Cslib.GameTheory.SponsoredSearch Cslib.GameTheory.SingleParameter MeasureTheory Set

private noncomputable def μ2 : Fin 2 → ℝ := ![1, 1 / 2]

private theorem μ2_strictAnti : StrictAnti μ2 := fun a b hab => by
  fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | norm_num [μ2]

private theorem μ2_pos : ∀ i : Fin 2, 0 < μ2 i := fun i => by
  fin_cases i <;> norm_num [μ2]

private def emb01 : Fin 2 ↪ Fin 3 where
  toFun := ![0, 1]
  inj' a b h := by fin_cases a <;> fin_cases b <;> simp_all

@[simp] private theorem emb01_zero : emb01 0 = 0 := rfl
@[simp] private theorem emb01_one : emb01 1 = 1 := rfl

private def emb10 : Fin 2 ↪ Fin 3 where
  toFun := ![1, 0]
  inj' a b h := by fin_cases a <;> fin_cases b <;> simp_all

@[simp] private theorem emb10_zero : emb10 0 = 1 := rfl
@[simp] private theorem emb10_one : emb10 1 = 0 := rfl

private theorem emb10_not_mem_two : (2 : Fin 3) ∉ Set.range emb10 := by
  rintro ⟨i, hi⟩; fin_cases i <;> exact absurd hi (by decide)

private theorem maxUnassigned_emb10 (f : Fin 3 → ℝ) :
    maxUnassignedValue f emb10 = f 2 := by
  refine le_antisymm (maxUnassignedValue_le (fun _ j hj => ?_) (fun h => ?_))
    (le_maxUnassignedValue f emb10 emb10_not_mem_two)
  · fin_cases j
    · exact absurd ⟨1, rfl⟩ hj
    · exact absurd ⟨0, rfl⟩ hj
    · exact le_rfl
  · exfalso; apply h
    exact ⟨2, Finset.mem_sdiff.mpr ⟨Finset.mem_univ 2, by simp⟩⟩

/-! ### 1. Exercise 28.1 witnesses -/

example : ∃ (v b : Fin 2 → ℝ) (σ : Fin 2 ↪ Fin 2),
    (∀ j, 0 ≤ v j) ∧ (∀ j, b j ≤ v j) ∧
    IsGSPEquilibrium μ2 v b σ ∧ ¬IsOptimal μ2 v σ ∧
    ¬∃ p : Fin 2 → ℝ, IsLocallyEnvyFree μ2 v σ p :=
  exists_isGSPEquilibrium_not_isLocallyEnvyFree μ2_strictAnti μ2_pos

example : ∃ (v b : Fin 2 → ℝ) (σ : Fin 2 ↪ Fin 2),
    (∀ j, 0 ≤ v j) ∧ (∀ j, b j ≤ v j) ∧
    IsGSPEquilibrium ![3, 1] v b σ ∧ ¬IsOptimal ![3, 1] v σ ∧
    ¬∃ p : Fin 2 → ℝ, IsLocallyEnvyFree ![3, 1] v σ p :=
  exists_isGSPEquilibrium_not_isLocallyEnvyFree
    (fun a b hab => by
      fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | norm_num)
    (fun i => by fin_cases i <;> norm_num)

/-! ### 2. Separable CTRs and Exercise 28.2 -/

private noncomputable def β3 : Fin 3 → ℝ := ![1 / 2, 1, 1 / 4]
private noncomputable def v3 : Fin 3 → ℝ := ![12, 10, 8]

private theorem β3_pos : ∀ j : Fin 3, 0 < β3 j := fun j => by fin_cases j <;> norm_num [β3]
private theorem v3_nonneg : ∀ j : Fin 3, 0 ≤ v3 j := fun j => by fin_cases j <;> norm_num [v3]

private theorem emb10_assortative_eff : IsAssortative (fun j => β3 j * v3 j) emb10 := by
  refine ⟨fun a b hab => ?_, fun i j hj => ?_⟩
  · match a, b with
    | 0, 0 => exact le_rfl
    | 0, 1 => simp only [Function.comp_apply, emb10_zero, emb10_one]; norm_num [β3, v3]
    | 1, 0 => exact absurd hab (by decide)
    | 1, 1 => exact le_rfl
  · fin_cases j
    · exact absurd ⟨1, rfl⟩ hj
    · exact absurd ⟨0, rfl⟩ hj
    · match i with
      | 0 => simp only [emb10_zero]; norm_num [β3, v3]
      | 1 => simp only [emb10_one]; norm_num [β3, v3]

/-- Ranking by per-click value `v3 = ![12, 10, 8]` alone (`emb01`) is strictly suboptimal under
separable CTRs `β3 = ![1/2, 1, 1/4]`, whereas ranking by `β3 * v3 = ![6, 10, 2]` (`emb10`) is
separably optimal (`sepWelfare = 13 > 11`). -/
example : IsSepOptimal μ2 β3 v3 emb10 ∧ ¬IsSepOptimal μ2 β3 v3 emb01 := by
  refine ⟨(isSepOptimal_iff_isAssortative μ2_strictAnti μ2_pos).mpr emb10_assortative_eff, ?_⟩
  intro hopt
  have h := hopt emb10
  have h1 : sepWelfare μ2 β3 v3 emb01 = 11 := by
    simp only [sepWelfare, Fin.sum_univ_two, emb01_zero, emb01_one]; norm_num [μ2, β3, v3]
  have h2 : sepWelfare μ2 β3 v3 emb10 = 13 := by
    simp only [sepWelfare, Fin.sum_univ_two, emb10_zero, emb10_one]; norm_num [μ2, β3, v3]
  linarith

private theorem minPrice_sep_one :
    minEnvyFreePrice μ2 (fun j => β3 j * v3 j) emb10 1 = 1 := by
  have h := minEnvyFreePrice_last μ2 (fun j => β3 j * v3 j) emb10 (by omega)
  rw [maxUnassigned_emb10] at h
  change minEnvyFreePrice μ2 (fun j => β3 j * v3 j) emb10 1 = μ2 1 * (β3 2 * v3 2) at h
  rw [h]; norm_num [μ2, β3, v3]

private theorem minPrice_sep_zero :
    minEnvyFreePrice μ2 (fun j => β3 j * v3 j) emb10 0 = 4 := by
  have h := minEnvyFreePrice_sub_succ μ2 (fun j => β3 j * v3 j) emb10 0 (by omega)
  change minEnvyFreePrice μ2 (fun j => β3 j * v3 j) emb10 0 -
      minEnvyFreePrice μ2 (fun j => β3 j * v3 j) emb10 1 =
    (μ2 0 - μ2 1) * (β3 (emb10 1) * v3 (emb10 1)) at h
  have hrhs : (μ2 0 - μ2 1) * (β3 (emb10 1) * v3 (emb10 1)) = 3 := by
    rw [emb10_one]; norm_num [μ2, β3, v3]
  rw [minPrice_sep_one, hrhs] at h
  linarith

/-- Exercise 28.2 VCG payments: under `μ2 = ![1, 1/2]`, `β3 = ![1/2, 1, 1/4]`, `v3 = ![12, 10, 8]`,
bidder 1 (slot 0) pays `4`, bidder 0 (slot 1) pays `1`, and unassigned bidder 2 pays `0`. -/
example [Fintype (Fin 2 ↪ Fin 3)] [Nonempty (Fin 2 ↪ Fin 3)]
    (f : (Fin 3 → (Fin 2 ↪ Fin 3) → ℝ) → Fin 2 ↪ Fin 3)
    (hf : f (Cslib.GameTheory.Mechanism.linearProfile (sepSlotAlloc μ2 β3) v3) = emb10) :
    (Cslib.GameTheory.Mechanism.vcg f).payment
      (Cslib.GameTheory.Mechanism.linearProfile (sepSlotAlloc μ2 β3) v3) 1 = 4 ∧
    (Cslib.GameTheory.Mechanism.vcg f).payment
      (Cslib.GameTheory.Mechanism.linearProfile (sepSlotAlloc μ2 β3) v3) 0 = 1 ∧
    (Cslib.GameTheory.Mechanism.vcg f).payment
      (Cslib.GameTheory.Mechanism.linearProfile (sepSlotAlloc μ2 β3) v3) 2 = 0 := by
  have h0 := vcg_sepSlot_payment_eq f hf emb10_assortative_eff μ2_strictAnti.antitone
    (fun i => (μ2_pos i).le) (fun j => (β3_pos j).le) v3_nonneg 0
  have h1 := vcg_sepSlot_payment_eq f hf emb10_assortative_eff μ2_strictAnti.antitone
    (fun i => (μ2_pos i).le) (fun j => (β3_pos j).le) v3_nonneg 1
  have h2 := vcg_sepSlot_payment_unassigned_eq_zero f hf emb10_assortative_eff
    μ2_strictAnti.antitone (fun i => (μ2_pos i).le) (fun j => (β3_pos j).le) v3_nonneg
    emb10_not_mem_two
  change _ = minEnvyFreePrice μ2 (fun j => β3 j * v3 j) emb10 0 at h0
  change _ = minEnvyFreePrice μ2 (fun j => β3 j * v3 j) emb10 1 at h1
  rw [minPrice_sep_zero] at h0
  rw [minPrice_sep_one] at h1
  exact ⟨h0, h1, h2⟩

/-! ### 3. Weighted ranking auctions, Eq. (28.8), and Exercise 28.3 -/

/-- Rank computation helper for strictly ordered 3-vectors. -/
private theorem rank_of_strict_fin3 {s : Fin 3 → ℝ} {a b c : Fin 3}
    (hab : s b < s a) (hbc : s c < s b) :
    MultiUnit.rank s a = 0 ∧ MultiUnit.rank s b = 1 ∧ MultiUnit.rank s c = 2 := by
  have hba : MultiUnit.Beats s a b := Or.inl hab
  have hcb : MultiUnit.Beats s b c := Or.inl hbc
  have hca : MultiUnit.Beats s a c := Or.inl (hbc.trans hab)
  have h1 : MultiUnit.rank s a < MultiUnit.rank s b := MultiUnit.rank_lt_of_beats hba
  have h2 : MultiUnit.rank s b < MultiUnit.rank s c := MultiUnit.rank_lt_of_beats hcb
  have h3 : MultiUnit.rank s c < 3 := MultiUnit.rank_lt_card s c
  omega

/-- Exercise 28.3 & Eq. (28.8) on asymmetric weights `w = ![1, 2, 1]`, `β3 = ![1/2, 1, 1/4]`,
`b = ![12, 5, 8]` (scores `![12, 10, 8]`): DSIC, IR, normalized, matching Myerson's integral
formula, with exact payments `9/2`, `2`, `0`. -/
example :
    let w : Fin 3 → ℝ := ![1, 2, 1]
    let b : Fin 3 → ℝ := ![12, 5, 8]
    (weightedRankingMechanism μ2 β3 w).IsDSIC ∧
    (weightedRankingMechanism μ2 β3 w).IsIR ∧
    (weightedRankingMechanism μ2 β3 w).IsNormalized ∧
    weightedRankingPayment μ2 β3 w b 0 = 9 / 2 ∧
    weightedRankingPayment μ2 β3 w b 1 = 2 ∧
    weightedRankingPayment μ2 β3 w b 2 = 0 ∧
    (∀ j, weightedRankingPayment μ2 β3 w b j =
      myersonPayment (weightedRankingAlloc μ2 β3 w) b j) := by
  let w : Fin 3 → ℝ := ![1, 2, 1]
  let b : Fin 3 → ℝ := ![12, 5, 8]
  have hw : ∀ j : Fin 3, 0 < w j := fun j => by fin_cases j <;> norm_num [w]
  have hb : (0 : Fin 3 → ℝ) ≤ b := fun j => by fin_cases j <;> norm_num [b]
  have hs : (0 : Fin 3 → ℝ) ≤ fun l => w l * b l := fun l => mul_nonneg (hw l).le (hb l)
  obtain ⟨hr0, hr1, hr2⟩ := rank_of_strict_fin3 (s := fun l => w l * b l) (a := 0) (b := 1) (c := 2)
    (by norm_num [w, b]) (by norm_num [w, b])
  have hbr1 : MultiUnit.bidAtRank 1 (fun l => w l * b l) = 10 := by
    rw [MultiUnit.bidAtRank_eq_of_rank_nonneg hs hr1]; norm_num [w, b]
  have hbr2 : MultiUnit.bidAtRank 2 (fun l => w l * b l) = 8 := by
    rw [MultiUnit.bidAtRank_eq_of_rank_nonneg hs hr2]; norm_num [w, b]
  refine ⟨weightedRankingMechanism_isDSIC μ2_strictAnti.antitone (fun i => (μ2_pos i).le)
      (fun j => (β3_pos j).le) hw,
    weightedRankingMechanism_isIR (fun i => (μ2_pos i).le) (fun j => (β3_pos j).le) hw,
    weightedRankingMechanism_isNormalized μ2 β3 hw, ?_, ?_, ?_,
    fun j => weightedRankingPayment_eq_myersonPayment μ2 β3 hw hb j⟩
  · have hlt : MultiUnit.rank (fun l => w l * b l) 0 < 2 := by omega
    rw [weightedRankingPayment_of_rank_lt μ2 β3 w b hlt]
    have hfin : (⟨MultiUnit.rank (fun l => w l * b l) 0, hlt⟩ : Fin 2) = 0 := Fin.ext hr0
    rw [hfin, show Finset.Ici (0 : Fin 2) = Finset.univ by ext x; simp, Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, zero_add, Nat.reduceAdd, hbr1, hbr2]
    norm_num [slotStep, μ2, β3, w]
  · have hlt : MultiUnit.rank (fun l => w l * b l) 1 < 2 := by omega
    rw [weightedRankingPayment_of_rank_lt μ2 β3 w b hlt]
    have hfin : (⟨MultiUnit.rank (fun l => w l * b l) 1, hlt⟩ : Fin 2) = 1 := Fin.ext hr1
    rw [hfin, show Finset.Ici (1 : Fin 2) = {1} by ext x; fin_cases x <;> simp,
      Finset.sum_singleton]
    simp only [Fin.val_one, Nat.reduceAdd, hbr2]
    norm_num [slotStep, μ2, β3, w]
  · exact weightedRankingPayment_of_rank_ge μ2 β3 w b (by omega)

/-- Google rank-by-revenue (`w = β3`) DSIC payment matches the VCG payments `![4, 1]` on
`v3 = ![12, 10, 8]`. -/
example :
    weightedRankingPayment μ2 β3 β3 v3 1 = 4 ∧
    weightedRankingPayment μ2 β3 β3 v3 0 = 1 := by
  obtain ⟨hr1, hr0, _⟩ := rank_of_strict_fin3 (s := fun l => β3 l * v3 l) (a := 1) (b := 0) (c := 2)
    (by norm_num [β3, v3]) (by norm_num [β3, v3])
  have hrank : ∀ r : Fin 2, MultiUnit.rank (fun l => β3 l * v3 l) (emb10 r) = r.val := fun r => by
    fin_cases r <;> simpa [emb10] using ‹_›
  have h0 := weightedRankingPayment_eq_minEnvyFreePrice_of_rank (μ := μ2) β3_pos v3_nonneg hrank 0
  have h1 := weightedRankingPayment_eq_minEnvyFreePrice_of_rank (μ := μ2) β3_pos v3_nonneg hrank 1
  change weightedRankingPayment μ2 β3 β3 v3 1 =
    minEnvyFreePrice μ2 (fun l => β3 l * v3 l) emb10 0 at h0
  change weightedRankingPayment μ2 β3 β3 v3 0 =
    minEnvyFreePrice μ2 (fun l => β3 l * v3 l) emb10 1 at h1
  rw [minPrice_sep_zero] at h0
  rw [minPrice_sep_one] at h1
  exact ⟨h0, h1⟩

/-- Boundary `k = 0`: `weightedRankingMechanism` with 0 slots is DSIC and charges `0`. -/
example : (weightedRankingMechanism (k := 0) Fin.elim0 β3 β3).IsDSIC ∧
    ∀ j : Fin 3, weightedRankingPayment (k := 0) Fin.elim0 β3 β3 v3 j = 0 :=
  ⟨weightedRankingMechanism_isDSIC (fun a => a.elim0) (fun i => i.elim0)
      (fun j => (β3_pos j).le) β3_pos,
   fun _ => weightedRankingPayment_of_rank_ge Fin.elim0 β3 β3 v3 (Nat.zero_le _)⟩

/-! ### 4. Quality-weighted GSP (`wⱼ = βⱼ`) and Exercise 28.4(a,b,c) -/

/-- Exercise 28.4(c): `weightedMinEnvyFreeBid` achieves revenue `5` (= VCG), strictly below a
higher-revenue locally envy-free quality-weighted GSP equilibrium `bHi = ![10, 10, 8]` with
revenue `6`, and `isWeightedGSPEquilibrium_of_isLocallyEnvyFree` certifies that `bHi` is also a
tie-robust quality-weighted GSP equilibrium. -/
example :
    let bMin := weightedMinEnvyFreeBid μ2 β3 v3 emb10
    let bHi : Fin 3 → ℝ := ![10, 10, 8]
    IsWeightedGSPEquilibrium μ2 β3 v3 bMin emb10 ∧
    (∑ i : Fin 2, weightedGspSlotPrice μ2 β3 bMin emb10 i = 5) ∧
    IsLocallyEnvyFree μ2 (fun j => β3 j * v3 j) emb10 (weightedGspSlotPrice μ2 β3 bHi emb10) ∧
    IsWeightedGSPEquilibrium μ2 β3 v3 bHi emb10 ∧
    (∑ i : Fin 2, weightedGspSlotPrice μ2 β3 bHi emb10 i = 6) := by
  let bMin := weightedMinEnvyFreeBid μ2 β3 v3 emb10
  let bHi : Fin 3 → ℝ := ![10, 10, 8]
  obtain ⟨heqMin, -, hrevMin⟩ := weightedGspRevenue_minEnvyFreeBid_le μ2_strictAnti μ2_pos β3_pos
    v3_nonneg emb10_assortative_eff
  have hrev5 : ∑ i : Fin 2, weightedGspSlotPrice μ2 β3 bMin emb10 i = 5 := by
    rw [weightedGspSlotPrice_weightedMinEnvyFreeBid μ2_pos β3_pos emb10, Fin.sum_univ_two,
      minPrice_sep_zero, minPrice_sep_one]
    norm_num
  have hslotHi0 : weightedGspSlotPrice μ2 β3 bHi emb10 0 = 5 := by
    rw [weightedGspSlotPrice_eq μ2 bHi emb10 0 (β3_pos _).ne', gspSlotPrice]
    simp only [gspPerClickPrice, nextSlotValue, show (0 : Fin 2).val + 1 < 2 by decide, ↓reduceDIte]
    change μ2 0 * (β3 (emb10 1) * bHi (emb10 1)) = 5
    rw [emb10_one]; norm_num [μ2, β3, bHi]
  have hslotHi1 : weightedGspSlotPrice μ2 β3 bHi emb10 1 = 1 := by
    rw [weightedGspSlotPrice_eq μ2 bHi emb10 1 (β3_pos _).ne', gspSlotPrice]
    simp only [gspPerClickPrice, nextSlotValue, show ¬((1 : Fin 2).val + 1 < 2) by decide,
      ↓reduceDIte, maxUnassigned_emb10]
    norm_num [μ2, β3, bHi]
  have hlefHi : IsLocallyEnvyFree μ2 (fun j => β3 j * v3 j) emb10
      (weightedGspSlotPrice μ2 β3 bHi emb10) := by
    refine ⟨fun i hi => ?_, fun i hi => ?_, fun _ => ?_, fun _ j hj => ?_⟩
    · obtain rfl : i = 0 := by omega
      change μ2 0 * (β3 (emb10 1) * v3 (emb10 1)) - weightedGspSlotPrice μ2 β3 bHi emb10 0 ≤
        μ2 1 * (β3 (emb10 1) * v3 (emb10 1)) - weightedGspSlotPrice μ2 β3 bHi emb10 1
      rw [hslotHi0, hslotHi1, emb10_one]; norm_num [μ2, β3, v3]
    · obtain rfl : i = 0 := by omega
      change μ2 1 * (β3 (emb10 0) * v3 (emb10 0)) - weightedGspSlotPrice μ2 β3 bHi emb10 1 ≤
        μ2 0 * (β3 (emb10 0) * v3 (emb10 0)) - weightedGspSlotPrice μ2 β3 bHi emb10 0
      rw [hslotHi0, hslotHi1, emb10_zero]; norm_num [μ2, β3, v3]
    · change 0 ≤ μ2 1 * (β3 (emb10 1) * v3 (emb10 1)) - weightedGspSlotPrice μ2 β3 bHi emb10 1
      rw [hslotHi1, emb10_one]; norm_num [μ2, β3, v3]
    · fin_cases j
      · exact absurd ⟨1, rfl⟩ hj
      · exact absurd ⟨0, rfl⟩ hj
      · change μ2 1 * (β3 2 * v3 2) - weightedGspSlotPrice μ2 β3 bHi emb10 1 ≤ 0
        rw [hslotHi1]; norm_num [μ2, β3, v3]
  have hassortHi : IsAssortative (fun j => β3 j * bHi j) emb10 := by
    refine ⟨fun a b hab => ?_, fun i j hj => ?_⟩
    · match a, b with
      | 0, 0 => exact le_rfl
      | 0, 1 => simp only [Function.comp_apply, emb10_zero, emb10_one]; norm_num [β3, bHi]
      | 1, 0 => exact absurd hab (by decide)
      | 1, 1 => exact le_rfl
    · fin_cases j
      · exact absurd ⟨1, rfl⟩ hj
      · exact absurd ⟨0, rfl⟩ hj
      · match i with
        | 0 => simp only [emb10_zero]; norm_num [β3, bHi]
        | 1 => simp only [emb10_one]; norm_num [β3, bHi]
  have heqHi : IsWeightedGSPEquilibrium μ2 β3 v3 bHi emb10 :=
    isWeightedGSPEquilibrium_of_isLocallyEnvyFree μ2_strictAnti μ2_pos β3_pos
      (fun j => by fin_cases j <;> norm_num [bHi]) hassortHi hlefHi
  have hrev6 : ∑ i : Fin 2, weightedGspSlotPrice μ2 β3 bHi emb10 i = 6 := by
    rw [Fin.sum_univ_two, hslotHi0, hslotHi1]; norm_num
  have _ : (5 : ℝ) ≤ 6 := by
    have := hrevMin bHi emb10 (fun j => by fin_cases j <;> norm_num [bHi]) hlefHi
    linarith
  exact ⟨heqMin, hrev5, hlefHi, heqHi, hrev6⟩

/-! ### 5. §28.3.1 Myerson optimal slot auction -/

/-- For i.i.d. uniform `[0, 1]` bidders (`φ v = 2 * v - 1`, reserve `r = 1 / 2`) on 2 slots
`μ2 = ![1, 1/2]`:
1. When `b = ![4/5, 3/5, 1/4]`, bidders 0 and 1 clear the reserve (`1/2`) and bidder 2 is excluded,
   yielding Myerson slot payments `11/20`, `1/4`, `0`.
2. When `b = ![4/5, 1/3, 1/4]`, only bidder 0 clears the reserve so slot 1 is withheld, and
   bidder 0 pays the reserve `1/2` while bidders 1 and 2 pay `0`. -/
example :
    let unif : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
    let φ : ℝ → ℝ := virtualValue unif (fun _ => 1)
    let b₁ : Fin 3 → ℝ := ![4 / 5, 3 / 5, 1 / 4]
    let b₂ : Fin 3 → ℝ := ![4 / 5, 1 / 3, 1 / 4]
    myersonPayment (myersonSlotAlloc μ2 (fun _ => 1) (fun _ => φ)) b₁ 0 = 11 / 20 ∧
    myersonPayment (myersonSlotAlloc μ2 (fun _ => 1) (fun _ => φ)) b₁ 1 = 1 / 4 ∧
    myersonPayment (myersonSlotAlloc μ2 (fun _ => 1) (fun _ => φ)) b₁ 2 = 0 ∧
    myersonPayment (myersonSlotAlloc μ2 (fun _ => 1) (fun _ => φ)) b₂ 0 = 1 / 2 ∧
    myersonPayment (myersonSlotAlloc μ2 (fun _ => 1) (fun _ => φ)) b₂ 1 = 0 := by
  let unif : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  have : IsProbabilityMeasure unif :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]⟩
  let φ : ℝ → ℝ := virtualValue unif (fun _ => 1)
  have hφ_strict : StrictMonoOn φ (Ioi 0) :=
    isRegular_uniform.strictMonoOn_Ioi hasValueDensity_uniform
  have hres : IsReserveThreshold φ (1 / 2) := isReserveThreshold_uniform
  let b₁ : Fin 3 → ℝ := ![4 / 5, 3 / 5, 1 / 4]
  let b₂ : Fin 3 → ℝ := ![4 / 5, 1 / 3, 1 / 4]
  have hb₁ : (0 : Fin 3 → ℝ) ≤ b₁ := fun j => by fin_cases j <;> norm_num [b₁]
  have hb₂ : (0 : Fin 3 → ℝ) ≤ b₂ := fun j => by fin_cases j <;> norm_num [b₂]
  obtain ⟨hr₁0, hr₁1, hr₁2⟩ := rank_of_strict_fin3 (s := b₁) (a := 0) (b := 1) (c := 2)
    (by norm_num [b₁]) (by norm_num [b₁])
  obtain ⟨hr₂0, hr₂1, hr₂2⟩ := rank_of_strict_fin3 (s := b₂) (a := 0) (b := 1) (c := 2)
    (by norm_num [b₂]) (by norm_num [b₂])
  have hbr₁1 : MultiUnit.bidAtRank 1 b₁ = 3 / 5 := by
    rw [MultiUnit.bidAtRank_eq_of_rank_nonneg hb₁ hr₁1]; norm_num [b₁]
  have hbr₁2 : MultiUnit.bidAtRank 2 b₁ = 1 / 4 := by
    rw [MultiUnit.bidAtRank_eq_of_rank_nonneg hb₁ hr₁2]; norm_num [b₁]
  have hbr₂1 : MultiUnit.bidAtRank 1 b₂ = 1 / 3 := by
    rw [MultiUnit.bidAtRank_eq_of_rank_nonneg hb₂ hr₂1]; norm_num [b₂]
  have hbr₂2 : MultiUnit.bidAtRank 2 b₂ = 1 / 4 := by
    rw [MultiUnit.bidAtRank_eq_of_rank_nonneg hb₂ hr₂2]; norm_num [b₂]
  have hφ_45 : 0 ≤ φ (4 / 5) := by
    rw [show φ (4 / 5) = 2 * (4 / 5) - 1 from virtualValue_uniform (by norm_num)]; norm_num
  have hφ_35 : 0 ≤ φ (3 / 5) := by
    rw [show φ (3 / 5) = 2 * (3 / 5) - 1 from virtualValue_uniform (by norm_num)]; norm_num
  have hφ_13 : ¬(0 ≤ φ (1 / 3)) := by
    rw [show φ (1 / 3) = 2 * (1 / 3) - 1 from virtualValue_uniform (by norm_num)]; norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [myersonPayment_myersonSlotAlloc_iid hφ_strict hres hb₁ 0]
    have hcond : MultiUnit.rank b₁ 0 < 2 ∧ 0 < b₁ 0 ∧ 0 ≤ φ (b₁ 0) :=
      ⟨by omega, by norm_num [b₁], by simpa [b₁] using hφ_45⟩
    rw [dite_eq_left hcond]
    have hfin : (⟨MultiUnit.rank b₁ 0, hcond.1⟩ : Fin 2) = 0 := Fin.ext hr₁0
    rw [hfin, show Finset.Ici (0 : Fin 2) = Finset.univ by ext x; simp, Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, zero_add, Nat.reduceAdd, hbr₁1, hbr₁2]
    norm_num [slotStep, μ2]
  · rw [myersonPayment_myersonSlotAlloc_iid hφ_strict hres hb₁ 1]
    have hcond : MultiUnit.rank b₁ 1 < 2 ∧ 0 < b₁ 1 ∧ 0 ≤ φ (b₁ 1) :=
      ⟨by omega, by norm_num [b₁], by simpa [b₁] using hφ_35⟩
    rw [dite_eq_left hcond]
    have hfin : (⟨MultiUnit.rank b₁ 1, hcond.1⟩ : Fin 2) = 1 := Fin.ext hr₁1
    rw [hfin, show Finset.Ici (1 : Fin 2) = {1} by ext x; fin_cases x <;> simp,
      Finset.sum_singleton]
    simp only [Fin.val_one, Nat.reduceAdd, hbr₁2]
    norm_num [slotStep, μ2]
  · rw [myersonPayment_myersonSlotAlloc_iid hφ_strict hres hb₁ 2]
    have hnot : ¬(MultiUnit.rank b₁ 2 < 2 ∧ 0 < b₁ 2 ∧ 0 ≤ φ (b₁ 2)) := fun h => by omega
    rw [dite_eq_right hnot]
  · rw [myersonPayment_myersonSlotAlloc_iid hφ_strict hres hb₂ 0]
    have hcond : MultiUnit.rank b₂ 0 < 2 ∧ 0 < b₂ 0 ∧ 0 ≤ φ (b₂ 0) :=
      ⟨by omega, by norm_num [b₂], by simpa [b₂] using hφ_45⟩
    rw [dite_eq_left hcond]
    have hfin : (⟨MultiUnit.rank b₂ 0, hcond.1⟩ : Fin 2) = 0 := Fin.ext hr₂0
    rw [hfin, show Finset.Ici (0 : Fin 2) = Finset.univ by ext x; simp, Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, zero_add, Nat.reduceAdd, hbr₂1, hbr₂2]
    norm_num [slotStep, μ2]
  · rw [myersonPayment_myersonSlotAlloc_iid hφ_strict hres hb₂ 1]
    have hnot : ¬(MultiUnit.rank b₂ 1 < 2 ∧ 0 < b₂ 1 ∧ 0 ≤ φ (b₂ 1)) := by
      rintro ⟨-, -, hφ1⟩
      exact hφ_13 (by simpa [b₂] using hφ1)
    rw [dite_eq_right hnot]

/-- Applying `integral_sum_payment_le_myersonSlot` to i.i.d. uniform `[0, 1]` bidders: Myerson's
optimal slot auction is DSIC, IR, and weakly revenue-dominates any measurable DSIC/IR slot
mechanism (including `myerson (weightedRankingAlloc μ2 1 1)`). -/
example (M : Cslib.GameTheory.SingleParameter.Mechanism (Fin 3))
    (hM : M.IsDSIC) (hIR : M.IsIR)
    (hMX : ∀ v, 0 ≤ v → M.allocation v ∈ slotFeasible μ2 (fun _ => 1))
    (hMm : ∀ j, Measurable fun v => M.allocation v j) :
    let unif : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
    let opt := myerson (myersonSlotAlloc μ2 (fun _ => 1)
      (fun _ => virtualValue unif (fun _ => 1)))
    opt.IsDSIC ∧ opt.IsIR ∧
    ∫ v, ∑ j, M.payment v j ∂Measure.pi (fun _ : Fin 3 => unif) ≤
      ∫ v, ∑ j, opt.payment v j ∂Measure.pi (fun _ : Fin 3 => unif) := by
  let unif : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  have : IsProbabilityMeasure unif :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]⟩
  refine ⟨myersonSlotMechanism_isDSIC μ2_strictAnti.antitone (fun i => (μ2_pos i).le)
      (fun _ => zero_le_one) (fun _ => hasValueDensity_uniform) (fun _ => isRegular_uniform),
    myersonSlotMechanism_isIR (fun i => (μ2_pos i).le) (fun _ => zero_le_one),
    integral_sum_payment_le_myersonSlot μ2_strictAnti.antitone
      (fun i => by fin_cases i <;> norm_num [μ2])
      (fun _ => ⟨zero_le_one, le_rfl⟩)
      (fun _ => hasValueDensity_uniform) hM hIR hMX hMm⟩

end CslibFrontierTests.GameTheory.SponsoredSearchWeightedGSP
