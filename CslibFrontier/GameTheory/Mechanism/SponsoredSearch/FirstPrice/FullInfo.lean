/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Mechanism.SponsoredSearch.EnvyFree
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Full-information generalized first price (GFP) model and equilibrium non-existence

Static full-information model of the unit-weight generalized first price (GFP) sponsored search
auction ("rank by bid, pay own bid per click") with bidder-independent click-through rates
`μ : Fin k → ℝ` ([LahaiePennockSaberiVohra2007], §§28.2–28.3, pp. 702, 704–705; Exercise 28.5,
p. 716).

## Main definitions

* `Cslib.GameTheory.SponsoredSearch.gfpSlotPrice`, `gfpUtility`, `IsGFPEquilibriumOn`: GFP slot
  payments, quasilinear utility, and pure Nash equilibrium on an allowable bid set `S`.

## Main results

* `Cslib.GameTheory.SponsoredSearch.not_isGFPEquilibriumOn_truthful`: non-truthfulness (§28.3.1).
* `Cslib.GameTheory.SponsoredSearch.not_exists_isGFPEquilibrium_noOverbid`,
  `not_exists_isGFPEquilibrium_of_card_eq`: continuous pure-equilibrium non-existence (§28.3.2).
* `Cslib.GameTheory.SponsoredSearch.not_exists_isGFPEquilibriumOn_grid`: **Exercise 28.5**
  (p. 716), non-existence on discretized bid grids.

## References

* [S. Lahaie, D. M. Pennock, A. Saberi, and R. V. Vohra, *Sponsored Search Auctions*, Ch. 28 in
  *Algorithmic Game Theory*][LahaiePennockSaberiVohra2007]
-/

public section

namespace Cslib.GameTheory.SponsoredSearch

variable {k : ℕ} {ι : Type*}

/-- Total expected payment per impression for slot `i : Fin k` under the generalized first price
(GFP) auction: bidder `σ i` pays its own bid per click ([LahaiePennockSaberiVohra2007], §28.2,
p. 702). -/
@[expose] def gfpSlotPrice (μ : Fin k → ℝ) (b : ι → ℝ) (σ : Fin k ↪ ι) (i : Fin k) : ℝ :=
  μ i * b (σ i)

/-- Quasilinear expected utility per impression of bidder `j` in the GFP auction with CTRs `μ`,
per-click values `v`, bids `b`, and assignment `σ`: `μ i * (v j - b j)` if `j` sits in slot `i`,
and `0` if `j` is unassigned. -/
@[expose] def gfpUtility [DecidableEq ι] (μ : Fin k → ℝ) (v b : ι → ℝ) (σ : Fin k ↪ ι) (j : ι) :
    ℝ :=
  slotAlloc μ σ j * (v j - b j)

/-- Quasilinear utility of the assigned bidder `σ i` under GFP. -/
@[simp]
theorem gfpUtility_apply_slot [DecidableEq ι] (μ : Fin k → ℝ) (v b : ι → ℝ) (σ : Fin k ↪ ι)
    (i : Fin k) :
    gfpUtility μ v b σ (σ i) = μ i * (v (σ i) - b (σ i)) := by
  simp only [gfpUtility, slotAlloc_apply_slot]

/-- An unassigned bidder receives utility `0` under GFP. -/
theorem gfpUtility_of_not_mem_range [DecidableEq ι] (μ : Fin k → ℝ) (v b : ι → ℝ) (σ : Fin k ↪ ι)
    {j : ι} (hj : j ∉ Set.range σ) :
    gfpUtility μ v b σ j = 0 := by
  simp only [gfpUtility, slotAlloc_of_not_mem_range μ σ hj, zero_mul]

/-- A bid profile `b : ι → ℝ` is a **pure-strategy full-information Nash equilibrium** of the GFP
auction on allowable bid set `S : Set ℝ` under tie-breaking rule `alloc : (ι → ℝ) → Fin k ↪ ι`
([LahaiePennockSaberiVohra2007], §28.3.2, p. 705; Exercise 28.5, p. 716) if every bid lies in `S`
and no bidder can strictly increase its utility by deviating to any `z ∈ S`. -/
structure IsGFPEquilibriumOn [DecidableEq ι] (S : Set ℝ) (alloc : (ι → ℝ) → Fin k ↪ ι)
    (μ : Fin k → ℝ) (v b : ι → ℝ) : Prop where
  /-- Every bid belongs to the allowable bid set `S`. -/
  mem_bids : ∀ j, b j ∈ S
  /-- No unilateral deviation to an allowable bid `z ∈ S` strictly increases utility. -/
  noDeviation : ∀ (j : ι) (z : ℝ), z ∈ S →
    gfpUtility μ v (Function.update b j z) (alloc (Function.update b j z)) j ≤
      gfpUtility μ v b (alloc b) j

/-- In a GFP equilibrium, any allowable bid `z ∈ S` strictly exceeding every opponent's bid wins
slot `0`, so `μ 0 * (v j - z)` cannot exceed bidder `j`'s equilibrium utility. -/
private theorem IsGFPEquilibriumOn.slot_zero_le_utility [DecidableEq ι]
    {S : Set ℝ} {alloc : (ι → ℝ) → Fin k ↪ ι} {μ : Fin k → ℝ} {v b : ι → ℝ}
    (heq : IsGFPEquilibriumOn S alloc μ v b)
    (halloc : ∀ b', (∀ y, b' y ∈ S) → IsAssortative b' (alloc b'))
    (hk : 0 < k) {j : ι} {z : ℝ} (hz : z ∈ S) (hgt : ∀ y, y ≠ j → b y < z) :
    μ ⟨0, hk⟩ * (v j - z) ≤ gfpUtility μ v b (alloc b) j := by
  let b' : ι → ℝ := Function.update b j z
  have hσ' : IsAssortative b' (alloc b') := halloc b' <|
    (Function.forall_update_iff b fun _ a => a ∈ S).2 ⟨hz, fun y _ => heq.mem_bids y⟩
  have htop : alloc b' ⟨0, hk⟩ = j := by
    by_contra hne
    have hmax : b' (alloc b' ⟨0, hk⟩) < b' j := by
      simpa only [b', Function.update_self, Function.update_of_ne hne] using hgt _ hne
    rcases em (j ∈ Set.range (alloc b')) with ⟨r, hr⟩ | hj
    · exact hmax.not_ge (hr ▸ hσ'.antitone (Nat.zero_le r.val))
    · exact hmax.not_ge (hσ'.unassigned_le ⟨0, hk⟩ j hj)
  exact (by
    simpa only [htop, b', Function.update_self] using
      gfpUtility_apply_slot μ v b' (alloc b') ⟨0, hk⟩) ▸ heq.noDeviation j z hz

private theorem fin_emb_surjective [Fintype ι] (hcard : Fintype.card ι = k) (σ : Fin k ↪ ι) :
    Function.Surjective σ :=
  ((Fintype.bijective_iff_injective_and_card σ).2
    ⟨σ.injective, by rw [Fintype.card_fin, hcard]⟩).2

/-- When `Fintype.card ι = k` and `0 ∈ S`, deviating to `0` still assigns bidder `j` some slot `s`
with utility `μ s * v j`. -/
private theorem IsGFPEquilibriumOn.exists_slot_mul_val_le [Fintype ι] [DecidableEq ι]
    {S : Set ℝ} {alloc : (ι → ℝ) → Fin k ↪ ι} {μ : Fin k → ℝ} {v b : ι → ℝ}
    (heq : IsGFPEquilibriumOn S alloc μ v b) (hcard : Fintype.card ι = k)
    {j : ι} (h0 : (0 : ℝ) ∈ S) :
    ∃ s : Fin k, μ s * v j ≤ gfpUtility μ v b (alloc b) j := by
  obtain ⟨s, hs⟩ := fin_emb_surjective hcard (alloc (Function.update b j 0)) j
  exact ⟨s, (by
    simpa only [hs, Function.update_self, sub_zero] using
      gfpUtility_apply_slot μ v (Function.update b j 0) (alloc (Function.update b j 0)) s) ▸
    heq.noDeviation j 0 h0⟩

/-- Pigeonhole slot upper bound: if `σ'` is assortative for `b'` and at most `r` bidders other than
`x` bid at least `b' x`, then `x` receives some slot `s ≤ r`. -/
private theorem exists_slot_le_of_card_gt_le [Fintype ι] [DecidableEq ι] {b' : ι → ℝ}
    {σ' : Fin k ↪ ι} (hσ' : IsAssortative b' σ') {x : ι} {r : Fin k}
    (hcard : (Finset.univ.filter fun y : ι => y ≠ x ∧ b' x ≤ b' y).card ≤ r.val) :
    ∃ s : Fin k, s ≤ r ∧ σ' s = x := by
  let H : Finset ι := Finset.univ.filter fun y : ι => y ≠ x ∧ b' x ≤ b' y
  rcases em (x ∈ Set.range σ') with ⟨s, hs⟩ | hx
  · refine ⟨s, Fin.le_def.2 ((?_ : s.val ≤ H.card).trans hcard), hs⟩
    have hsub : (Finset.Iio s).map σ' ⊆ H := fun y hy => by
      obtain ⟨t, ht, rfl⟩ := Finset.mem_map.1 hy
      have hts : t < s := Finset.mem_Iio.1 ht
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
        fun h => hts.ne (σ'.injective (h.trans hs.symm)), hs ▸ hσ'.antitone hts.le⟩
    simpa only [Finset.card_map, Fin.card_Iio] using Finset.card_le_card hsub
  · have hsub : Finset.univ.map σ' ⊆ H := fun y hy => by
      obtain ⟨t, -, rfl⟩ := Finset.mem_map.1 hy
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, fun h => hx ⟨t, h⟩, hσ'.unassigned_le t x hx⟩
    have hle : k ≤ H.card := by
      simpa only [Finset.card_map, Finset.card_fin] using Finset.card_le_card hsub
    exact absurd (hle.trans hcard) r.isLt.not_ge

/-- **Non-truthfulness of GFP** ([LahaiePennockSaberiVohra2007], §28.3.1, p. 704): when there is at
least one slot with positive CTR and a unique highest-value bidder with strictly positive value,
truthful bidding `b = v` is not a continuous-bid GFP equilibrium under any assortative tie-breaking
rule. -/
theorem not_isGFPEquilibriumOn_truthful [Finite ι] [DecidableEq ι]
    {alloc : (ι → ℝ) → Fin k ↪ ι} {μ : Fin k → ℝ} {v : ι → ℝ} (hk : 0 < k)
    (halloc : ∀ b, (∀ j, 0 ≤ b j) → IsAssortative b (alloc b))
    (hμ0 : 0 < μ ⟨0, hk⟩) (hv : ∀ j, 0 ≤ v j)
    {j₀ : ι} (hv0 : 0 < v j₀) (hstrict : ∀ j, j ≠ j₀ → v j < v j₀) :
    ¬ IsGFPEquilibriumOn (Set.Ici 0) alloc μ v v := by
  have := Fintype.ofFinite ι
  intro heq
  let S : Finset ℝ := insert 0 ((Finset.univ.erase j₀).image v)
  let m : ℝ := S.max' (Finset.insert_nonempty _ _)
  have hm_nn : 0 ≤ m := Finset.le_max' S 0 (Finset.mem_insert_self _ _)
  have hm_lt : m < v j₀ := (Finset.max'_lt_iff S _).2 fun x hx => by
    rcases Finset.mem_insert.1 hx with rfl | hx'
    · exact hv0
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx'
      exact hstrict y (Finset.ne_of_mem_erase hy)
  have hdev := heq.slot_zero_le_utility halloc hk (j := j₀) (z := (m + v j₀) / 2)
    (Set.mem_Ici.2 (by linarith)) fun y hy => by
    linarith [Finset.le_max' S (v y) (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem v (Finset.mem_erase.2 ⟨hy, Finset.mem_univ y⟩)))]
  have _ := hv
  rw [show gfpUtility μ v v (alloc v) j₀ = 0 by simp only [gfpUtility, sub_self, mul_zero]] at hdev
  nlinarith

/-- Shared core of continuous pure-equilibrium non-existence for GFP: if every bidder's bid is at
most its value (and `≥ 0`), and a threshold `c ≥ 0` leaves at most `k` bidders with `c < v j` while
at least two bidders strictly prefer slot `0` at price `c` over slot `1` at price `0`, then no pure
GFP equilibrium exists under any assortative tie-breaking rule. -/
theorem not_exists_isGFPEquilibrium_noOverbid [Fintype ι] [DecidableEq ι]
    {alloc : (ι → ℝ) → Fin k ↪ ι} {μ : Fin k → ℝ} {v : ι → ℝ} (hk : 2 ≤ k)
    (halloc : ∀ b, (∀ j, 0 ≤ b j) → IsAssortative b (alloc b))
    (hμ : StrictAnti μ) (hμ_pos : ∀ i, 0 < μ i) (hv : ∀ j, 0 ≤ v j)
    {c : ℝ} (hc : 0 ≤ c)
    (hhi : 2 ≤ (Finset.univ.filter fun j : ι =>
      μ ⟨1, by omega⟩ * v j < μ ⟨0, by omega⟩ * (v j - c)).card)
    (hcap : (Finset.univ.filter fun j : ι => c < v j).card ≤ k) :
    ¬ ∃ b : ι → ℝ, (∀ j, b j ≤ v j) ∧ IsGFPEquilibriumOn (Set.Ici 0) alloc μ v b := by
  rintro ⟨b, hnoOver, heq⟩
  let σ : Fin k ↪ ι := alloc b
  have hσ : IsAssortative b σ := halloc b heq.mem_bids
  have hunass : ∀ y, y ∉ Set.range σ → b y ≤ c := fun y hyr => not_lt.1 fun hby => by
    have hsub : insert y (Finset.univ.map σ) ⊆ Finset.univ.filter fun u : ι => c < v u :=
      fun u hu => Finset.mem_filter.2 ⟨Finset.mem_univ u, (Finset.mem_insert.1 hu).elim
        (fun h => h ▸ hby.trans_le (hnoOver y)) fun hu' =>
          let ⟨t, _, ht⟩ := Finset.mem_map.1 hu'
          ht ▸ (hby.trans_le (hσ.unassigned_le t y hyr)).trans_le (hnoOver (σ t))⟩
    simpa [Finset.card_insert_of_notMem
      (show y ∉ Finset.univ.map σ by simpa [Set.mem_range] using hyr)] using
      (Finset.card_le_card hsub).trans hcap
  have hb_le_c : ∀ i : Fin k, b (σ i) ≤ c := fun i => by_contra fun hnot => by
    let A : Finset (Fin k) := Finset.univ.filter fun j : Fin k => c < b (σ j)
    have hne : A.Nonempty := ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, not_le.1 hnot⟩⟩
    let r : Fin k := A.max' hne
    have hr_gt : c < b (σ r) := (Finset.mem_filter.1 (A.max'_mem hne)).2
    set z : ℝ := (c + b (σ r)) / 2 with hz_def
    let b' : ι → ℝ := Function.update b (σ r) z
    have hsub : (Finset.univ.filter fun y : ι => y ≠ σ r ∧ b' (σ r) ≤ b' y) ⊆
        (Finset.Iio r).map σ := fun y hy => by
      obtain ⟨-, hne_r, hge⟩ := Finset.mem_filter.1 hy
      simp only [b', Function.update_self, Function.update_of_ne hne_r] at hge
      obtain ⟨t, rfl⟩ : y ∈ Set.range σ := by_contra fun hyr => (hunass y hyr).not_gt (by linarith)
      exact Finset.mem_map.2 ⟨t, Finset.mem_Iio.2 <| lt_of_le_of_ne
        (A.le_max' t (Finset.mem_filter.2 ⟨Finset.mem_univ t, by linarith⟩))
        (hne_r <| congrArg σ ·), rfl⟩
    obtain ⟨s, hsr, hs⟩ := exists_slot_le_of_card_gt_le
      (halloc b' ((Function.forall_update_iff b fun _ a => 0 ≤ a).2
        ⟨by linarith, fun j _ => heq.mem_bids j⟩))
      (by simpa only [Finset.card_map, Fin.card_Iio] using Finset.card_le_card hsub)
    have hdev : gfpUtility μ v b' (alloc b') (σ r) ≤ gfpUtility μ v b σ (σ r) :=
      heq.noDeviation (σ r) z (Set.mem_Ici.2 (by linarith))
    rw [← hs, gfpUtility_apply_slot, hs, gfpUtility_apply_slot,
      show b' (σ r) = z from Function.update_self ..] at hdev
    nlinarith [hz_def, hμ.antitone hsr, hμ_pos r, hnoOver (σ r)]
  have hb_all_le : ∀ j : ι, b j ≤ c := fun j =>
    if hj : j ∈ Set.range σ then let ⟨i, hi⟩ := hj; hi ▸ hb_le_c i else hunass j hj
  obtain ⟨a, ha, a', ha', haa'⟩ := Finset.one_lt_card.1 (Nat.one_lt_two.trans_le hhi)
  obtain ⟨j, hjhi, hjne⟩ : ∃ j : ι,
      μ ⟨1, by omega⟩ * v j < μ ⟨0, by omega⟩ * (v j - c) ∧ j ≠ σ ⟨0, by omega⟩ :=
    if h : a = σ ⟨0, by omega⟩ then ⟨a', (Finset.mem_filter.1 ha').2, (haa' <| h.trans ·.symm)⟩
    else ⟨a, (Finset.mem_filter.1 ha).2, h⟩
  have hμ0 : 0 < μ ⟨0, by omega⟩ := hμ_pos ⟨0, by omega⟩
  let ε : ℝ := (μ ⟨0, by omega⟩ * (v j - c) - μ ⟨1, by omega⟩ * v j) / (2 * μ ⟨0, by omega⟩)
  have hε : 0 < ε := div_pos (sub_pos.2 hjhi) (by positivity)
  have hdev := heq.slot_zero_le_utility halloc (by omega) (j := j) (z := c + ε)
    (Set.mem_Ici.2 (by linarith)) fun y _ => by linarith [hb_all_le y]
  rw [sub_add_eq_sub_sub, mul_sub] at hdev
  have hmul : 2 * (μ ⟨0, by omega⟩ * ε) = μ ⟨0, by omega⟩ * (v j - c) - μ ⟨1, by omega⟩ * v j :=
    (mul_assoc ..).symm.trans (mul_div_cancel₀ _ (by positivity))
  have hold_le : gfpUtility μ v b σ j ≤ μ ⟨1, by omega⟩ * v j := by
    rcases em (j ∈ Set.range σ) with ⟨s, rfl⟩ | hjr
    · rw [gfpUtility_apply_slot]
      nlinarith [hμ.antitone (Fin.le_def.2 <| Nat.pos_of_ne_zero fun hs0 =>
          hjne (congrArg σ (Fin.ext hs0)) : (⟨1, by omega⟩ : Fin k) ≤ s),
        hμ_pos s, hv (σ s), Set.mem_Ici.1 (heq.mem_bids (σ s))]
    · exact (gfpUtility_of_not_mem_range μ v b σ hjr).trans_le
        (mul_nonneg (hμ_pos ⟨1, by omega⟩).le (hv j))
  linarith

/-- **Continuous GFP pure-equilibrium non-existence (`n = k ≥ 2`, no overbidding restriction)**
([LahaiePennockSaberiVohra2007], §28.3.2, p. 705): with `k ≥ 2` slots, `k` bidders having strictly
positive values, and strictly decreasing positive CTRs, the continuous-bid GFP auction admits no
pure-strategy full-information Nash equilibrium under any assortative tie-breaking rule (even when
overbidding is allowed). -/
theorem not_exists_isGFPEquilibrium_of_card_eq [Fintype ι] [DecidableEq ι]
    {alloc : (ι → ℝ) → Fin k ↪ ι} {μ : Fin k → ℝ} {v : ι → ℝ} (hk : 2 ≤ k)
    (hcard : Fintype.card ι = k)
    (halloc : ∀ b, (∀ j, 0 ≤ b j) → IsAssortative b (alloc b))
    (hμ : StrictAnti μ) (hμ_pos : ∀ i, 0 < μ i) (hv : ∀ j, 0 < v j) :
    ¬ ∃ b : ι → ℝ, IsGFPEquilibriumOn (Set.Ici 0) alloc μ v b := by
  rintro ⟨b, heq⟩
  have hnoOver : ∀ j : ι, b j ≤ v j := fun j => by
    obtain ⟨i, hi⟩ := fin_emb_surjective hcard (alloc b) j
    obtain ⟨s, hs⟩ := heq.exists_slot_mul_val_le hcard (j := j) le_rfl
    rw [← hi, gfpUtility_apply_slot, hi] at hs
    nlinarith [hμ_pos i, hμ_pos s, hv j]
  have hhi : 2 ≤ (Finset.univ.filter fun j : ι =>
      μ ⟨1, by omega⟩ * v j < μ ⟨0, by omega⟩ * (v j - 0)).card := by
    rw [Finset.filter_true_of_mem fun j _ => by
      simpa only [sub_zero] using mul_lt_mul_of_pos_right (hμ (by simp [Fin.lt_def])) (hv j),
      Finset.card_univ, hcard]
    exact hk
  exact not_exists_isGFPEquilibrium_noOverbid hk halloc hμ hμ_pos (fun j => (hv j).le) le_rfl hhi
    ((Finset.card_filter_le _ _).trans (by rw [Finset.card_univ, hcard])) ⟨b, hnoOver, heq⟩

/-- **Exercise 28.5** ([LahaiePennockSaberiVohra2007], p. 716): non-existence of pure-strategy
full-information GFP equilibrium on a **discretized bid grid** `{m * δ | m : ℕ}` (`δ > 0`).
For two slots (`μ 0 > μ 1 > 0`) and two bidders whose values satisfy
`2 * δ * μ 0 < (μ 0 - μ 1) * v j`, no pure GFP equilibrium exists under *any* assortative
tie-breaking rule (even allowing overbidding). -/
theorem not_exists_isGFPEquilibriumOn_grid [Fintype ι] [DecidableEq ι]
    {alloc : (ι → ℝ) → Fin 2 ↪ ι} {μ : Fin 2 → ℝ} {v : ι → ℝ} {δ : ℝ}
    (hcard : Fintype.card ι = 2)
    (halloc : ∀ b, (∀ j, b j ∈ (fun m : ℕ => (m : ℝ) * δ) '' Set.univ) → IsAssortative b (alloc b))
    (hμ : μ 1 < μ 0) (hμ1 : 0 < μ 1) (hδ : 0 < δ)
    (hv : ∀ j, 2 * δ * μ 0 < (μ 0 - μ 1) * v j) :
    ¬ ∃ b : ι → ℝ, IsGFPEquilibriumOn ((fun m : ℕ => (m : ℝ) * δ) '' Set.univ) alloc μ v b := by
  rintro ⟨b, heq⟩
  have hμ0 : 0 < μ 0 := hμ1.trans hμ
  have hv_pos (j : ι) : 0 < v j :=
    pos_of_mul_pos_right ((by nlinarith : (0 : ℝ) < 2 * δ * μ 0).trans (hv j)) (sub_nonneg.2 hμ.le)
  have hmem (m : ℕ) : (m : ℝ) * δ ∈ (fun m : ℕ => (m : ℝ) * δ) '' Set.univ := ⟨m, trivial, rfl⟩
  let σ : Fin 2 ↪ ι := alloc b
  obtain ⟨m₀, -, hm₀⟩ := heq.mem_bids (σ 0)
  obtain ⟨m₁, -, hm₁⟩ := heq.mem_bids (σ 1)
  have hall_two (y : ι) : y = σ 0 ∨ y = σ 1 :=
    let ⟨r, hr⟩ := fin_emb_surjective hcard σ y
    match r with | 0 => Or.inl hr.symm | 1 => Or.inr hr.symm
  have hm₁_zero : m₁ = 0 := by
    by_contra hm₁_ne
    obtain ⟨s, hs⟩ := heq.exists_slot_mul_val_le hcard (j := σ 1)
      (by simpa only [Nat.cast_zero, zero_mul] using hmem 0)
    rw [show alloc b = σ from rfl, gfpUtility_apply_slot, ← hm₁] at hs
    have hμs : μ 1 ≤ μ s := match s with | 0 => hμ.le | 1 => le_rfl
    have hm₁_pos : 0 < (m₁ : ℝ) * δ := mul_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero hm₁_ne)) hδ
    nlinarith [hv_pos (σ 1)]
  have hb₁ : b (σ 1) = 0 := by simpa only [hm₁_zero, Nat.cast_zero, zero_mul] using hm₁.symm
  have hm₀_le : m₀ ≤ 1 := by
    by_contra hm₀_gt
    have hdev := heq.slot_zero_le_utility halloc (by omega) (j := σ 0) (hmem 1) fun y hy =>
      (hall_two y).elim (absurd · hy) fun h => by
        simpa only [h, hb₁, Nat.cast_one, one_mul] using hδ
    rw [show alloc b = σ from rfl, gfpUtility_apply_slot, ← hm₀] at hdev
    have : (1 : ℝ) < (m₀ : ℝ) := Nat.one_lt_cast.2 (by omega)
    nlinarith [show μ 0 * (v (σ 0) - δ) ≤ μ 0 * (v (σ 0) - (m₀ : ℝ) * δ) by
      simpa only [show (⟨0, by omega⟩ : Fin 2) = 0 from rfl, Nat.cast_one, one_mul] using hdev,
      mul_pos hμ0 hδ]
  have hdev := heq.slot_zero_le_utility halloc (by omega) (j := σ 1) (hmem (m₀ + 1)) fun y hy =>
    (hall_two y).elim (fun h => h ▸ hm₀ ▸
      mul_lt_mul_of_pos_right (by exact_mod_cast Nat.lt_succ_self m₀) hδ) (absurd · hy)
  rw [show alloc b = σ from rfl, gfpUtility_apply_slot, hb₁, sub_zero] at hdev
  have : ((m₀ + 1 : ℕ) : ℝ) ≤ 2 := by simpa using (Nat.cast_le (α := ℝ)).2 (Nat.succ_le_succ hm₀_le)
  nlinarith [show μ 0 * (v (σ 1) - ((m₀ + 1 : ℕ) : ℝ) * δ) ≤ μ 1 * v (σ 1) from hdev,
    hv (σ 1), mul_pos hμ0 hδ]

end Cslib.GameTheory.SponsoredSearch
