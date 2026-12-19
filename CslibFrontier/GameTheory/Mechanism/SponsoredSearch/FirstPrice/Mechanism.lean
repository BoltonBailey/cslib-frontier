/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Mechanism.PriorityOrder
public import CslibFrontier.GameTheory.Mechanism.SponsoredSearch.FirstPrice.FullInfo
public import CslibFrontier.GameTheory.Mechanism.Vickrey
import CslibFrontier.GameTheory.Mechanism.MultiUnit

/-!
# Deterministic priority-ranked single-parameter GFP mechanism

Deterministic tie-broken formulation of the unit-weight generalized first price (GFP) sponsored
search auction as a single-parameter mechanism `gfpMechanism μ : SingleParameter.Mechanism ι`
([LahaiePennockSaberiVohra2007], §28.2, p. 702). Bidders are ranked by decreasing bid with ties
broken toward smaller indices via `PriorityOrder.rank` (`bidRank`), producing the canonical
assortative assignment `gfpAssign` and monotone single-parameter allocation rule `gfpAllocation`.

## Main definitions

* `Cslib.GameTheory.SponsoredSearch.slotCtr`: click-through rate of rank `r : ℕ` (`0` past `k`).
* `Cslib.GameTheory.SponsoredSearch.bidRank`, `bidRankEquiv`: `0`-indexed bid rank and rank
  bijection `ι ≃ Fin (Fintype.card ι)`.
* `Cslib.GameTheory.SponsoredSearch.gfpAssign`: canonical deterministic assortative slot assignment.
* `Cslib.GameTheory.SponsoredSearch.gfpAllocation`, `gfpMechanism`: single-parameter multi-slot GFP
  allocation rule and mechanism.

## Main results

* `Cslib.GameTheory.SponsoredSearch.isAssortative_gfpAssign`: `gfpAssign` is assortative.
* `Cslib.GameTheory.SponsoredSearch.bidRank_comp_strictMonoOn`: strictly increasing transforms
  preserve bid ranks.
* `Cslib.GameTheory.SponsoredSearch.bidRank_eq_zero_iff_wins`: rank `0` coincides with
  `SingleParameter.Vickrey.Wins`.
* `Cslib.GameTheory.SponsoredSearch.gfpAllocation_eq_slotAlloc`,
  `gfpMechanism_payment_gfpAssign`: agreement between single-parameter and slot-assignment forms.
* `Cslib.GameTheory.SponsoredSearch.isMonotone_gfpAllocation`: monotonicity under weakly decreasing
  nonnegative CTRs.

## References

* [S. Lahaie, D. M. Pennock, A. Saberi, and R. V. Vohra, *Sponsored Search Auctions*, Ch. 28 in
  *Algorithmic Game Theory*][LahaiePennockSaberiVohra2007]
-/

public section

namespace Cslib.GameTheory.SponsoredSearch

open Cslib.GameTheory.SingleParameter

variable {k : ℕ} {ι : Type*}

/-- Click-through rate of rank `r : ℕ`: `μ ⟨r, h⟩` if `r < k` and `0` otherwise. -/
@[expose] def slotCtr (μ : Fin k → ℝ) (r : ℕ) : ℝ :=
  if h : r < k then μ ⟨r, h⟩ else 0

theorem slotCtr_antitone {μ : Fin k → ℝ} (hμ : Antitone μ) (hμ_nn : ∀ i, 0 ≤ μ i) :
    Antitone (slotCtr μ) := fun _ _ hab => by
  unfold slotCtr
  split_ifs with hb ha ha
  · exact hμ (Fin.le_def.mpr hab)
  · omega
  · exact hμ_nn ⟨_, ha⟩
  · exact le_rfl

theorem slotCtr_nonneg {μ : Fin k → ℝ} (hμ_nn : ∀ i, 0 ≤ μ i) (r : ℕ) : 0 ≤ slotCtr μ r := by
  unfold slotCtr
  split_ifs with h
  · exact hμ_nn ⟨r, h⟩
  · exact le_rfl

/-- Number of bidders strictly beating `i` under bid profile `b`, breaking ties in favor of the
smaller bidder index (`PriorityOrder.rank b i`). -/
noncomputable abbrev bidRank [Fintype ι] [LinearOrder ι] (b : ι → ℝ) (i : ι) : ℕ :=
  PriorityOrder.rank b i

/-- The canonical rank bijection `ι ≃ Fin (Fintype.card ι)` sorting bidders by decreasing bid,
breaking ties toward smaller indices. -/
noncomputable def bidRankEquiv [Fintype ι] [LinearOrder ι] (b : ι → ℝ) :
    ι ≃ Fin (Fintype.card ι) :=
  Equiv.ofBijective (fun i => ⟨bidRank b i, PriorityOrder.rank_lt_card b i⟩) <|
    (Fintype.bijective_iff_injective_and_card _).2
      ⟨fun _ _ h => PriorityOrder.rank_injective b (congrArg Fin.val h), (Fintype.card_fin _).symm⟩

@[simp]
theorem bidRankEquiv_apply_val [Fintype ι] [LinearOrder ι] (b : ι → ℝ) (i : ι) :
    (bidRankEquiv b i).val = bidRank b i := by
  simp only [bidRankEquiv, Equiv.ofBijective_apply]

/-- Canonical deterministic assortative slot assignment `Fin k ↪ ι` induced by `bidRankEquiv`
(breaking ties in favor of smaller bidder indices). -/
noncomputable def gfpAssign [Fintype ι] [LinearOrder ι] (hk : k ≤ Fintype.card ι) (b : ι → ℝ) :
    Fin k ↪ ι :=
  (Fin.castLEEmb hk).trans (bidRankEquiv b).symm.toEmbedding

@[simp]
theorem bidRank_gfpAssign [Fintype ι] [LinearOrder ι] (hk : k ≤ Fintype.card ι) (b : ι → ℝ)
    (i : Fin k) : bidRank b (gfpAssign hk b i) = i.val := by
  have h := (bidRankEquiv b).apply_symm_apply (Fin.castLE hk i)
  simpa only [gfpAssign, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
    Fin.castLEEmb_apply, bidRankEquiv_apply_val, Fin.val_castLE] using congrArg Fin.val h

theorem gfpAssign_eq_iff [Fintype ι] [LinearOrder ι] (hk : k ≤ Fintype.card ι) (b : ι → ℝ)
    (i : Fin k) (j : ι) : gfpAssign hk b i = j ↔ bidRank b j = i.val :=
  ⟨fun h => h ▸ bidRank_gfpAssign hk b i,
    fun h => PriorityOrder.rank_injective b ((bidRank_gfpAssign hk b i).trans h.symm)⟩

/-- `gfpAssign` is always an assortative assignment for `b`. -/
theorem isAssortative_gfpAssign [Fintype ι] [LinearOrder ι] (hk : k ≤ Fintype.card ι)
    (b : ι → ℝ) : IsAssortative b (gfpAssign hk b) := by
  refine ⟨fun r s hrs => by_contra fun hlt => ?_, fun i j hj => by_contra fun hlt => ?_⟩
  · have hrank : bidRank b (gfpAssign hk b s) < bidRank b (gfpAssign hk b r) :=
      PriorityOrder.rank_lt_of_beats (s := b) (Or.inl (lt_of_not_ge hlt))
    rw [bidRank_gfpAssign, bidRank_gfpAssign] at hrank
    exact hrs.not_gt hrank
  · have hrank : bidRank b j < bidRank b (gfpAssign hk b i) :=
      PriorityOrder.rank_lt_of_beats (s := b) (Or.inl (lt_of_not_ge hlt))
    rw [bidRank_gfpAssign] at hrank
    exact hj ⟨⟨bidRank b j, hrank.trans i.isLt⟩, (gfpAssign_eq_iff hk b _ j).2 rfl⟩

/-- Applying a function that is strictly increasing on a set containing all bids preserves every
bidder's rank. -/
theorem bidRank_comp_strictMonoOn [Fintype ι] [LinearOrder ι] {φ : ℝ → ℝ} {s : Set ℝ}
    (hφ : StrictMonoOn φ s) {b : ι → ℝ} (hb : ∀ j, b j ∈ s) (i : ι) :
    bidRank (fun j => φ (b j)) i = bidRank b i := by
  open Classical in
  unfold bidRank PriorityOrder.rank PriorityOrder.rankIn
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  simp only [PriorityOrder.Beats, hφ.lt_iff_lt (hb i) (hb j), hφ.injOn.eq_iff (hb i) (hb j)]

theorem bidRank_eq_zero_iff_wins [Fintype ι] [LinearOrder ι] (b : ι → ℝ) (i : ι) :
    bidRank b i = 0 ↔ SingleParameter.Vickrey.Wins b i := by
  simpa only [bidRank, SingleParameter.MultiUnit.Wins, Nat.lt_one_iff] using
    SingleParameter.MultiUnit.wins_one_iff (b := b) (i := i)

/-- Multi-slot GFP allocation rule in single-parameter form: bidder `i` receives the CTR of its
bid rank `slotCtr μ (bidRank b i)`. -/
@[expose] noncomputable def gfpAllocation [Fintype ι] [LinearOrder ι] (μ : Fin k → ℝ)
    (b : ι → ℝ) (i : ι) : ℝ :=
  slotCtr μ (bidRank b i)

/-- The **generalized first price (GFP) sponsored search auction** as a single-parameter mechanism
([LahaiePennockSaberiVohra2007], §28.2, p. 702): bidders are ranked by bid (ties broken toward
smaller indices) and each bidder pays its own bid per click (`b i * gfpAllocation μ b i`). -/
@[expose] noncomputable def gfpMechanism [Fintype ι] [LinearOrder ι] (μ : Fin k → ℝ) :
    SingleParameter.Mechanism ι where
  allocation := gfpAllocation μ
  payment b i := b i * gfpAllocation μ b i

theorem gfpAllocation_eq_slotAlloc [Fintype ι] [LinearOrder ι] (hk : k ≤ Fintype.card ι)
    (μ : Fin k → ℝ) (b : ι → ℝ) (i : ι) :
    gfpAllocation μ b i = slotAlloc μ (gfpAssign hk b) i := by
  unfold gfpAllocation slotCtr
  split_ifs with h
  · have heq : gfpAssign hk b ⟨bidRank b i, h⟩ = i := (gfpAssign_eq_iff hk b _ i).2 rfl
    simpa only [heq] using (slotAlloc_apply_slot μ (gfpAssign hk b) ⟨bidRank b i, h⟩).symm
  · refine (slotAlloc_of_not_mem_range μ (gfpAssign hk b) ?_).symm
    rintro ⟨r, hr⟩
    have := (gfpAssign_eq_iff hk b r i).1 hr
    omega

/-- For an assigned bidder `gfpAssign hk b i`, the payment charged by `gfpMechanism μ` equals
`gfpSlotPrice μ b (gfpAssign hk b) i`. -/
theorem gfpMechanism_payment_gfpAssign [Fintype ι] [LinearOrder ι] (hk : k ≤ Fintype.card ι)
    (μ : Fin k → ℝ) (b : ι → ℝ) (i : Fin k) :
    (gfpMechanism μ).payment b (gfpAssign hk b i) = gfpSlotPrice μ b (gfpAssign hk b) i := by
  simp only [gfpMechanism, gfpAllocation_eq_slotAlloc hk, slotAlloc_apply_slot, gfpSlotPrice,
    mul_comm]

/-- Under weakly decreasing nonnegative CTRs, `gfpAllocation μ` is a monotone allocation rule. -/
theorem isMonotone_gfpAllocation [Fintype ι] [LinearOrder ι] {μ : Fin k → ℝ}
    (hμ : Antitone μ) (hμ_nn : ∀ i, 0 ≤ μ i) :
    SingleParameter.IsMonotone (gfpAllocation (ι := ι) μ) := fun i b _ _ _ _ _ hle =>
  slotCtr_antitone hμ hμ_nn (PriorityOrder.rank_update_antitone b i hle)

end Cslib.GameTheory.SponsoredSearch
