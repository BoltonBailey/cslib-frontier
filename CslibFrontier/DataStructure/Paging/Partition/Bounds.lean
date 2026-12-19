/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Paging.Partition.Tracker
public import Mathlib.NumberTheory.Harmonic.Defs
import CslibFrontier.Foundations.NumberTheory.Harmonic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Harmonic potential upper bound and offline deficit lower bound for Partition

Proves the two deterministic inequalities underlying the `(H_k, 0)`-competitiveness of the
McGeoch–Sleator Partition algorithm [McGeochSleator1991]:

* `partExpectedCost_le_harmonic_mul_outsideCount`: `E[PARTITION] ≤ H_k · #outside` via the harmonic
  potential `Φ = ∑_i (H_{k_i + 1} - 1)`.
* `outsideCount_le_scheduleCost`: `#outside ≤ OPT` via the suffix deficit
  `max_{0 ≤ i ≤ m} (|C \ U_i| - k_i)` against any demand-paging offline schedule.
* `partExpectedCost_le_harmonic_mul_scheduleCost`: `partExpectedCost ≤ H_k · OPT`.

## References

* [L. A. McGeoch and D. D. Sleator, *A Strongly Competitive Randomized Paging
  Algorithm*][McGeochSleator1991]
-/

public section

namespace Cslib.DataStructure.Paging

open Cslib.DataStructure.Online

/-! ### Harmonic potential bound (`E[PARTITION] ≤ H_k · #outside`) -/

private def blocksPotential {α : Type} : List (PartBlock α) → ℚ
  | [] => 0
  | b :: bs => (harmonic (b.quota + 1) - 1) + blocksPotential bs

private def partPotential {α : Type} (tr : PartTracker α) : ℚ :=
  blocksPotential tr.blocks

private def tailHarmonicDrop {α : Type} : List (PartBlock α) → ℚ
  | [] => 0
  | b :: bs => ((b.quota : ℚ) + 1)⁻¹ + tailHarmonicDrop bs

private theorem blocksPotential_nonneg {α : Type} (bs : List (PartBlock α)) :
    0 ≤ blocksPotential bs := by
  induction bs with
  | nil => exact le_rfl
  | cons b bs ih =>
    exact add_nonneg (sub_nonneg.mpr (one_le_harmonic (Nat.succ_ne_zero b.quota))) ih

private theorem one_sub_tailHitProb_le {α : Type} (bs : List (PartBlock α)) :
    1 - tailHitProb bs ≤ tailHarmonicDrop bs := by
  induction bs with
  | nil => simp [tailHitProb, tailHarmonicDrop]
  | cons b bs ih =>
    simp only [tailHitProb, tailHarmonicDrop]
    have hqpos : (0 : ℚ) < (b.quota : ℚ) + 1 := by positivity
    have hsplit : (b.quota : ℚ) / ((b.quota : ℚ) + 1) = 1 - ((b.quota : ℚ) + 1)⁻¹ := by
      field_simp [hqpos.ne']
      ring
    have hmul : ((b.quota : ℚ) + 1)⁻¹ * tailHitProb bs ≤ ((b.quota : ℚ) + 1)⁻¹ := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (tailHitProb_le_one bs)
        (inv_nonneg.mpr hqpos.le)
    rw [hsplit]
    linarith

private theorem blocksPotential_append {α : Type} (bs₁ bs₂ : List (PartBlock α)) :
    blocksPotential (bs₁ ++ bs₂) = blocksPotential bs₁ + blocksPotential bs₂ := by
  induction bs₁ with
  | nil => simp [blocksPotential]
  | cons b bs ih => simp [blocksPotential, ih, add_assoc]

private theorem blocksPotential_dropZeroQuota_le {α : Type} (bs : List (PartBlock α)) :
    blocksPotential (dropZeroQuota PartBlock.quota bs) ≤ blocksPotential bs := by
  rcases dropZeroQuota_cases PartBlock.quota bs with
    ⟨_, hdrop⟩ | ⟨pref, z, suf, rfl, _, _, hdrop⟩
  · rw [hdrop]
  · rw [hdrop, blocksPotential_append]
    simp only [blocksPotential]
    linarith [blocksPotential_nonneg pref, one_le_harmonic (Nat.succ_ne_zero z.quota)]

private theorem blocksPotential_decQuotas {α : Type} {bs : List (PartBlock α)}
    (hpos : ∀ b ∈ bs, 0 < b.quota) :
    blocksPotential (decQuotas bs) + tailHarmonicDrop bs = blocksPotential bs := by
  induction bs with
  | nil => simp [decQuotas, blocksPotential, tailHarmonicDrop]
  | cons b bs ih =>
    have hsucc : b.quota - 1 + 1 = b.quota := Nat.sub_add_cancel (hpos b List.mem_cons_self)
    have hharm : harmonic (b.quota + 1) = harmonic b.quota + ((b.quota : ℚ) + 1)⁻¹ := by
      simpa only [Nat.cast_add, Nat.cast_one] using harmonic_succ b.quota
    simp only [decQuotas, blocksPotential, tailHarmonicDrop, hsucc, hharm]
    linarith [ih fun x hx => hpos x (List.mem_cons_of_mem b hx)]

section Decidable

variable {α : Type} [DecidableEq α]

private theorem blocksMissProb_add_promote_le {bs : List (PartBlock α)} {p : α}
    (hpos : ∀ b ∈ bs, 0 < b.quota) (hp : p ∈ blocksPages bs) :
    blocksMissProb p bs + blocksPotential (promoteBlocks bs p) ≤ blocksPotential bs := by
  induction bs with
  | nil => simp [blocksPages] at hp
  | cons b bs ih =>
    simp only [blocksMissProb, promoteBlocks]
    by_cases hp_b : p ∈ b.pages
    · simp only [hp_b, ↓reduceIte]
      have hdec : blocksPotential (⟨b.pages.erase p, b.quota - 1⟩ :: decQuotas bs) +
          tailHarmonicDrop (b :: bs) = blocksPotential (b :: bs) :=
        blocksPotential_decQuotas hpos
      linarith [one_sub_tailHitProb_le (b :: bs)]
    · simp only [hp_b, ↓reduceIte, blocksPotential]
      have hp_rest : p ∈ blocksPages bs := (Finset.mem_union.mp hp).resolve_left hp_b
      linarith [ih (fun c hc => hpos c (List.mem_cons_of_mem b hc)) hp_rest]

private theorem blocksMissProb_of_notMem_blocksPages {bs : List (PartBlock α)} {p : α}
    (hp : p ∉ blocksPages bs) : blocksMissProb p bs = 1 := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have hnot : p ∉ b.pages ∧ p ∉ blocksPages bs := by simpa [blocksPages] using hp
    simp [blocksMissProb, hnot.1, ih hnot.2]

private theorem stepPartCost_add_potential_le {k : ℕ} (hk : 0 < k) {tr : PartTracker α}
    (htr : ValidPartTracker k tr) (p : α) :
    stepPartCost tr p + partPotential (stepPartTracker k tr p) ≤
      (if isOutsideReq tr p then harmonic k else 0) + partPotential tr := by
  by_cases hp_top : p ∈ tr.top
  · simp [stepPartCost, stepPartTracker, isOutsideReq, hp_top]
  · by_cases hp_bs : p ∈ blocksPages tr.blocks
    · simp only [stepPartCost, stepPartTracker, isOutsideReq, partPotential, hp_top, hp_bs,
        not_true_eq_false, and_false, decide_false, Bool.false_eq_true, ↓reduceIte, zero_add]
      linarith [blocksPotential_dropZeroQuota_le (promoteBlocks tr.blocks p),
        blocksMissProb_add_promote_le htr.1.forall_quota_ge hp_bs]
    · simp only [stepPartCost, stepPartTracker, isOutsideReq, partPotential, hp_top, hp_bs,
        not_false_eq_true, and_self, decide_true, ↓reduceIte,
        blocksMissProb_of_notMem_blocksPages hp_bs]
      by_cases hlt : tr.top.card + lastQuota tr.blocks < k
      · simp only [hlt, ↓reduceIte]
        linarith [one_le_harmonic hk.ne']
      · simp only [hlt, ↓reduceIte]
        have hdrop := blocksPotential_dropZeroQuota_le (tr.blocks ++ [⟨tr.top, k - 1⟩])
        simp only [blocksPotential_append, blocksPotential, Nat.sub_add_cancel hk,
          add_zero] at hdrop
        linarith

private theorem partExpectedCost_add_potential_le {k : ℕ} (hk : 0 < k) {tr : PartTracker α}
    (htr : ValidPartTracker k tr) (reqs : List α) :
    partExpectedCost k tr reqs + partPotential (runPartTracker k tr reqs) ≤
      harmonic k * (outsideCount k tr reqs : ℚ) + partPotential tr := by
  induction reqs generalizing tr with
  | nil => simp [partExpectedCost, runPartTracker, outsideCount]
  | cons p rs ih =>
    simp only [partExpectedCost, runPartTracker, outsideCount]
    have hstep := stepPartCost_add_potential_le hk htr p
    have hih := ih (validPartTracker_step hk htr p)
    cases h : isOutsideReq tr p <;>
      simp only [h, ↓reduceIte, Bool.false_eq_true, zero_add, Nat.cast_add, Nat.cast_one,
        mul_add, mul_one] at hstep ⊢ <;>
      linarith

/-- **Harmonic potential bound (`E[PARTITION] ≤ H_k · #outside`).** From any admissible initial
cache `s₀`, the rational expected cost of `partitionStrategy` is at most `harmonic k` times the
number of outside requests. -/
theorem partExpectedCost_le_harmonic_mul_outsideCount {k : ℕ} (hk : 0 < k) {s₀ : Finset α}
    (hs₀ : ValidCache k s₀) (reqs : List α) :
    partExpectedCost k (initPartTracker s₀) reqs ≤
      harmonic k * (outsideCount k (initPartTracker s₀) reqs : ℚ) := by
  have h := partExpectedCost_add_potential_le hk (validPartTracker_init hs₀) reqs
  have hinit : partPotential (initPartTracker s₀) = 0 := rfl
  have hnn : 0 ≤ partPotential (runPartTracker k (initPartTracker s₀) reqs) :=
    blocksPotential_nonneg _
  linarith

/-! ### Offline deficit lower bound (`#outside ≤ OPT`) -/

private def blocksDeficit (top C : Finset α) : ℕ → List (PartBlock α) → ℕ
  | prevQ, [] => (C \ top).card - prevQ
  | prevQ, b :: bs =>
    max ((C \ (b.pages ∪ blocksPages bs ∪ top)).card - prevQ)
      (blocksDeficit top C b.quota bs)

private def offlineDeficit (tr : PartTracker α) (C : Finset α) : ℕ :=
  blocksDeficit tr.top C 0 tr.blocks

private theorem card_sdiff_le_of_step {k : ℕ} {C C' U : Finset α} {p : α}
    (hstep : ValidStep k C p C') (hpU : p ∈ U) :
    (C' \ U).card ≤ (C \ U).card := by
  refine Finset.card_le_card fun x hx => ?_
  obtain ⟨hxC', hxU⟩ := Finset.mem_sdiff.mp hx
  have hxp : x ≠ p := fun h => hxU (h ▸ hpU)
  refine Finset.mem_sdiff.mpr ⟨?_, hxU⟩
  by_cases hpC : p ∈ C
  · rwa [validStep_hit_eq hstep hpC] at hxC'
  · exact (Finset.mem_insert.mp (validStep_miss_subset hstep hpC hxC')).resolve_left hxp

private theorem card_sdiff_insert_step {k : ℕ} {C C' U : Finset α} {p : α}
    (hstep : ValidStep k C p C') (hpU : p ∉ U) :
    (C' \ insert p U).card ≤ (C \ U).card - (if p ∈ C then 1 else 0) ∧
      (C' \ insert p U).card + 1 ≤ (C \ U).card + stepCost C p C' := by
  by_cases hpC : p ∈ C
  · have hmem : p ∈ C \ U := Finset.mem_sdiff.mpr ⟨hpC, hpU⟩
    have hpos : 1 ≤ (C \ U).card := Finset.card_pos.mpr ⟨p, hmem⟩
    rw [validStep_hit_eq hstep hpC, stepCost_of_mem hpC, Finset.sdiff_insert,
      Finset.card_erase_of_mem hmem]
    simp only [hpC, ↓reduceIte]
    omega
  · have hle : (C' \ insert p U).card ≤ (C \ U).card :=
      (card_sdiff_le_of_step hstep (Finset.mem_insert_self p U)).trans
        (Finset.card_le_card (Finset.sdiff_subset_sdiff Finset.Subset.rfl
          (Finset.subset_insert p U)))
    rw [stepCost_of_notMem hpC]
    simp only [hpC, ↓reduceIte, Nat.sub_zero]
    omega

private theorem blocksDeficit_le_of_step_mem_top {k : ℕ} {top C C' : Finset α} {p : α}
    (hstep : ValidStep k C p C') (hp_top : p ∈ top) :
    ∀ (prevQ : ℕ) (bs : List (PartBlock α)),
      blocksDeficit top C' prevQ bs ≤ blocksDeficit top C prevQ bs
  | prevQ, [] => Nat.sub_le_sub_right (card_sdiff_le_of_step hstep hp_top) prevQ
  | prevQ, b :: bs =>
    max_le_max (Nat.sub_le_sub_right
      (card_sdiff_le_of_step hstep (Finset.mem_union_right _ hp_top)) prevQ)
      (blocksDeficit_le_of_step_mem_top hstep hp_top b.quota bs)

private theorem blocksDeficit_le_append (top C : Finset α) :
    ∀ (prevQ : ℕ) (pref suf : List (PartBlock α)),
      blocksDeficit top C (lastQuotaFrom prevQ pref) suf ≤ blocksDeficit top C prevQ (pref ++ suf)
  | _, [], _ => le_rfl
  | _, b :: pref, suf =>
    (blocksDeficit_le_append top C b.quota pref suf).trans (le_max_right _ _)

private theorem blocksDeficit_dropZeroQuota_le (top C : Finset α) (bs : List (PartBlock α)) :
    blocksDeficit top C 0 (dropZeroQuota PartBlock.quota bs) ≤ blocksDeficit top C 0 bs := by
  rcases dropZeroQuota_cases PartBlock.quota bs with
    ⟨_, hdrop⟩ | ⟨pref, z, suf, rfl, hz0, _, hdrop⟩
  · rw [hdrop]
  · have hle := blocksDeficit_le_append top C 0 (pref ++ [z]) suf
    simp only [List.append_assoc, List.singleton_append, lastQuotaFrom_append,
      lastQuotaFrom, hz0] at hle
    rwa [hdrop]

private theorem card_sdiff_singleton_sub_zero {k : ℕ} {C C' : Finset α} {p : α}
    (hstep : ValidStep k C p C') : (C' \ {p}).card - (k - 1) = 0 := by
  have h1 : (C' \ {p}).card = C'.card - 1 := by
    rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hstep.2.2.1]
  have h2 := hstep.2.1
  omega

private theorem blocksDeficit_decQuotas_step {k : ℕ} {top C C' : Finset α} {p : α}
    (hstep : ValidStep k C p C') (hp_top : p ∉ top) :
    ∀ (prevQ : ℕ) (bs : List (PartBlock α)),
      0 < prevQ → (∀ b ∈ bs, 0 < b.quota) → p ∉ blocksPages bs →
      blocksDeficit (insert p top) C' (prevQ - 1) (decQuotas bs) ≤
        stepCost C p C' + blocksDeficit top C prevQ bs
  | prevQ, [], hprev, _, _ => by
    simp only [decQuotas, blocksDeficit]
    obtain ⟨_, _⟩ := card_sdiff_insert_step hstep hp_top
    omega
  | prevQ, b :: bs, hprev, hpos, hp_bs => by
    have hnot : p ∉ b.pages ∧ p ∉ blocksPages bs := by simpa [blocksPages] using hp_bs
    simp only [decQuotas, blocksDeficit, blocksPages_decQuotas, Finset.union_insert]
    refine max_le ?_ ?_
    · obtain ⟨_, _⟩ := card_sdiff_insert_step hstep
        (show p ∉ b.pages ∪ blocksPages bs ∪ top by simp [hnot.1, hnot.2, hp_top])
      have hle_max : (C \ (b.pages ∪ blocksPages bs ∪ top)).card - prevQ ≤
          max ((C \ (b.pages ∪ blocksPages bs ∪ top)).card - prevQ)
            (blocksDeficit top C b.quota bs) := le_max_left _ _
      omega
    · exact (blocksDeficit_decQuotas_step hstep hp_top b.quota bs (hpos b List.mem_cons_self)
        (fun x hx => hpos x (List.mem_cons_of_mem b hx)) hnot.2).trans
        (Nat.add_le_add_left (le_max_right _ _) _)

private theorem max_sub_le_add_max_of_step {k : ℕ} {C C' U : Finset α} {p : α}
    {prevQ d d' : ℕ} (hstep : ValidStep k C p C') (hpU : p ∈ U)
    (hd : d' ≤ stepCost C p C' + d) :
    max ((C' \ U).card - prevQ) d' ≤ stepCost C p C' + max ((C \ U).card - prevQ) d :=
  max_le
    ((Nat.sub_le_sub_right (card_sdiff_le_of_step hstep hpU) prevQ).trans
      ((le_max_left _ _).trans (Nat.le_add_left _ _)))
    (hd.trans (Nat.add_le_add_left (le_max_right _ _) _))

private theorem blocksDeficit_promote_step {k : ℕ} {top C C' : Finset α} {p : α}
    (hstep : ValidStep k C p C') (hp_top : p ∉ top) :
    ∀ {prevQ : ℕ} {bs : List (PartBlock α)},
      ValidBlocks k 1 prevQ bs → p ∈ blocksPages bs →
      blocksDeficit (insert p top) C' prevQ (promoteBlocks bs p) ≤
        stepCost C p C' + blocksDeficit top C prevQ bs
  | _, [], _, hp => by simp [blocksPages] at hp
  | prevQ, b :: bs, hbs, hp => by
    obtain ⟨hd, hqpos, _, _, hrest⟩ := hbs
    simp only [promoteBlocks]
    by_cases hp_b : p ∈ b.pages
    · simp only [hp_b, ↓reduceIte, blocksDeficit, blocksPages_decQuotas]
      rw [Finset.union_insert, ← Finset.insert_union, ← Finset.insert_union,
        Finset.insert_erase hp_b]
      exact max_sub_le_add_max_of_step hstep
        (Finset.mem_union_left _ (Finset.mem_union_left _ hp_b))
        (blocksDeficit_decQuotas_step hstep hp_top b.quota bs hqpos hrest.forall_quota_ge
          (Finset.disjoint_left.mp hd hp_b))
    · simp only [hp_b, ↓reduceIte, blocksDeficit]
      have hp_rest : p ∈ blocksPages bs := (Finset.mem_union.mp hp).resolve_left hp_b
      rw [(promoteBlocks_spec hrest hp_rest).2.1, Finset.union_insert, ← Finset.insert_union,
        ← Finset.union_insert, Finset.insert_erase hp_rest]
      exact max_sub_le_add_max_of_step hstep
        (Finset.mem_union_left _ (Finset.mem_union_right _ hp_rest))
        (blocksDeficit_promote_step hstep hp_top hrest hp_rest)

private theorem blocksDeficit_append_step {k : ℕ} {top C C' : Finset α} {p : α}
    (hstep : ValidStep k C p C') (hp_top : p ∉ top) :
    ∀ (prevQ : ℕ) (bs : List (PartBlock α)),
      p ∉ blocksPages bs →
      blocksDeficit {p} C' prevQ (bs ++ [⟨top, k - 1⟩]) ≤
        blocksDeficit top C prevQ bs - if p ∈ C then 1 else 0
  | prevQ, [], _ => by
    simp only [List.nil_append, blocksDeficit, blocksPages, Finset.union_empty,
      card_sdiff_singleton_sub_zero hstep, max_eq_left (Nat.zero_le _), Finset.union_singleton]
    have h1 := (card_sdiff_insert_step hstep hp_top).1
    omega
  | prevQ, b :: bs, hp_bs => by
    have hnot : p ∉ b.pages ∧ p ∉ blocksPages bs := by simpa [blocksPages] using hp_bs
    simp only [List.cons_append, blocksDeficit, blocksPages_append, blocksPages, Finset.union_empty,
      Finset.union_singleton, ← Finset.union_assoc]
    have h1 := (card_sdiff_insert_step hstep
      (show p ∉ b.pages ∪ blocksPages bs ∪ top by simp [hnot.1, hnot.2, hp_top])).1
    have hih := blocksDeficit_append_step hstep hp_top b.quota bs hnot.2
    omega

private theorem le_offlineDeficit_of_mem_sdiff {tr : PartTracker α} {C : Finset α} {p : α}
    (hpC : p ∈ C) (hp_top : p ∉ tr.top) (hp_bs : p ∉ blocksPages tr.blocks) :
    1 ≤ offlineDeficit tr C := by
  unfold offlineDeficit
  cases h : tr.blocks with
  | nil => exact Finset.card_pos.mpr ⟨p, Finset.mem_sdiff.mpr ⟨hpC, hp_top⟩⟩
  | cons b bs =>
    refine le_trans ?_ (le_max_left _ _)
    simp only [h, blocksPages, Finset.mem_union, not_or] at hp_bs
    exact Finset.card_pos.mpr ⟨p, by simp [hpC, hp_bs.1, hp_bs.2, hp_top]⟩

private theorem step_outsideCount_add_deficit_le {k : ℕ} {tr : PartTracker α}
    (htr : ValidPartTracker k tr) {C C' : Finset α} {p : α} (hstep : ValidStep k C p C') :
    (if isOutsideReq tr p then 1 else 0) + offlineDeficit (stepPartTracker k tr p) C' ≤
      stepCost C p C' + offlineDeficit tr C := by
  unfold stepPartTracker isOutsideReq
  by_cases hp_top : p ∈ tr.top
  · simp only [hp_top, not_true_eq_false, false_and, decide_false, Bool.false_eq_true, ↓reduceIte,
      zero_add]
    exact (blocksDeficit_le_of_step_mem_top hstep hp_top 0 tr.blocks).trans (Nat.le_add_left _ _)
  · by_cases hp_bs : p ∈ blocksPages tr.blocks
    · simp only [hp_top, hp_bs, not_true_eq_false, and_false, decide_false, Bool.false_eq_true,
        ↓reduceIte, zero_add, offlineDeficit]
      exact (blocksDeficit_dropZeroQuota_le _ _ _).trans
        (blocksDeficit_promote_step hstep hp_top htr.1 hp_bs)
    · simp only [hp_top, hp_bs, not_false_eq_true, and_self, decide_true, ↓reduceIte]
      by_cases hlt : tr.top.card + lastQuota tr.blocks < k
      · simp only [hlt, ↓reduceIte]
        have hnil : tr.blocks = [] := by_contra fun hne => absurd (htr.2.2.2 hne) (by omega)
        simp only [offlineDeficit, hnil, blocksDeficit, Nat.sub_zero]
        have h2 := (card_sdiff_insert_step (U := tr.top) hstep hp_top).2
        omega
      · simp only [hlt, ↓reduceIte, offlineDeficit]
        have hdrop := blocksDeficit_dropZeroQuota_le {p} C' (tr.blocks ++ [⟨tr.top, k - 1⟩])
        have hle := blocksDeficit_append_step hstep hp_top 0 tr.blocks hp_bs
        by_cases hpC : p ∈ C
        · have h1 : 1 ≤ blocksDeficit tr.top C 0 tr.blocks :=
            le_offlineDeficit_of_mem_sdiff hpC hp_top hp_bs
          rw [stepCost_of_mem hpC]
          simp only [hpC, ↓reduceIte] at hle
          omega
        · rw [stepCost_of_notMem hpC]
          simp only [hpC, ↓reduceIte, Nat.sub_zero] at hle
          omega

private theorem outsideCount_add_deficit_le {k : ℕ} (hk : 0 < k) {tr : PartTracker α}
    {C : Finset α} {reqs : List α} {offStates : List (Finset α)}
    (htr : ValidPartTracker k tr)
    (hv : (problem α k).ValidSchedule C reqs offStates) :
    outsideCount k tr reqs + offlineDeficit (runPartTracker k tr reqs)
        ((problem α k).finalState C offStates) ≤
      (problem α k).scheduleCost C reqs offStates + offlineDeficit tr C := by
  induction hv using Problem.ValidSchedule.induction (P := problem α k) generalizing tr with
  | nil s =>
    simp only [outsideCount, runPartTracker, Problem.finalState, Problem.scheduleCost, zero_add,
      le_rfl]
  | cons C p rs C' ss hstep _ ih =>
    simp only [outsideCount, runPartTracker, Problem.finalState, Problem.scheduleCost]
    have hs := step_outsideCount_add_deficit_le htr hstep
    have hih := ih (validPartTracker_step hk htr p)
    omega

/-- **Offline deficit lower bound (`#outside ≤ OPT`).** Against any demand-paging offline schedule
from `s₀`, which may evict several pages on a miss, the number of outside requests encountered by
`stepPartTracker` never exceeds the offline schedule's fault cost. -/
theorem outsideCount_le_scheduleCost {k : ℕ} (hk : 0 < k) {s₀ : Finset α}
    (hs₀ : ValidCache k s₀) {reqs : List α} {offStates : List (Finset α)}
    (hv : (problem α k).ValidSchedule s₀ reqs offStates) :
    outsideCount k (initPartTracker s₀) reqs ≤ (problem α k).scheduleCost s₀ reqs offStates := by
  have h := outsideCount_add_deficit_le hk (validPartTracker_init hs₀) hv
  have hinit : offlineDeficit (initPartTracker s₀) s₀ = 0 := by
    simp [offlineDeficit, initPartTracker, blocksDeficit]
  rw [hinit, Nat.add_zero] at h
  omega

/-- Rational expected cost of `partitionStrategy` is at most `harmonic k * scheduleCost`. -/
theorem partExpectedCost_le_harmonic_mul_scheduleCost {k : ℕ} (hk : 0 < k) {s₀ : Finset α}
    (hs₀ : ValidCache k s₀) {reqs : List α} {offStates : List (Finset α)}
    (hv : (problem α k).ValidSchedule s₀ reqs offStates) :
    partExpectedCost k (initPartTracker s₀) reqs ≤
      harmonic k * ((problem α k).scheduleCost s₀ reqs offStates : ℚ) := by
  have h1 := partExpectedCost_le_harmonic_mul_outsideCount hk hs₀ reqs
  have h2 : (outsideCount k (initPartTracker s₀) reqs : ℚ) ≤
      ((problem α k).scheduleCost s₀ reqs offStates : ℚ) := by
    exact_mod_cast outsideCount_le_scheduleCost hk hs₀ hv
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (harmonic_nonneg k))

end Decidable

end Cslib.DataStructure.Paging
