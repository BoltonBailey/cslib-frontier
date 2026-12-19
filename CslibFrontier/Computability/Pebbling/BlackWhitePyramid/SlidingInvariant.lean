/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Pebbling.BlackWhite
public import CslibFrontier.Computability.Pebbling.BlackWhiteSliding
public import CslibFrontier.Computability.Pebbling.Pyramid
public import CslibFrontier.Computability.Pebbling.BlackWhitePyramid.Measure
import CslibFrontier.Computability.Pebbling.BlackWhitePyramid.Reduction
import CslibFrontier.Tactic.FinsetCard

/-!
# Klawe's sliding black-white pebbling invariant on pyramids

Defines Klawe's two-clause sliding invariant `KlaweInv s C` for budget `s` on the pyramid
`Π_h` (`Cslib.Pebbling.pyramid h`) and proves that every disjoint sliding run from `BWConfig.empty`
preserves it (`klaweInv_of_slideReach`), following [Klawe1985] and [Nordstrom2015Survey],
Section 4 (Definitions 4.15–4.16, Lemma 4.19).

## Main definitions

* `Cslib.Pebbling.BlackWhitePyramid.KlaweInv`: Klawe's two-clause sliding invariant on `Π_h`.

## Main results

* `Cslib.Pebbling.BlackWhitePyramid.klaweInv_of_slideReach`: every disjoint sliding run of budget
  `s` starting from `BWConfig.empty` preserves `KlaweInv s`.
-/

public section

namespace Cslib.Pebbling.BlackWhitePyramid

variable {h : ℕ}

/-- Klawe's sliding invariant for budget `s` on `Π_h`. -/
@[expose] def KlaweInv (s : ℕ) (C : BWConfig (PyramidVertex h)) : Prop :=
  (C.card < s ∨ C.white.Nonempty → klawePot C.black C.white ≤ 2 * s - 1) ∧
  (C.black.card = s ∧ C.white = ∅ →
    klawePot C.black ∅ ≤ 2 * s - 1 ∨ klaweMeasurePos C.black ≤ 2 * s - 1)

private theorem klaweInv_of_pot {s : ℕ} {B W : Finset (PyramidVertex h)}
    (hpot : klawePot B W ≤ 2 * s - 1) : KlaweInv s ⟨B, W⟩ :=
  ⟨fun _ => hpot, fun ⟨_, hW⟩ => by
    subst hW
    exact .inl hpot⟩

private theorem mem_blockedSet_of_pred_mem {B W U : Finset (PyramidVertex h)}
    (hU : B ⊆ blockedSet (U ∪ W)) {v : PyramidVertex h} (hv0 : v.level ≠ 0)
    (hpred : ∀ u, (pyramid h).Adj u v → u ∈ B ∪ W) : v ∈ blockedSet (U ∪ W) :=
  mem_blockedSet_of_forall_adj hv0 fun u hu => (Finset.mem_union.1 (hpred u hu)).elim
    (fun hb => hU hb) (fun hw => subset_blockedSet _ (Finset.mem_union_right _ hw))

private theorem klaweInv_placeBlack {s : ℕ} {B W : Finset (PyramidVertex h)}
    {v : PyramidVertex h} (hv : v ∉ B ∪ W) (hpred : ∀ u, (pyramid h).Adj u v → u ∈ B ∪ W)
    (hcardD : (⟨insert v B, W⟩ : BWConfig (PyramidVertex h)).card ≤ s)
    (hinv : KlaweInv s ⟨B, W⟩) : KlaweInv s ⟨insert v B, W⟩ := by
  have hvB : v ∉ B := fun h => hv (Finset.mem_union_left _ h)
  have hcard_lt : (⟨B, W⟩ : BWConfig (PyramidVertex h)).card < s := by
    have := Finset.card_insert_of_notMem hvB
    simp only [BWConfig.card] at hcardD ⊢
    omega
  obtain ⟨U, hUhides, hUm⟩ := klawePot_le_iff.1 (hinv.1 (.inl hcard_lt))
  by_cases hv0 : v.level = 0
  · obtain ⟨Us, hUshides, hUsm, hUssmall⟩ := klawe_pyramid_lhc hUhides
    have hUspos : klaweMeasurePos (insert v Us) ≤ 2 * s - 1 := by
      rw [klaweMeasurePos_insert_zero Us hv0]
      exact (klaweMeasurePos_le_klaweMeasure Us).trans (hUsm.trans hUm)
    have hUsins_hides : insert v B ⊆ blockedSet (insert v Us ∪ W) :=
      Finset.insert_subset
        (subset_blockedSet _ (Finset.mem_union_left _ (Finset.mem_insert_self v Us)))
        (hUshides.trans (blockedSet_mono
          (Finset.union_subset_union (Finset.subset_insert v Us) Finset.Subset.rfl)))
    by_cases hsmall : Us.card + 1 ≤ s - 1
    · exact klaweInv_of_pot (klawePot_le_iff.2 ⟨insert v Us, hUsins_hides, by
        rw [klaweMeasure_eq_max]
        have := Finset.card_insert_le v Us
        exact max_le (by omega) hUspos⟩)
    · have := two_mul_card_le_klaweMeasure Us
      have hUseqB : Us = B := hUssmall.elim id fun hlt => by
        simp only [BWConfig.card] at hcard_lt hlt
        omega
      have hW0 : W = ∅ := Finset.card_eq_zero.1 (by
        have := congrArg Finset.card hUseqB
        simp only [BWConfig.card] at hcard_lt
        omega)
      subst hW0
      refine ⟨fun h => h.elim (fun hlt => ?_) (fun hne => absurd hne (by simp)),
        fun _ => .inr (hUseqB ▸ hUspos)⟩
      have := Finset.card_insert_of_notMem hvB
      have := congrArg Finset.card hUseqB
      simp only [BWConfig.card, Finset.card_empty] at hlt
      omega
  · exact klaweInv_of_pot (klawePot_le_iff.2
      ⟨U, Finset.insert_subset (mem_blockedSet_of_pred_mem hUhides hv0 hpred) hUhides, hUm⟩)

private theorem blockedSet_union_erase {U W W' : Finset (PyramidVertex h)} {v : PyramidVertex h}
    (hsub : W.erase v ⊆ W') (hv : v ∈ blockedSet (U ∪ W')) : U ∪ W ⊆ blockedSet (U ∪ W') :=
  fun x hx => (Finset.mem_union.1 hx).elim
    (fun hxU => subset_blockedSet _ (Finset.mem_union_left _ hxU))
    fun hxW => if hxv : x = v then hxv ▸ hv
      else subset_blockedSet _ (Finset.mem_union_right _ (hsub (Finset.mem_erase.2 ⟨hxv, hxW⟩)))

private theorem klaweInv_removeWhite {s : ℕ} {B W : Finset (PyramidVertex h)}
    {v : PyramidVertex h} (hv : v ∈ W) (hpred : ∀ u, (pyramid h).Adj u v → u ∈ B ∪ W)
    (hcardC : (⟨B, W⟩ : BWConfig (PyramidVertex h)).card ≤ s)
    (hinv : KlaweInv s ⟨B, W⟩) : KlaweInv s ⟨B, W.erase v⟩ := by
  obtain ⟨U, hU, hUm⟩ := klawePot_le_iff.1 (hinv.1 (.inr ⟨v, hv⟩))
  have hcard_lt : B.card + (W.erase v).card < s := by
    have := Finset.card_erase_add_one hv
    simp only [BWConfig.card] at hcardC
    omega
  refine klaweInv_of_pot ?_
  by_cases hv0 : v.level = 0
  · have hU₁hides : B ⊆ blockedSet (insert v U ∪ W.erase v) := by
      rwa [Finset.insert_union, ← Finset.union_insert, Finset.insert_erase hv]
    have hpos₁ : klaweMeasurePos (insert v U) ≤ 2 * s - 1 := by
      rw [klaweMeasurePos_insert_zero U hv0]
      exact (klaweMeasurePos_le_klaweMeasure U).trans hUm
    have := two_mul_card_le_klaweMeasure U
    by_cases hU₁le : (insert v U).card ≤ s - 1
    · exact klawePot_le_iff.2 ⟨insert v U, hU₁hides,
        klaweMeasure_eq_max _ ▸ max_le (by omega) hpos₁⟩
    · have := Finset.card_insert_le v U
      have hlt := klawe_pyramid_move4 hU₁hides (by omega) (by omega)
      omega
  · have hv_blk : v ∈ blockedSet (U ∪ W.erase v) :=
      mem_blockedSet_of_forall_adj hv0 fun u hu =>
        mem_blockedSet_of_subset_lt (fun _ _ _ => by grind)
          (Nat.lt_of_succ_le (pyramid_adj.1 hu).1.ge)
          ((Finset.mem_union.1 (hpred u hu)).elim (fun hb => hU hb)
            fun hw => subset_blockedSet _ (Finset.mem_union_right _ hw))
    exact klawePot_le_iff.2 ⟨U,
      hU.trans (blockedSet_subset_of_subset_blockedSet
        (blockedSet_union_erase Finset.Subset.rfl hv_blk)), hUm⟩

private theorem klaweMeasurePos_slideBlack {s : ℕ} {B : Finset (PyramidVertex h)}
    {u v : PyramidVertex h} (huv : (pyramid h).Adj u v) (hu : u ∈ B)
    (hpred : ∀ w, (pyramid h).Adj w v → w ∈ B ∪ ∅)
    (hBcard : B.card = s) (hposB : klaweMeasurePos B ≤ 2 * s - 1) :
    klaweMeasurePos (insert v (B.erase u)) ≤ 2 * s - 1 := by
  have hvu : v.level = u.level + 1 := (pyramid_adj.1 huv).1
  rw [klaweMeasurePos_le_iff]
  intro w hw hw1
  by_cases hwl : w.level = v.level
  · let p₁ : PyramidVertex h := ⟨u.level, v.pos, by
      have := v.le
      omega⟩
    let p₂ : PyramidVertex h := ⟨u.level, v.pos + 1, by
      have := v.le
      omega⟩
    have hp₁B : p₁ ∈ B := by simpa using hpred p₁ (pyramid_adj.2 ⟨hvu, .inl rfl⟩)
    have hp₂B : p₂ ∈ B := by simpa using hpred p₂ (pyramid_adj.2 ⟨hvu, .inr rfl⟩)
    have h2 : 2 ≤ (atLevel B u.level).card :=
      Finset.one_lt_card.2 ⟨p₁, mem_atLevel.2 ⟨hp₁B, rfl⟩, p₂, mem_atLevel.2 ⟨hp₂B, rfl⟩,
        fun heq => by simpa [p₁, p₂] using congrArg PyramidVertex.pos heq⟩
    have hge_new : (geLevel (insert v (B.erase u)) v.level).card ≤ (geLevel B v.level).card + 1 :=
      (Finset.card_le_card (t := insert v (geLevel B v.level))
        fun _ _ => by grind).trans (Finset.card_insert_le _ _)
    rw [hwl, hvu]
    rw [hvu] at hge_new
    have hgap := card_geLevel_eq_atLevel_add_succ B u.level
    by_cases hu0 : u.level = 0
    · have := card_geLevel_le B u.level
      omega
    · have := le_klaweMeasurePos hu (by omega : 1 ≤ u.level)
      omega
  · have hwB : w ∈ B := (Finset.mem_insert.1 hw).elim
      (fun h => absurd (congrArg PyramidVertex.level h) hwl) Finset.mem_of_mem_erase
    have hge_le : (geLevel (insert v (B.erase u)) w.level).card ≤ (geLevel B w.level).card := by
      by_cases hlt : w.level ≤ u.level
      · have h1 : geLevel (insert v (B.erase u)) w.level =
            insert v ((geLevel B w.level).erase u) := by
          ext x
          grind
        finset_card [geLevel (insert v (B.erase u)) w.level, geLevel B w.level, {u}, {v},
          show u ∈ geLevel B w.level from mem_geLevel.2 ⟨hu, hlt⟩]
      · exact Finset.card_le_card fun _ _ => by grind
    have hw_le := le_klaweMeasurePos hwB hw1
    omega

private theorem klaweInv_slideBlack {s : ℕ} {B W : Finset (PyramidVertex h)}
    {u v : PyramidVertex h} (huv : (pyramid h).Adj u v) (hu : u ∈ B) (hv : v ∉ B ∪ W)
    (hpred : ∀ w, (pyramid h).Adj w v → w ∈ B ∪ W)
    (hcardC : (⟨B, W⟩ : BWConfig (PyramidVertex h)).card ≤ s) (hinv : KlaweInv s ⟨B, W⟩) :
    KlaweInv s ⟨insert v (B.erase u), W⟩ := by
  have hv_pos : v.level ≠ 0 := by
    have := (pyramid_adj.1 huv).1
    omega
  have hpot_of_pot (hpotB : klawePot B W ≤ 2 * s - 1) :
      klawePot (insert v (B.erase u)) W ≤ 2 * s - 1 := by
    obtain ⟨U, hU, hUm⟩ := klawePot_le_iff.1 hpotB
    exact klawePot_le_iff.2 ⟨U, Finset.insert_subset (mem_blockedSet_of_pred_mem hU hv_pos hpred)
      ((Finset.erase_subset u B).trans hU), hUm⟩
  by_cases hltW : (⟨B, W⟩ : BWConfig (PyramidVertex h)).card < s ∨ W.Nonempty
  · exact klaweInv_of_pot (hpot_of_pot (hinv.1 hltW))
  · push Not at hltW
    obtain ⟨hge, rfl⟩ := hltW
    have hBcard : B.card = s := by
      simp only [BWConfig.card, Finset.card_empty] at hcardC hge
      omega
    rcases hinv.2 ⟨hBcard, rfl⟩ with hpotB | hposB
    · exact klaweInv_of_pot (hpot_of_pot hpotB)
    · refine ⟨fun h => h.elim (fun hlt => ?_) (fun hne => absurd hne (by simp)),
        fun _ => .inr (klaweMeasurePos_slideBlack huv hu hpred hBcard hposB)⟩
      have hvBe : v ∉ B.erase u := fun h => hv (Finset.mem_union_left _ (Finset.mem_of_mem_erase h))
      have hB'card : (insert v (B.erase u)).card = s := by finset_card
      simp only [BWConfig.card, Finset.card_empty] at hlt
      omega

private theorem klaweInv_slideWhite {s : ℕ} {B W : Finset (PyramidVertex h)}
    {u v : PyramidVertex h} (huv : (pyramid h).Adj u v) (hv : v ∈ W)
    (hpred : ∀ w, (pyramid h).Adj w v → w ≠ u → w ∈ B ∪ W)
    (hinv : KlaweInv s ⟨B, W⟩) : KlaweInv s ⟨B, insert u (W.erase v)⟩ := by
  obtain ⟨U, hU, hUm⟩ := klawePot_le_iff.1 (hinv.1 (.inr ⟨v, hv⟩))
  have hv_blk : v ∈ blockedSet (U ∪ insert u (W.erase v)) := by
    have hv0 : v.level ≠ 0 := by
      have := (pyramid_adj.1 huv).1
      omega
    refine mem_blockedSet_of_forall_adj hv0 fun p hp => ?_
    by_cases hpu : p = u
    · exact subset_blockedSet _ (Finset.mem_union_right _ (Finset.mem_insert.2 (.inl hpu)))
    · exact mem_blockedSet_of_subset_lt (fun _ _ _ => by grind)
        (Nat.lt_of_succ_le (pyramid_adj.1 hp).1.ge)
        ((Finset.mem_union.1 (hpred p hp hpu)).elim (fun hb => hU hb)
          fun hw => subset_blockedSet _ (Finset.mem_union_right _ hw))
  exact klaweInv_of_pot (klawePot_le_iff.2 ⟨U,
    hU.trans (blockedSet_subset_of_subset_blockedSet
      (blockedSet_union_erase (Finset.subset_insert u _) hv_blk)), hUm⟩)

private theorem klaweInv_step {s : ℕ} {C D : BWConfig (PyramidVertex h)}
    (hstep : BWSlideStep (pyramid h) C D)
    (hcardC : C.card ≤ s) (hcardD : D.card ≤ s) (hinv : KlaweInv s C) : KlaweInv s D := by
  cases hstep with
  | @placeBlack B W v hv hpred => exact klaweInv_placeBlack hv hpred hcardD hinv
  | @removeBlack B W v hv =>
    refine klaweInv_of_pot ?_
    by_cases hltW : (⟨B, W⟩ : BWConfig (PyramidVertex h)).card < s ∨ W.Nonempty
    · obtain ⟨U, hU, hUm⟩ := klawePot_le_iff.1 (hinv.1 hltW)
      exact klawePot_le_iff.2 ⟨U, (Finset.erase_subset v B).trans hU, hUm⟩
    · push Not at hltW
      obtain ⟨hge, rfl⟩ := hltW
      have hBcard : B.card = s := by
        simp only [BWConfig.card, Finset.card_empty] at hcardC hge
        omega
      rcases hinv.2 ⟨hBcard, rfl⟩ with hpotB | hposB
      · obtain ⟨U, hU, hUm⟩ := klawePot_le_iff.1 hpotB
        exact klawePot_le_iff.2 ⟨U, (Finset.erase_subset v B).trans hU, hUm⟩
      · refine klawePot_le_iff.2 ⟨B.erase v, by simpa using subset_blockedSet (B.erase v), ?_⟩
        rw [klaweMeasure_eq_max]
        have := Finset.card_erase_add_one hv
        exact max_le (by omega) ((klaweMeasurePos_mono (Finset.erase_subset v B)).trans hposB)
  | @placeWhite B W v hv =>
    have hcard_lt : (⟨B, W⟩ : BWConfig (PyramidVertex h)).card < s := by
      have := Finset.card_insert_of_notMem (fun h => hv (Finset.mem_union_right _ h))
      simp only [BWConfig.card] at hcardD ⊢
      omega
    obtain ⟨U, hU, hUm⟩ := klawePot_le_iff.1 (hinv.1 (.inl hcard_lt))
    exact klaweInv_of_pot (klawePot_le_iff.2 ⟨U, hU.trans (blockedSet_mono
      (Finset.union_subset_union Finset.Subset.rfl (Finset.subset_insert v W))), hUm⟩)
  | @removeWhite B W v hv hpred => exact klaweInv_removeWhite hv hpred hcardC hinv
  | @slideBlack B W u v huv hu hv hpred => exact klaweInv_slideBlack huv hu hv hpred hcardC hinv
  | @slideWhite B W u v huv _ hv hpred => exact klaweInv_slideWhite huv hv hpred hinv

/-- Every disjoint sliding run of budget `s` starting from `BWConfig.empty` preserves
`KlaweInv s`. -/
theorem klaweInv_of_slideReach {s : ℕ} {C : BWConfig (PyramidVertex h)}
    (hreach : BWSlideReach (pyramid h) s BWConfig.empty C) : KlaweInv s C := by
  have haux : ∀ {A B : BWConfig (PyramidVertex h)},
      BWSlideReach (pyramid h) s A B → A.card ≤ s → KlaweInv s A → KlaweInv s B := by
    intro A B hAB
    induction hAB using Relation.ReflTransGen.head_induction_on with
    | refl => exact fun _ hinv => hinv
    | @head X Y hXY _ ih =>
      intro hX hinvX
      obtain ⟨hstep, _, _, hcardY⟩ := hXY
      exact ih hcardY (klaweInv_step hstep hX hcardY hinvX)
  exact haux hreach (by simp) (klaweInv_of_pot (klawePot_le_iff.2 ⟨∅, by simp, by simp⟩))

end Cslib.Pebbling.BlackWhitePyramid
