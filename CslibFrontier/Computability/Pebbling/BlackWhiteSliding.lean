/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Pebbling.BlackWhite
import CslibFrontier.Foundations.Relation.TopologicalOrder
import CslibFrontier.Tactic.FinsetCard

/-!
# Black-white pebbling with sliding and peak compression

This module formalizes the disjoint toggling non-sliding black-white pebble game (`BWTogStep`,
`BWTogReach`), the disjoint sliding black-white pebble game (`BWSlideStep`, `BWSlideReach`), the
sliding visiting-pebbling predicate (`SlidingBlackWhitePebblable`), and Nordström's
non-sliding-to-sliding peak compression ([Nordstrom2015Survey], Section 2, Definition 2.4 and
Proposition 2.5):

* **Endpoint-to-endpoint compression** (`compress_togReach_to_slideReach`, `mTr_to_slideReach`):
  on any loopless asymmetric digraph `G`, every non-sliding black-white run of budget `s + 1`
  between configurations of size at most `s` compresses to a disjoint sliding run of budget `s`
  between their deduplicated configurations. This directly compresses persistent runs
  (`PersistentBlackWhitePebblable`) for `1 ≤ s`, while collapsing instantaneous size-`(s + 1)`
  peaks.
* **Visiting-pebbling compression** (`blackWhitePebblable_to_sliding`): on any acyclic digraph `G`,
  every non-source vertex `v` (`∃ u, G.Adj u v`) admitting a non-sliding visiting pebbling of
  budget `s + 1` admits a disjoint sliding visiting pebbling of budget `s`, including when `v` is
  only visited at a size-`(s + 1)` peak.

## Main definitions

* `Cslib.Pebbling.BWConfig.dedup`: removes overlapping white pebbles already covered by black
  pebbles.
* `Cslib.Pebbling.BWTogStep`, `Cslib.Pebbling.BWTogReach`: disjoint toggling non-sliding moves and
  budget-bounded reachability.
* `Cslib.Pebbling.BWSlideStep`, `Cslib.Pebbling.BWSlideReach`: disjoint black-white moves with
  black and white sliding and budget-bounded reachability.
* `Cslib.Pebbling.SlidingBlackWhitePebblable`: sliding visiting black-white pebblability.

## Main results

* `Cslib.Pebbling.mTr_to_togReach`, `Cslib.Pebbling.BWTogReach.exists_mTr`: equivalence between
  non-sliding `blackWhitePebbleGame` runs and disjoint toggling runs of the same budget.
* `Cslib.Pebbling.compress_togReach_to_slideReach`, `Cslib.Pebbling.mTr_to_slideReach`:
  endpoint-to-endpoint non-sliding-to-sliding peak compression ([Nordstrom2015Survey],
  Proposition 2.5), eliminating all size-`(s + 1)` peaks between endpoints of size at most `s`.
* `Cslib.Pebbling.blackWhitePebblable_to_sliding`: visiting black-white pebbling compression
  ([Nordstrom2015Survey], Proposition 2.5) for non-source vertices on acyclic digraphs.

## References

* [J. Nordström, *New wine into old wineskins*][Nordstrom2015Survey], Section 2 (Definition 2.1,
  Definition 2.4, and Proposition 2.5; 25 March 2015 manuscript).
-/

public section

namespace Cslib.Pebbling

namespace BWConfig

variable {V : Type*} [DecidableEq V]

/-- Remove overlapping white pebbles that already carry a black pebble. -/
@[expose] def dedup (C : BWConfig V) : BWConfig V :=
  ⟨C.black, C.white \ C.black⟩

@[simp] theorem dedup_empty : (empty : BWConfig V).dedup = empty := by
  ext <;> simp [dedup]

theorem dedup_disjoint (C : BWConfig V) : Disjoint C.dedup.black C.dedup.white :=
  Finset.disjoint_sdiff

theorem dedup_pebbles (C : BWConfig V) : C.dedup.pebbles = C.pebbles := by
  ext x; simp only [dedup, pebbles, Finset.mem_union, Finset.mem_sdiff]; tauto

theorem dedup_card_le (C : BWConfig V) : C.dedup.card ≤ C.card :=
  Nat.add_le_add_left (Finset.card_le_card Finset.sdiff_subset) _

theorem dedup_of_disjoint {C : BWConfig V} (h : Disjoint C.black C.white) : C.dedup = C := by
  ext x
  · rfl
  · simp [dedup, h.symm.sdiff_eq_left]

end BWConfig

/-- A toggling, disjoint non-sliding black-white move. -/
inductive BWTogStep {V : Type*} [DecidableEq V] (G : Digraph V) :
    BWConfig V → BWConfig V → Prop where
  | placeBlack {B W : Finset V} {v : V} (hv : v ∉ B ∪ W)
      (hpred : ∀ u, G.Adj u v → u ∈ B ∪ W) :
      BWTogStep G ⟨B, W⟩ ⟨insert v B, W⟩
  | removeBlack {B W : Finset V} {v : V} (hv : v ∈ B) :
      BWTogStep G ⟨B, W⟩ ⟨B.erase v, W⟩
  | placeWhite {B W : Finset V} {v : V} (hv : v ∉ B ∪ W) :
      BWTogStep G ⟨B, W⟩ ⟨B, insert v W⟩
  | removeWhite {B W : Finset V} {v : V} (hv : v ∈ W)
      (hpred : ∀ u, G.Adj u v → u ∈ B ∪ W) :
      BWTogStep G ⟨B, W⟩ ⟨B, W.erase v⟩

/-- A toggling, disjoint black-white move with black and white sliding ([Nordstrom2015Survey],
Definition 2.4). -/
inductive BWSlideStep {V : Type*} [DecidableEq V] (G : Digraph V) :
    BWConfig V → BWConfig V → Prop where
  | placeBlack {B W : Finset V} {v : V} (hv : v ∉ B ∪ W)
      (hpred : ∀ u, G.Adj u v → u ∈ B ∪ W) :
      BWSlideStep G ⟨B, W⟩ ⟨insert v B, W⟩
  | removeBlack {B W : Finset V} {v : V} (hv : v ∈ B) :
      BWSlideStep G ⟨B, W⟩ ⟨B.erase v, W⟩
  | placeWhite {B W : Finset V} {v : V} (hv : v ∉ B ∪ W) :
      BWSlideStep G ⟨B, W⟩ ⟨B, insert v W⟩
  | removeWhite {B W : Finset V} {v : V} (hv : v ∈ W)
      (hpred : ∀ u, G.Adj u v → u ∈ B ∪ W) :
      BWSlideStep G ⟨B, W⟩ ⟨B, W.erase v⟩
  | slideBlack {B W : Finset V} {u v : V} (huv : G.Adj u v) (hu : u ∈ B) (hv : v ∉ B ∪ W)
      (hpred : ∀ w, G.Adj w v → w ∈ B ∪ W) :
      BWSlideStep G ⟨B, W⟩ ⟨insert v (B.erase u), W⟩
  | slideWhite {B W : Finset V} {u v : V} (huv : G.Adj u v) (hu : u ∉ B ∪ W) (hv : v ∈ W)
      (hpred : ∀ w, G.Adj w v → w ≠ u → w ∈ B ∪ W) :
      BWSlideStep G ⟨B, W⟩ ⟨B, insert u (W.erase v)⟩

variable {V : Type*} [DecidableEq V] {G : Digraph V}

theorem BWTogStep.toSlide {C D : BWConfig V} (h : BWTogStep G C D) : BWSlideStep G C D := by
  cases h with
  | placeBlack hv hpred => exact .placeBlack hv hpred
  | removeBlack hv => exact .removeBlack hv
  | placeWhite hv => exact .placeWhite hv
  | removeWhite hv hpred => exact .removeWhite hv hpred

theorem BWSlideStep.disjoint {C D : BWConfig V} (h : BWSlideStep G C D)
    (hC : Disjoint C.black C.white) : Disjoint D.black D.white := by
  cases h with
  | placeBlack hv _ =>
    exact Finset.disjoint_insert_left.2 ⟨mt (Finset.mem_union_right _) hv, hC⟩
  | removeBlack _ => exact hC.mono_left (Finset.erase_subset _ _)
  | placeWhite hv =>
    exact Finset.disjoint_insert_right.2 ⟨mt (Finset.mem_union_left _) hv, hC⟩
  | removeWhite _ _ => exact hC.mono_right (Finset.erase_subset _ _)
  | slideBlack _ _ hv _ =>
    exact Finset.disjoint_insert_left.2
      ⟨mt (Finset.mem_union_right _) hv, hC.mono_left (Finset.erase_subset _ _)⟩
  | slideWhite _ hu _ _ =>
    exact Finset.disjoint_insert_right.2
      ⟨mt (Finset.mem_union_left _) hu, hC.mono_right (Finset.erase_subset _ _)⟩

theorem BWTogStep.disjoint {C D : BWConfig V} (h : BWTogStep G C D)
    (hC : Disjoint C.black C.white) : Disjoint D.black D.white :=
  h.toSlide.disjoint hC

theorem BWTogStep.card_step {C D : BWConfig V} (h : BWTogStep G C D) :
    D.card = C.card + 1 ∨ C.card = D.card + 1 := by
  cases h with
  | @placeBlack B W v hv _ =>
    have := Finset.card_insert_of_notMem (mt (Finset.mem_union_left W) hv)
    exact .inl (by simp only [BWConfig.card]; omega)
  | @removeBlack B W v hv =>
    have := Finset.card_erase_add_one hv
    exact .inr (by simp only [BWConfig.card]; omega)
  | @placeWhite B W v hv =>
    have := Finset.card_insert_of_notMem (mt (Finset.mem_union_right B) hv)
    exact .inl (by simp only [BWConfig.card]; omega)
  | @removeWhite B W v hv _ =>
    have := Finset.card_erase_add_one hv
    exact .inr (by simp only [BWConfig.card]; omega)

/-- Reachability by disjoint toggling non-sliding moves with budget `s`. -/
@[expose] def BWTogReach (G : Digraph V) (s : ℕ) : BWConfig V → BWConfig V → Prop :=
  Relation.ReflTransGen fun C D =>
    BWTogStep G C D ∧ Disjoint C.black C.white ∧ Disjoint D.black D.white ∧ D.card ≤ s

/-- Reachability by disjoint sliding moves with budget `s`. -/
@[expose] def BWSlideReach (G : Digraph V) (s : ℕ) : BWConfig V → BWConfig V → Prop :=
  Relation.ReflTransGen fun C D =>
    BWSlideStep G C D ∧ Disjoint C.black C.white ∧ Disjoint D.black D.white ∧ D.card ≤ s

/-- A single disjoint toggling move reaches its target within budget `s`. -/
theorem BWTogReach.of_step {s : ℕ} {C D : BWConfig V} (h : BWTogStep G C D)
    (hC : Disjoint C.black C.white) (hD : D.card ≤ s) : BWTogReach G s C D :=
  .single ⟨h, hC, h.disjoint hC, hD⟩

/-- Compose two disjoint toggling moves, propagating disjointness automatically. -/
theorem BWTogReach.two_step {s : ℕ} {C M D : BWConfig V}
    (h1 : BWTogStep G C M) (h2 : BWTogStep G M D)
    (hC : Disjoint C.black C.white) (hM : M.card ≤ s) (hD : D.card ≤ s) : BWTogReach G s C D :=
  .trans (BWTogReach.of_step h1 hC hM) (BWTogReach.of_step h2 (h1.disjoint hC) hD)

/-- A single disjoint sliding move reaches its target within budget `s`. -/
theorem BWSlideReach.of_step {s : ℕ} {C D : BWConfig V} (h : BWSlideStep G C D)
    (hC : Disjoint C.black C.white) (hD : D.card ≤ s) : BWSlideReach G s C D :=
  .single ⟨h, hC, h.disjoint hC, hD⟩

/-- Compose two disjoint sliding moves, propagating disjointness automatically. -/
theorem BWSlideReach.two_step {s : ℕ} {C M D : BWConfig V}
    (h1 : BWSlideStep G C M) (h2 : BWSlideStep G M D)
    (hC : Disjoint C.black C.white) (hM : M.card ≤ s) (hD : D.card ≤ s) :
    BWSlideReach G s C D :=
  .trans (BWSlideReach.of_step h1 hC hM) (BWSlideReach.of_step h2 (h1.disjoint hC) hD)

/-- Compose three disjoint sliding moves, propagating disjointness automatically. -/
theorem BWSlideReach.three_step {s : ℕ} {C M₁ M₂ D : BWConfig V}
    (h1 : BWSlideStep G C M₁) (h2 : BWSlideStep G M₁ M₂) (h3 : BWSlideStep G M₂ D)
    (hC : Disjoint C.black C.white) (hM₁ : M₁.card ≤ s) (hM₂ : M₂.card ≤ s) (hD : D.card ≤ s) :
    BWSlideReach G s C D :=
  .trans (BWSlideReach.of_step h1 hC hM₁) (BWSlideReach.two_step h2 h3 (h1.disjoint hC) hM₂ hD)

/-- Every disjoint toggling run embeds into a standard `blackWhitePebbleGame` run of the same
budget. -/
theorem BWTogReach.exists_mTr {s : ℕ} {A B : BWConfig V} (hAB : BWTogReach G s A B) :
    ∃ ms, (blackWhitePebbleGame G s).MTr A ms B := by
  induction hAB with
  | refl => exact ⟨[], .refl⟩
  | @tail X Y _ hXY ih =>
    obtain ⟨ms, hms⟩ := ih
    obtain ⟨hstep, _, _, hcardY⟩ := hXY
    have htr : ∃ m, (blackWhitePebbleGame G s).Tr X m Y := by
      cases hstep with
      | @placeBlack _ _ v _ hp => exact ⟨.placeBlack v, .placeBlack hp, hcardY⟩
      | @removeBlack _ _ v _ => exact ⟨.removeBlack v, .removeBlack, hcardY⟩
      | @placeWhite _ _ v _ => exact ⟨.placeWhite v, .placeWhite, hcardY⟩
      | @removeWhite _ _ v _ hp => exact ⟨.removeWhite v, .removeWhite hp, hcardY⟩
    obtain ⟨m, hm⟩ := htr
    exact ⟨ms ++ [m], LTS.MTr.stepR _ hms hm⟩

/-- Deduplicating every configuration in a non-sliding run yields a disjoint toggling run of the
same budget. -/
theorem mTr_to_togReach (hG : ∀ v, ¬ G.Adj v v) {s : ℕ} {C D : BWConfig V} {ms : List (BWMove V)}
    (h : (blackWhitePebbleGame G s).MTr C ms D) (hC : C.card ≤ s) :
    BWTogReach G s C.dedup D.dedup := by
  induction h with
  | refl => exact .refl
  | @stepL C₁ m C₂ ms C₃ htr _ ih =>
    have hdisj₁ : Disjoint C₁.dedup.black C₁.dedup.white := C₁.dedup_disjoint
    have hcard₂ : C₂.dedup.card ≤ s := C₂.dedup_card_le.trans htr.2
    have hstep : BWTogReach G s C₁.dedup C₂.dedup := by
      cases htr.1 with
      | @placeBlack v hpred =>
        have hpred' : ∀ u, G.Adj u v → u ∈ C₁.dedup.black ∪ C₁.dedup.white := fun u hu =>
          (congrArg (u ∈ ·) C₁.dedup_pebbles.symm).mp (hpred u hu)
        by_cases hvb : v ∈ C₁.black
        · rw [Finset.insert_eq_of_mem hvb]
          exact .refl
        · by_cases hvw : v ∈ C₁.white
          · let M : BWConfig V := ⟨C₁.black, (C₁.white \ C₁.black).erase v⟩
            have h1 : BWTogStep G C₁.dedup M := .removeWhite (Finset.mem_sdiff.2 ⟨hvw, hvb⟩) hpred'
            have hMcard : M.card ≤ s :=
              (Nat.add_le_add_left (Finset.card_le_card (Finset.erase_subset _ _)) _).trans
                (C₁.dedup_card_le.trans hC)
            have h2_eq : (⟨insert v M.black, M.white⟩ : BWConfig V) =
                (⟨insert v C₁.black, C₁.white⟩ : BWConfig V).dedup :=
              BWConfig.ext rfl (Finset.sdiff_insert _ _ _).symm
            refine .two_step h1 (h2_eq ▸ .placeBlack (by simp [hvb]) fun u hu => ?_) hdisj₁
              hMcard hcard₂
            have hne : u ≠ v := fun heq => hG u (heq ▸ hu)
            rcases Finset.mem_union.1 (hpred' u hu) with hmem | hmem
            · exact Finset.mem_union_left _ hmem
            · exact Finset.mem_union_right _ (Finset.mem_erase.2 ⟨hne, hmem⟩)
          · have heq : (⟨insert v C₁.black, C₁.white \ C₁.black⟩ : BWConfig V) =
                (⟨insert v C₁.black, C₁.white⟩ : BWConfig V).dedup := by
              refine BWConfig.ext rfl ?_
              rw [BWConfig.dedup, Finset.sdiff_insert,
                Finset.erase_eq_of_notMem fun h => hvw (Finset.mem_sdiff.1 h).1]
            exact .of_step (heq ▸ .placeBlack (by simp [hvb, hvw]) hpred') hdisj₁ hcard₂
      | @removeBlack v =>
        by_cases hvb : v ∈ C₁.black
        · by_cases hvw : v ∈ C₁.white
          · let M : BWConfig V := ⟨C₁.black.erase v, C₁.white \ C₁.black⟩
            have hMcard : M.card ≤ s :=
              (Nat.add_le_add_right (Finset.card_le_card (Finset.erase_subset _ _)) _).trans
                (C₁.dedup_card_le.trans hC)
            have h2_eq : (⟨M.black, insert v M.white⟩ : BWConfig V) =
                (⟨C₁.black.erase v, C₁.white⟩ : BWConfig V).dedup := by
              refine BWConfig.ext rfl (Finset.ext fun x => ?_)
              simp only [M, BWConfig.dedup, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_erase]
              by_cases hxv : x = v <;> simp_all
            exact .two_step (.removeBlack hvb) (h2_eq ▸ .placeWhite (by simp [hvb]))
              hdisj₁ hMcard hcard₂
          · have heq : (⟨C₁.black.erase v, C₁.white \ C₁.black⟩ : BWConfig V) =
                (⟨C₁.black.erase v, C₁.white⟩ : BWConfig V).dedup := by
              refine BWConfig.ext rfl (Finset.ext fun x => ?_)
              simp only [BWConfig.dedup, Finset.mem_sdiff, Finset.mem_erase]
              by_cases hxv : x = v <;> simp_all
            exact .of_step (heq ▸ .removeBlack hvb) hdisj₁ hcard₂
        · rw [Finset.erase_eq_of_notMem hvb]
          exact .refl
      | @placeWhite v =>
        by_cases hv : v ∈ C₁.black ∪ C₁.white
        · have heq : (⟨C₁.black, insert v C₁.white⟩ : BWConfig V).dedup = C₁.dedup := by
            refine BWConfig.ext rfl (Finset.ext fun x => ?_)
            simp only [BWConfig.dedup, Finset.mem_sdiff, Finset.mem_insert]
            rcases Finset.mem_union.1 hv with hvb | hvw <;> by_cases hxv : x = v <;> simp_all
          rw [heq]
          exact .refl
        · have hvb : v ∉ C₁.black := fun h => hv (Finset.mem_union_left _ h)
          have hvw : v ∉ C₁.white := fun h => hv (Finset.mem_union_right _ h)
          have heq : (⟨C₁.black, insert v (C₁.white \ C₁.black)⟩ : BWConfig V) =
              (⟨C₁.black, insert v C₁.white⟩ : BWConfig V).dedup :=
            BWConfig.ext rfl (Finset.insert_sdiff_of_notMem C₁.white hvb).symm
          exact .of_step (heq ▸ .placeWhite (by simp [hvb, hvw])) hdisj₁ hcard₂
      | @removeWhite v hpred =>
        by_cases hvW : v ∈ C₁.white \ C₁.black
        · have heq : (⟨C₁.black, (C₁.white \ C₁.black).erase v⟩ : BWConfig V) =
              (⟨C₁.black, C₁.white.erase v⟩ : BWConfig V).dedup := by
            refine BWConfig.ext rfl (Finset.ext fun x => ?_)
            simp only [BWConfig.dedup, Finset.mem_erase, Finset.mem_sdiff]
            tauto
          have hpred' : ∀ u, G.Adj u v → u ∈ C₁.dedup.black ∪ C₁.dedup.white := fun u hu =>
            (congrArg (u ∈ ·) C₁.dedup_pebbles.symm).mp (hpred u hu)
          exact .of_step (heq ▸ .removeWhite hvW hpred') hdisj₁ hcard₂
        · have heq : (⟨C₁.black, C₁.white.erase v⟩ : BWConfig V).dedup = C₁.dedup := by
            refine BWConfig.ext rfl (Finset.ext fun x => ?_)
            simp only [BWConfig.dedup, Finset.mem_sdiff, Finset.mem_erase] at hvW ⊢
            by_cases hxv : x = v <;> simp_all
          rw [heq]
          exact .refl
    exact .trans hstep (ih htr.2)

private theorem card_erase_black_le (B W : Finset V) (v : V) :
    (⟨B.erase v, W⟩ : BWConfig V).card ≤ (⟨B, W⟩ : BWConfig V).card :=
  Nat.add_le_add_right (Finset.card_le_card (Finset.erase_subset v B)) _

private theorem card_erase_white_le (B W : Finset V) (v : V) :
    (⟨B, W.erase v⟩ : BWConfig V).card ≤ (⟨B, W⟩ : BWConfig V).card :=
  Nat.add_le_add_left (Finset.card_le_card (Finset.erase_subset v W)) _

private theorem card_insert_black_erase_white_eq {B W : Finset V} {v w : V}
    (hv : v ∉ B) (hw : w ∈ W) :
    (⟨insert v B, W.erase w⟩ : BWConfig V).card = (⟨B, W⟩ : BWConfig V).card := by
  simp only [BWConfig.card]
  finset_card

private theorem card_insert_white_erase_white_eq {B W : Finset V} {v w : V}
    (hv : v ∉ W) (hw : w ∈ W) :
    (⟨B, insert v (W.erase w)⟩ : BWConfig V).card = (⟨B, W⟩ : BWConfig V).card := by
  simp only [BWConfig.card]
  have hv' : v ∉ W.erase w := fun h => hv (Finset.mem_of_mem_erase h)
  finset_card

/-- Peak compression when `placeBlack v` is followed by `removeWhite w`. -/
private theorem compress_peak_placeBlack_removeWhite
    (hG : ∀ v, ¬ G.Adj v v) (hAsymm : ∀ u v, G.Adj u v → ¬ G.Adj v u)
    {s : ℕ} {B W : Finset V} {v w : V}
    (hv : v ∉ B ∪ W) (hpred : ∀ u, G.Adj u v → u ∈ B ∪ W)
    (hw : w ∈ W) (hpredw : ∀ u, G.Adj u w → u ∈ insert v B ∪ W)
    (hdisjC : Disjoint B W) (hcardC : (⟨B, W⟩ : BWConfig V).card = s)
    (hcardC'' : (⟨insert v B, W.erase w⟩ : BWConfig V).card ≤ s) :
    BWSlideReach G s ⟨B, W⟩ ⟨insert v B, W.erase w⟩ := by
  have hvB : v ∉ B := fun h => hv (Finset.mem_union_left _ h)
  have hvW : v ∉ W := fun h => hv (Finset.mem_union_right _ h)
  have hwv : w ≠ v := fun heq => hvW (heq ▸ hw)
  have hwB : w ∉ B := Finset.disjoint_right.1 hdisjC hw
  have hpredw_of_ne : ∀ u, G.Adj u w → u ≠ v → u ∈ B ∪ W := fun u hu huv => by
    rcases Finset.mem_union.1 (hpredw u hu) with hmem | hmem
    · exact Finset.mem_union_left _ ((Finset.mem_insert.1 hmem).resolve_left huv)
    · exact Finset.mem_union_right _ hmem
  by_cases hadj1 : G.Adj w v
  · -- `removeWhite w` → `placeBlack w` → `slideBlack w v`
    have hpredw' : ∀ u, G.Adj u w → u ∈ B ∪ W :=
      fun u hu => hpredw_of_ne u hu fun heq => hAsymm w v hadj1 (heq ▸ hu)
    have hs1 : BWSlideStep G ⟨B, W⟩ ⟨B, W.erase w⟩ := .removeWhite hw hpredw'
    have hs2 : BWSlideStep G ⟨B, W.erase w⟩ ⟨insert w B, W.erase w⟩ := by
      refine .placeBlack (by simp [hwB]) fun u hu => ?_
      have huw : u ≠ w := fun heq => hG u (heq ▸ hu)
      rcases Finset.mem_union.1 (hpredw' u hu) with hmem | hmem
      · exact Finset.mem_union_left _ hmem
      · exact Finset.mem_union_right _ (Finset.mem_erase.2 ⟨huw, hmem⟩)
    have hs3_eq : (⟨insert v ((insert w B).erase w), W.erase w⟩ : BWConfig V) =
        ⟨insert v B, W.erase w⟩ := by ext <;> simp [Finset.erase_insert hwB]
    have hs3 : BWSlideStep G ⟨insert w B, W.erase w⟩ ⟨insert v B, W.erase w⟩ := by
      rw [← hs3_eq]
      refine .slideBlack hadj1 (Finset.mem_insert_self w B) (by simp [hvB, hvW, Ne.symm hwv])
        fun u hu => ?_
      rcases Finset.mem_union.1 (hpred u hu) with hmem | hmem
      · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem hmem)
      · by_cases huw : u = w
        · exact Finset.mem_union_left _ (huw ▸ Finset.mem_insert_self w B)
        · exact Finset.mem_union_right _ (Finset.mem_erase.2 ⟨huw, hmem⟩)
    exact .three_step hs1 hs2 hs3 hdisjC ((card_erase_white_le B W w).trans_eq hcardC)
      ((card_insert_black_erase_white_eq hwB hw).trans hcardC).le hcardC''
  · have hpredv' : ∀ u, G.Adj u v → u ∈ B ∪ W.erase w := fun u hu => by
      have huw : u ≠ w := fun heq => hadj1 (heq ▸ hu)
      rcases Finset.mem_union.1 (hpred u hu) with hmem | hmem
      · exact Finset.mem_union_left _ hmem
      · exact Finset.mem_union_right _ (Finset.mem_erase.2 ⟨huw, hmem⟩)
    by_cases hadj2 : G.Adj v w
    · -- `slideWhite v w` → `removeWhite v` → `placeBlack v`
      have hs1 : BWSlideStep G ⟨B, W⟩ ⟨B, insert v (W.erase w)⟩ :=
        .slideWhite hadj2 hv hw hpredw_of_ne
      have hs2_eq : (⟨B, (insert v (W.erase w)).erase v⟩ : BWConfig V) = ⟨B, W.erase w⟩ := by
        have hvWe : v ∉ W.erase w := fun h => hvW (Finset.mem_of_mem_erase h)
        ext <;> simp [Finset.erase_insert hvWe]
      have hs2 : BWSlideStep G ⟨B, insert v (W.erase w)⟩ ⟨B, W.erase w⟩ := by
        rw [← hs2_eq]
        refine .removeWhite (Finset.mem_insert_self v _) fun u hu => ?_
        rcases Finset.mem_union.1 (hpredv' u hu) with hmem | hmem
        · exact Finset.mem_union_left _ hmem
        · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem hmem)
      exact .three_step hs1 hs2 (.placeBlack (by simp [hvB, hvW]) hpredv') hdisjC
        ((card_insert_white_erase_white_eq hvW hw).trans hcardC).le
        ((card_erase_white_le B W w).trans_eq hcardC) hcardC''
    · -- Neither `G.Adj w v` nor `G.Adj v w`: swap `removeWhite w` and `placeBlack v`.
      have hs1 : BWSlideStep G ⟨B, W⟩ ⟨B, W.erase w⟩ :=
        .removeWhite hw fun u hu => hpredw_of_ne u hu fun heq => hadj2 (heq ▸ hu)
      exact .two_step hs1 (.placeBlack (by simp [hvB, hvW]) hpredv') hdisjC
        ((card_erase_white_le B W w).trans_eq hcardC) hcardC''

/-- A single peak `C → C' → C''` reaching cardinality `s + 1` in the middle compresses to a
disjoint sliding sequence of budget `s` (on any loopless asymmetric digraph). -/
private theorem compress_peak
    (hG : ∀ v, ¬ G.Adj v v) (hAsymm : ∀ u v, G.Adj u v → ¬ G.Adj v u)
    {s : ℕ} {C C' C'' : BWConfig V}
    (h1 : BWTogStep G C C') (h2 : BWTogStep G C' C'')
    (hdisjC : Disjoint C.black C.white)
    (hcardC : C.card = s) (hcardC' : C'.card = s + 1) (hcardC'' : C''.card ≤ s) :
    BWSlideReach G s C C'' := by
  cases h1 with
  | @placeBlack B W v hv hpred =>
    have hvB : v ∉ B := fun h => hv (Finset.mem_union_left _ h)
    generalize hD : (⟨insert v B, W⟩ : BWConfig V) = C1 at h2 hcardC'
    cases h2 with
    | @placeBlack B1 W1 w hw _ =>
      have := Finset.card_insert_of_notMem (mt (Finset.mem_union_left W1) hw)
      simp only [BWConfig.card] at hcardC' hcardC''; omega
    | @placeWhite B1 W1 w hw =>
      have := Finset.card_insert_of_notMem (mt (Finset.mem_union_right B1) hw)
      simp only [BWConfig.card] at hcardC' hcardC''; omega
    | @removeBlack B1 W1 w hw =>
      rcases BWConfig.mk.inj hD with ⟨rfl, rfl⟩
      by_cases hwv : w = v
      · subst hwv
        have heq : (⟨(insert w B).erase w, W⟩ : BWConfig V) = ⟨B, W⟩ := by
          ext <;> simp [Finset.erase_insert hvB]
        rw [heq]; exact .refl
      · have hwB : w ∈ B := (Finset.mem_insert.1 hw).resolve_left hwv
        have hswap : (insert v B).erase w = insert v (B.erase w) :=
          Finset.erase_insert_of_ne (Ne.symm hwv)
        rw [hswap]
        by_cases hadj : G.Adj w v
        · exact .of_step (.slideBlack hadj hwB hv hpred) hdisjC (by rwa [← hswap])
        · refine .two_step (.removeBlack hwB) (.placeBlack (fun h => hv ?_) fun u hu => ?_)
            hdisjC ((card_erase_black_le B W w).trans_eq hcardC) (by rwa [← hswap])
          · rcases Finset.mem_union.1 h with hmem | hmem
            · exact Finset.mem_union_left _ (Finset.mem_of_mem_erase hmem)
            · exact Finset.mem_union_right _ hmem
          · have huw : u ≠ w := fun heq => hadj (heq ▸ hu)
            rcases Finset.mem_union.1 (hpred u hu) with hmem | hmem
            · exact Finset.mem_union_left _ (Finset.mem_erase.2 ⟨huw, hmem⟩)
            · exact Finset.mem_union_right _ hmem
    | @removeWhite B1 W1 w hw hpredw =>
      rcases BWConfig.mk.inj hD with ⟨rfl, rfl⟩
      exact compress_peak_placeBlack_removeWhite hG hAsymm hv hpred hw hpredw hdisjC hcardC hcardC''
  | @removeBlack B W v hv =>
    have := Finset.card_erase_add_one hv
    simp only [BWConfig.card] at hcardC hcardC'; omega
  | @removeWhite B W v hv _ =>
    have := Finset.card_erase_add_one hv
    simp only [BWConfig.card] at hcardC hcardC'; omega
  | @placeWhite B W v hv =>
    have hvB : v ∉ B := fun h => hv (Finset.mem_union_left _ h)
    have hvW : v ∉ W := fun h => hv (Finset.mem_union_right _ h)
    generalize hD : (⟨B, insert v W⟩ : BWConfig V) = C1 at h2 hcardC'
    cases h2 with
    | @placeBlack B1 W1 w hw _ =>
      have := Finset.card_insert_of_notMem (mt (Finset.mem_union_left W1) hw)
      simp only [BWConfig.card] at hcardC' hcardC''; omega
    | @placeWhite B1 W1 w hw =>
      have := Finset.card_insert_of_notMem (mt (Finset.mem_union_right B1) hw)
      simp only [BWConfig.card] at hcardC' hcardC''; omega
    | @removeBlack B1 W1 w hw =>
      rcases BWConfig.mk.inj hD with ⟨rfl, rfl⟩
      refine .two_step (.removeBlack hw) (.placeWhite fun h => hv ?_) hdisjC
        ((card_erase_black_le B W w).trans_eq hcardC) hcardC''
      rcases Finset.mem_union.1 h with hmem | hmem
      · exact Finset.mem_union_left _ (Finset.mem_of_mem_erase hmem)
      · exact Finset.mem_union_right _ hmem
    | @removeWhite B1 W1 w hw hpredw =>
      rcases BWConfig.mk.inj hD with ⟨rfl, rfl⟩
      by_cases hwv : w = v
      · subst hwv
        have heq : (⟨B, (insert w W).erase w⟩ : BWConfig V) = ⟨B, W⟩ := by
          ext <;> simp [Finset.erase_insert hvW]
        rw [heq]; exact .refl
      · have hwW : w ∈ W := (Finset.mem_insert.1 hw).resolve_left hwv
        have hswap : (insert v W).erase w = insert v (W.erase w) :=
          Finset.erase_insert_of_ne (Ne.symm hwv)
        rw [hswap]
        have hpredw_of_ne : ∀ u, G.Adj u w → u ≠ v → u ∈ B ∪ W := fun u hu huv => by
          rcases Finset.mem_union.1 (hpredw u hu) with hmem | hmem
          · exact Finset.mem_union_left _ hmem
          · exact Finset.mem_union_right _ ((Finset.mem_insert.1 hmem).resolve_left huv)
        by_cases hadj : G.Adj v w
        · exact .of_step (.slideWhite hadj hv hwW hpredw_of_ne) hdisjC (by rwa [← hswap])
        · refine .two_step (.removeWhite hwW fun u hu =>
              hpredw_of_ne u hu fun heq => hadj (heq ▸ hu))
            (.placeWhite (by simp [hvB, hvW])) hdisjC
            ((card_erase_white_le B W w).trans_eq hcardC) (by rwa [← hswap])

/-- Endpoint-to-endpoint peak compression ([Nordstrom2015Survey], Proposition 2.5): every disjoint
toggling run of budget `s + 1` whose start and end configurations have size at most `s` compresses
to a disjoint sliding run of budget `s` between the same endpoints (collapsing instantaneous
size-`(s + 1)` peaks). For visiting runs whose target may be pebbled only at a peak, see
`blackWhitePebblable_to_sliding`. -/
theorem compress_togReach_to_slideReach
    (hG : ∀ v, ¬ G.Adj v v) (hAsymm : ∀ u v, G.Adj u v → ¬ G.Adj v u)
    {s : ℕ} {C D : BWConfig V} (h : BWTogReach G (s + 1) C D)
    (hC : C.card ≤ s) (hD : D.card ≤ s) : BWSlideReach G s C D := by
  have hgen :
      ∀ {A B : BWConfig V}, BWTogReach G (s + 1) A B → B.card ≤ s →
        (A.card ≤ s → BWSlideReach G s A B) ∧
        (∀ P, BWTogStep G P A → Disjoint P.black P.white → P.card = s → A.card = s + 1 →
          BWSlideReach G s P B) := by
    intro A B hAB hB
    induction hAB using Relation.ReflTransGen.head_induction_on with
    | refl =>
      exact ⟨fun _ => .refl, fun _ _ _ _ hA => by omega⟩
    | @head X Y hXY hYB ih =>
      obtain ⟨ih_le, ih_peak⟩ := ih
      obtain ⟨hstepXY, hdisjX, hdisjY, hcardY⟩ := hXY
      constructor
      · intro hX
        by_cases hYle : Y.card ≤ s
        · exact .trans (BWSlideReach.of_step hstepXY.toSlide hdisjX hYle) (ih_le hYle)
        · exact ih_peak X hstepXY hdisjX (by rcases hstepXY.card_step with h | h <;> omega)
            (by omega)
      · intro P hPX hdisjP hPeq hXeq
        have hYle : Y.card ≤ s := by rcases hstepXY.card_step with h | h <;> omega
        exact .trans (compress_peak hG hAsymm hPX hstepXY hdisjP hPeq hXeq hYle) (ih_le hYle)
  exact (hgen h hD).1 hC

/-- Endpoint-to-endpoint non-sliding to sliding compression ([Nordstrom2015Survey],
Proposition 2.5): any non-sliding run of budget `s + 1` between configurations of size at most `s`
compresses to a disjoint sliding run of budget `s` between their deduplicated configurations. This
directly compresses persistent runs (`PersistentBlackWhitePebblable`) for `1 ≤ s`, while collapsing
instantaneous size-`(s + 1)` peaks; for visiting runs, see `blackWhitePebblable_to_sliding`. -/
theorem mTr_to_slideReach
    (hG : ∀ v, ¬ G.Adj v v) (hAsymm : ∀ u v, G.Adj u v → ¬ G.Adj v u)
    {s : ℕ} {C D : BWConfig V} {ms : List (BWMove V)}
    (h : (blackWhitePebbleGame G (s + 1)).MTr C ms D) (hC : C.card ≤ s) (hD : D.card ≤ s) :
    BWSlideReach G s C.dedup D.dedup :=
  compress_togReach_to_slideReach hG hAsymm
    (mTr_to_togReach hG h (hC.trans (Nat.le_succ s)))
    (C.dedup_card_le.trans hC) (D.dedup_card_le.trans hD)

/-! ## Visiting black-white pebbling with sliding -/

/-- `v` can be black-white pebbled with sliding using at most `s` pebbles (visiting convention):
some disjoint sliding run from the empty configuration back to the empty configuration visits a
configuration pebbling `v` ([Nordstrom2015Survey], Definition 2.4). -/
@[expose] def SlidingBlackWhitePebblable (G : Digraph V) (s : ℕ) (v : V) : Prop :=
  ∃ C : BWConfig V,
    BWSlideReach G s .empty C ∧ v ∈ C.pebbles ∧ BWSlideReach G s C .empty

/-- Any sliding visiting black-white pebbling uses at least one pebble. -/
theorem SlidingBlackWhitePebblable.one_le {s : ℕ} {v : V}
    (h : SlidingBlackWhitePebblable G s v) : 1 ≤ s := by
  obtain ⟨C, h₁, hv, _⟩ := h
  have hpos : 1 ≤ C.card := (Finset.one_le_card.2 ⟨v, hv⟩).trans C.card_pebbles_le
  rcases Relation.ReflTransGen.cases_tail h₁ with rfl | ⟨_, _, _, _, _, hC⟩
  · simp at hv
  · exact hpos.trans hC

private theorem BWTogReach.reverse (hG : ∀ x, ¬ G.Adj x x) {s : ℕ} {C D : BWConfig V}
    (h : BWTogReach G s C D) (hC : C.card ≤ s)
    (hdisjC : Disjoint C.black C.white) (hdisjD : Disjoint D.black D.white) :
    BWTogReach G s D.swap C.swap := by
  obtain ⟨ms, hms⟩ := h.exists_mTr
  obtain ⟨ms', hms'⟩ := exists_blackWhitePebbleGame_mTr_reverse hG hms hC
  have hD : D.card ≤ s := card_le_of_blackWhitePebbleGame_mTr hms hC
  have ht := mTr_to_togReach hG hms' (by simpa using hD)
  rwa [BWConfig.dedup_of_disjoint hdisjD.symm, BWConfig.dedup_of_disjoint hdisjC.symm] at ht

private theorem BWSlideReach.erase_black_subset {s : ℕ} {B B' W : Finset V}
    (hsub : B' ⊆ B) (hdisj : Disjoint B W) (hcard : (⟨B, W⟩ : BWConfig V).card ≤ s) :
    BWSlideReach G s ⟨B, W⟩ ⟨B', W⟩ := by
  induction h : B \ B' using Finset.induction generalizing B with
  | empty =>
    rw [Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.1 h) hsub]
    exact .refl
  | @insert a t hat ih =>
    have ha : a ∈ B \ B' := h ▸ Finset.mem_insert_self a t
    have hcard' : (⟨B.erase a, W⟩ : BWConfig V).card ≤ s := (card_erase_black_le B W a).trans hcard
    refine .trans (BWSlideReach.of_step (.removeBlack (Finset.mem_sdiff.1 ha).1) hdisj hcard')
      (ih (Finset.subset_erase.2 ⟨hsub, (Finset.mem_sdiff.1 ha).2⟩)
        (hdisj.mono_left (Finset.erase_subset a B)) hcard' ?_)
    ext x
    have hx := Finset.ext_iff.1 h x
    simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert] at hx ⊢
    by_cases hxa : x = a <;> simp_all

private theorem togStep_add_visit {P D : BWConfig V} {v : V}
    (h : BWTogStep G P D) (hvP : v ∉ P.pebbles) (hvD : v ∈ D.pebbles) :
    (D = ⟨insert v P.black, P.white⟩ ∧ ∀ u, G.Adj u v → u ∈ P.pebbles) ∨
      D = ⟨P.black, insert v P.white⟩ := by
  cases h with
  | @placeBlack B W x _ hpred =>
    have hxv : x = v := by
      simp only [BWConfig.pebbles, Finset.mem_union, Finset.mem_insert] at hvP hvD; tauto
    exact .inl ⟨hxv ▸ rfl, hxv ▸ hpred⟩
  | @placeWhite B W x _ =>
    have hxv : x = v := by
      simp only [BWConfig.pebbles, Finset.mem_union, Finset.mem_insert] at hvP hvD; tauto
    exact .inr (hxv ▸ rfl)
  | removeBlack _ | removeWhite _ _ =>
    simp only [BWConfig.pebbles, Finset.mem_union, Finset.mem_erase] at hvP hvD; tauto

private theorem togStep_sub_visit {D Q : BWConfig V} {v : V}
    (h : BWTogStep G D Q) (hvD : v ∈ D.pebbles) (hvQ : v ∉ Q.pebbles) :
    (Q = ⟨D.black.erase v, D.white⟩ ∧ v ∈ D.black) ∨
      (Q = ⟨D.black, D.white.erase v⟩ ∧ v ∈ D.white ∧ ∀ u, G.Adj u v → u ∈ D.pebbles) := by
  cases h with
  | @removeBlack B W x hx =>
    have hxv : x = v := by
      simp only [BWConfig.pebbles, Finset.mem_union, Finset.mem_erase] at hvD hvQ; tauto
    exact .inl ⟨hxv ▸ rfl, hxv ▸ hx⟩
  | @removeWhite B W x hx hpred =>
    have hxv : x = v := by
      simp only [BWConfig.pebbles, Finset.mem_union, Finset.mem_erase] at hvD hvQ; tauto
    exact .inr ⟨hxv ▸ rfl, hxv ▸ hx, hxv ▸ hpred⟩
  | placeBlack _ _ | placeWhite _ =>
    simp only [BWConfig.pebbles, Finset.mem_union, Finset.mem_insert] at hvD hvQ; tauto

private theorem togReach_to_slideVisit_of_black
    (hG : ∀ x, ¬ G.Adj x x) (hAsymm : ∀ x y, G.Adj x y → ¬ G.Adj y x)
    {s : ℕ} {B W : Finset V} {v b : V}
    (htP : BWTogReach G (s + 1) .empty ⟨B, W⟩) (htQ : BWTogReach G (s + 1) ⟨B, W⟩ .empty)
    (hdisj : Disjoint B W) (hcard : (⟨B, W⟩ : BWConfig V).card = s)
    (hv : v ∉ B ∪ W) (hpred : ∀ u, G.Adj u v → u ∈ B ∪ W) (hb : b ∈ B)
    (hno_anc : ∀ y ∈ W, ¬ Relation.ReflTransGen G.Adj b y) :
    SlidingBlackWhitePebblable G s v := by
  classical
  let anc (x : V) : Prop := ∃ y ∈ W, Relation.ReflTransGen G.Adj x y
  obtain ⟨ms, hms⟩ := htQ.exists_mTr
  obtain ⟨ms', hms'⟩ := exists_blackWhitePebbleGame_mTr_filter (p := anc)
    (fun u w huw ⟨y, hy, hwy⟩ => ⟨y, hy, .head huw hwy⟩) hms
  have hsuf : BWSlideReach G s ⟨B.filter anc, W⟩ .empty := by
    have h1 := mTr_to_slideReach hG hAsymm hms'
      ((BWConfig.card_filter_le anc ⟨B, W⟩).trans_eq hcard) (by simp)
    rw [BWConfig.filter_empty, BWConfig.dedup_empty,
      show (⟨B, W⟩ : BWConfig V).filter anc = ⟨B.filter anc, W⟩ from
        BWConfig.ext rfl (Finset.filter_eq_self.2 fun y hy => ⟨y, hy, .refl⟩),
      BWConfig.dedup_of_disjoint (hdisj.mono_left (Finset.filter_subset _ _))] at h1
    exact h1
  have hsub : B.filter anc ⊆ B.erase b := fun x hx => by
    rcases Finset.mem_filter.1 hx with ⟨hxB, y, hyW, hxy⟩
    exact Finset.mem_erase.2 ⟨fun hxb => hno_anc y hyW (hxb ▸ hxy), hxB⟩
  have hvBe : v ∉ B.erase b := fun h => hv (Finset.mem_union_left _ (Finset.mem_of_mem_erase h))
  let M : BWConfig V := ⟨insert v (B.erase b), W⟩
  have hMcard : M.card = s := by
    have := Finset.card_insert_of_notMem hvBe
    have := Finset.card_erase_add_one hb
    simp only [M, BWConfig.card] at hcard ⊢
    omega
  have hreachM : BWSlideReach G s ⟨B, W⟩ M := by
    by_cases hbv : G.Adj b v
    · exact BWSlideReach.of_step (.slideBlack hbv hb hv hpred) hdisj hMcard.le
    · refine BWSlideReach.two_step (.removeBlack hb) (.placeBlack (fun h => hv ?_) fun u hu => ?_)
        hdisj ((card_erase_black_le B W b).trans_eq hcard) hMcard.le
      · rcases Finset.mem_union.1 h with hm | hm
        · exact Finset.mem_union_left _ (Finset.mem_of_mem_erase hm)
        · exact Finset.mem_union_right _ hm
      · rcases Finset.mem_union.1 (hpred u hu) with hm | hm
        · exact Finset.mem_union_left _ (Finset.mem_erase.2 ⟨fun e => hbv (e ▸ hu), hm⟩)
        · exact Finset.mem_union_right _ hm
  have hdisjM : Disjoint M.black M.white :=
    Finset.disjoint_insert_left.2
      ⟨mt (Finset.mem_union_right _) hv, hdisj.mono_left (Finset.erase_subset _ _)⟩
  have hMeq : (⟨(insert v (B.erase b)).erase v, W⟩ : BWConfig V) = ⟨B.erase b, W⟩ := by
    ext <;> simp [Finset.erase_insert hvBe]
  exact ⟨M, (compress_togReach_to_slideReach hG hAsymm htP (by simp) hcard.le).trans hreachM,
    Finset.mem_union_left _ (Finset.mem_insert_self _ _),
    (BWSlideReach.of_step (hMeq ▸ .removeBlack (Finset.mem_insert_self v _)) hdisjM
      ((card_erase_black_le B W b).trans_eq hcard)).trans
      ((BWSlideReach.erase_black_subset hsub (hdisj.mono_left (Finset.erase_subset _ _))
        ((card_erase_black_le B W b).trans_eq hcard)).trans hsuf)⟩

/-- **Visiting black-white pebbling compression** ([Nordstrom2015Survey], Proposition 2.5):
on any acyclic digraph `G`, every non-source vertex `v` (`∃ u, G.Adj u v`) that has a non-sliding
visiting black-white pebbling of budget `s + 1` has a disjoint sliding visiting black-white
pebbling of budget `s`. -/
theorem blackWhitePebblable_to_sliding
    (hAcyc : ∀ x, ¬ Relation.TransGen G.Adj x x)
    {s : ℕ} {v : V} (hv : ∃ u, G.Adj u v)
    (h : BlackWhitePebblable G (s + 1) v) :
    SlidingBlackWhitePebblable G s v := by
  have hG : ∀ x, ¬ G.Adj x x := fun x hx => hAcyc x (.single hx)
  have hAsymm : ∀ x y, G.Adj x y → ¬ G.Adj y x := fun x y hxy hyx =>
    hAcyc x (.tail (.single hxy) hyx)
  obtain ⟨ms₁, ms₂, C, h₁, hvC, h₂⟩ := h
  have hCcard : C.card ≤ s + 1 := card_le_of_blackWhitePebbleGame_mTr h₁ (by simp)
  have ht1 : BWTogReach G (s + 1) .empty C.dedup :=
    BWConfig.dedup_empty (V := V) ▸ mTr_to_togReach hG h₁ (by simp)
  have ht2 : BWTogReach G (s + 1) C.dedup .empty :=
    BWConfig.dedup_empty (V := V) ▸ mTr_to_togReach hG h₂ hCcard
  have hvC' : v ∈ C.dedup.pebbles := C.dedup_pebbles.symm ▸ hvC
  by_cases hle : C.dedup.card ≤ s
  · exact ⟨C.dedup, compress_togReach_to_slideReach hG hAsymm ht1 (by simp) hle, hvC',
      compress_togReach_to_slideReach hG hAsymm ht2 hle (by simp)⟩
  · have hDcard : C.dedup.card = s + 1 := le_antisymm (C.dedup_card_le.trans hCcard) (by omega)
    rcases Relation.ReflTransGen.cases_tail ht1 with hE | ⟨P, htP, hPD, hdisjP, _, _⟩
    · simp [hE] at hvC'
    rcases Relation.ReflTransGen.cases_head ht2 with hE | ⟨Q, ⟨hDQ, _, _, hQle⟩, htQ⟩
    · simp [hE] at hvC'
    have hPle : P.card ≤ s + 1 :=
      (Relation.ReflTransGen.cases_tail htP).elim (fun e => by simp [e]) fun ⟨_, _, _, _, _, h⟩ => h
    have hPcard : P.card = s := by rcases hPD.card_step with h' | h' <;> omega
    have hQcard : Q.card = s := by rcases hDQ.card_step with h' | h' <;> omega
    by_cases hvP : v ∈ P.pebbles
    · exact ⟨P, compress_togReach_to_slideReach hG hAsymm htP (by simp) hPcard.le, hvP,
        compress_togReach_to_slideReach hG hAsymm
          (.trans (BWTogReach.of_step hPD hdisjP hDcard.le) ht2) hPcard.le (by simp)⟩
    by_cases hvQ : v ∈ Q.pebbles
    · exact ⟨Q, compress_togReach_to_slideReach hG hAsymm
          (.trans ht1 (BWTogReach.of_step hDQ C.dedup_disjoint hQle)) (by simp) hQcard.le, hvQ,
        compress_togReach_to_slideReach hG hAsymm htQ hQcard.le (by simp)⟩
    have ⟨hQP, hpred⟩ : Q = P ∧ ∀ u, G.Adj u v → u ∈ P.pebbles := by
      rcases togStep_add_visit hPD hvP hvC' with ⟨hD, hp⟩ | hD <;>
        rcases togStep_sub_visit hDQ hvC' hvQ with ⟨hQ, hm⟩ | ⟨hQ, hm, hp⟩ <;> rw [hD] at hQ hm
      · exact ⟨by ext <;> simp [hQ, Finset.erase_insert (mt (Finset.mem_union_left _) hvP)], hp⟩
      · exact absurd (Finset.mem_union_right _ hm) hvP
      · exact absurd (Finset.mem_union_left _ hm) hvP
      · refine ⟨by ext <;> simp [hQ, Finset.erase_insert (mt (Finset.mem_union_right _) hvP)],
          fun u hu => ?_⟩
        rw [hD] at hp
        exact (Finset.mem_union.1 (hp u hu)).elim (Finset.mem_union_left _) fun h' =>
          Finset.mem_union_right _ ((Finset.mem_insert.1 h').resolve_left fun e => hG u (e ▸ hu))
    subst hQP
    rcases Q with ⟨B, W⟩
    obtain ⟨u, huv⟩ := hv
    obtain ⟨m, hm, hmax⟩ := Cslib.ForMathlib.Relation.Acyclic.exists_maximal_mem ⟨hAcyc⟩
      (s := B ∪ W) ⟨u, hpred u huv⟩
    have hno {X Y : Finset V} (hXY : Disjoint X Y) (hY : Y ⊆ B ∪ W) (hmX : m ∈ X) :
        ∀ y ∈ Y, ¬ Relation.ReflTransGen G.Adj m y := fun y hy hmy =>
      (Relation.reflTransGen_iff_eq_or_transGen.1 hmy).elim
        (fun e => Finset.disjoint_left.1 hXY hmX (e ▸ hy)) (hmax y (hY hy))
    rcases Finset.mem_union.1 hm with hmB | hmW
    · exact togReach_to_slideVisit_of_black hG hAsymm htP htQ hdisjP hPcard hvP hpred hmB
        (hno hdisjP Finset.subset_union_right hmB)
    · exact togReach_to_slideVisit_of_black hG hAsymm
        (BWTogReach.reverse hG htQ (by omega) hdisjP (by simp))
        (BWTogReach.reverse hG htP (by simp) (by simp) hdisjP)
        hdisjP.symm (by simpa [BWConfig.card, Nat.add_comm] using hPcard)
        (by simpa [BWConfig.pebbles, Finset.union_comm] using hvP)
        (fun w hw => by simpa [BWConfig.pebbles, Finset.union_comm] using hpred w hw)
        hmW (hno hdisjP.symm Finset.subset_union_left hmW)

end Cslib.Pebbling
