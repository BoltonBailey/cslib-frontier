/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Pebbling.BlackWhite
public import CslibFrontier.Computability.Pebbling.Pyramid
import CslibFrontier.Computability.Pebbling.BlackWhitePyramid.SlidingInvariant

/-!
# Klawe's black-white pebbling lower bounds on pyramids

Derives Klawe's persistent and visiting black-white pebbling lower bounds for every non-source
vertex of the pyramid `Π_h` (`Cslib.Pebbling.pyramid h`) in Nordström's game without sliding
([Klawe1985]; [Nordstrom2015Survey], Section 4, Theorem 4.20), combining peak compression, Klawe's
sliding invariant, time-reversal duality, mutual cross-hiding, and subgraph-embedding pullback.

## Main results

* `Cslib.Pebbling.PyramidVertex.le_of_blackWhitePebblable`: visiting lower bound
  `(v.level + 1) / 2 + 2 ≤ s` for every non-source `v` of `Π_h`.
* `Cslib.Pebbling.PyramidVertex.le_of_persistentBlackWhitePebblable`: persistent lower bound
  `v.level / 2 + 3 ≤ s` for every non-source `v` of `Π_h`.

## References

* [M. M. Klawe, *A tight bound for black and white pebbles on the pyramid*][Klawe1985].
* [J. Nordström, *New wine into old wineskins*][Nordstrom2015Survey], Section 2 (Proposition 2.5)
  and Section 4 (Lemma 4.19, Theorem 4.20).
-/

public section

namespace Cslib.Pebbling

open BlackWhitePyramid

/-! ## Sink lower bounds -/

private theorem pyramid_irrefl {h : ℕ} (v : PyramidVertex h) : ¬ (pyramid h).Adj v v := by
  simp only [pyramid_adj]
  omega

private theorem pyramid_asymm {h : ℕ} {u v : PyramidVertex h}
    (huv : (pyramid h).Adj u v) : ¬ (pyramid h).Adj v u := by
  simp only [pyramid_adj] at huv ⊢
  omega

private theorem exists_split_first_placeBlack {V : Type*} [DecidableEq V] {G : Digraph V} {s : ℕ}
    {C₀ D : BWConfig V} {ms : List (BWMove V)} (h : (blackWhitePebbleGame G s).MTr C₀ ms D)
    {v : V} (hv0 : v ∉ C₀.black) (hvD : v ∈ D.black) :
    ∃ (C₁ : BWConfig V) (ms₁ ms₂ : List (BWMove V)),
      (blackWhitePebbleGame G s).MTr C₀ ms₁ C₁ ∧ v ∉ C₁.black ∧
      (∀ u, G.Adj u v → u ∈ C₁.pebbles) ∧ C₁.card + 1 ≤ s ∧
      (blackWhitePebbleGame G s).MTr C₁ ms₂ D := by
  induction h with
  | refl => exact absurd hvD hv0
  | @stepL C₁ m C₂ ms C₃ htr hrest ih =>
    by_cases hv₂ : v ∈ C₂.black
    · cases htr.1 with
      | @placeBlack w hw =>
        rcases Finset.mem_insert.1 hv₂ with rfl | hmem
        · have hcard : C₁.card + 1 ≤ s := by
            have := Finset.card_insert_of_notMem hv0
            have h2 := htr.2
            simp only [BWConfig.card] at h2 ⊢
            omega
          exact ⟨C₁, [], .placeBlack v :: ms, .refl, hv0, hw, hcard, .stepL htr hrest⟩
        · exact absurd hmem hv0
      | removeBlack => exact absurd (Finset.mem_of_mem_erase hv₂) hv0
      | placeWhite => exact absurd hv₂ hv0
      | removeWhite => exact absurd hv₂ hv0
    · obtain ⟨C', ms₁, ms₂, h1, hnot, hpred, hcard, h2⟩ := ih hv₂ hvD
      exact ⟨C', m :: ms₁, ms₂, .stepL htr h1, hnot, hpred, hcard, h2⟩

private theorem three_le_of_blackWhitePebblable_pyramid_top {h s : ℕ} (hh : h ≠ 0)
    (hs : BlackWhitePebblable (pyramid h) s (PyramidVertex.top h)) : 3 ≤ s :=
  hs.three_le_of_two_adj pyramid_irrefl
    (show (pyramid h).Adj ⟨h - 1, 0, by omega⟩ (PyramidVertex.top h) from
      pyramid_adj.2 ⟨(PyramidVertex.top_level h).trans (Nat.sub_add_cancel (by omega)).symm,
        .inl rfl⟩)
    (show (pyramid h).Adj ⟨h - 1, 1, by omega⟩ (PyramidVertex.top h) from
      pyramid_adj.2 ⟨(PyramidVertex.top_level h).trans (Nat.sub_add_cancel (by omega)).symm,
        .inr rfl⟩)
    fun e => by simpa using congrArg PyramidVertex.pos e

private theorem klaweInv_of_mTr_empty_left {h s : ℕ} (hs : 2 ≤ s) {C : BWConfig (PyramidVertex h)}
    {ms : List (BWMove (PyramidVertex h))}
    (hms : (blackWhitePebbleGame (pyramid h) s).MTr .empty ms C) (hC : C.card ≤ s - 1) :
    KlaweInv (s - 1) C.dedup := by
  have hms' : (blackWhitePebbleGame (pyramid h) ((s - 1) + 1)).MTr .empty ms C := by
    rwa [Nat.sub_add_cancel (by omega)]
  have hslide := mTr_to_slideReach pyramid_irrefl (fun _ _ => pyramid_asymm) hms' (by simp) hC
  rw [BWConfig.dedup_empty] at hslide
  exact klaweInv_of_slideReach hslide

private theorem klaweInv_of_mTr_empty_right {h s : ℕ} (hs : 2 ≤ s) {C : BWConfig (PyramidVertex h)}
    {ms : List (BWMove (PyramidVertex h))}
    (hms : (blackWhitePebbleGame (pyramid h) s).MTr C ms .empty) (hC : C.card ≤ s - 1) :
    KlaweInv (s - 1) C.dedup.swap := by
  have hback_tog : BWTogReach (pyramid h) s C.dedup .empty := by
    simpa only [BWConfig.dedup_empty] using mTr_to_togReach pyramid_irrefl hms (by omega)
  obtain ⟨ms_d, hms_d⟩ := hback_tog.exists_mTr
  obtain ⟨ms_rev, hms_rev⟩ :=
    exists_blackWhitePebbleGame_mTr_reverse pyramid_irrefl hms_d (C.dedup_card_le.trans (by omega))
  have hinv := klaweInv_of_mTr_empty_left hs (by simpa [BWConfig.swap_empty] using hms_rev)
    (by simpa [BWConfig.card_swap] using C.dedup_card_le.trans hC)
  rwa [BWConfig.dedup_of_disjoint C.dedup_disjoint.symm] at hinv

private theorem persistent_pyramid_top_lb {h s : ℕ} (hh : h ≠ 0)
    (hs : PersistentBlackWhitePebblable (pyramid h) s (PyramidVertex.top h)) :
    h / 2 + 3 ≤ s := by
  have h3 : 3 ≤ s := three_le_of_blackWhitePebblable_pyramid_top hh hs.blackWhitePebblable
  obtain ⟨ms, hms⟩ := hs
  have hinv := klaweInv_of_mTr_empty_left (by omega) hms (by
    simp only [BWConfig.card, Finset.card_singleton, Finset.card_empty]
    omega)
  have hdedup : (⟨{PyramidVertex.top h}, ∅⟩ : BWConfig (PyramidVertex h)).dedup =
      ⟨{PyramidVertex.top h}, ∅⟩ := by
    ext <;> simp [BWConfig.dedup]
  rw [hdedup] at hinv
  obtain ⟨U, hU, hUm⟩ := klawePot_le_iff.1 (hinv.1 (.inl (by
    simp only [BWConfig.card, Finset.card_singleton, Finset.card_empty]
    omega)))
  have hlb := level_add_two_le_klaweMeasure (v := PyramidVertex.top h)
    (by simpa using hU (Finset.mem_singleton_self _))
  rw [PyramidVertex.top_level] at hlb
  omega

/-- Pure-color closing step for `visiting_pyramid_top_lb`: if a monochromatic configuration
`⟨S, ∅⟩` of size `≤ s - 1` covers both predecessors of `PyramidVertex.top h` (`2 ≤ h`) and
satisfies `KlaweInv (s - 1)`, then `(h + 1) / 2 + 2 ≤ s`. -/
private theorem visiting_top_lb_of_pure {h s : ℕ} (hh : 2 ≤ h) {S : Finset (PyramidVertex h)}
    (hS : ∀ u, (pyramid h).Adj u (PyramidVertex.top h) → u ∈ S)
    (hSc : S.card ≤ s - 1) (hinvS : KlaweInv (s - 1) ⟨S, ∅⟩) : (h + 1) / 2 + 2 ≤ s := by
  have finish_pot (hpotS : klawePot S ∅ ≤ 2 * (s - 1) - 1) : (h + 1) / 2 + 2 ≤ s := by
    obtain ⟨U, hU, hUm⟩ := klawePot_le_iff.1 hpotS
    have htop : PyramidVertex.top h ∈ blockedSet U :=
      mem_blockedSet_of_forall_adj (show h ≠ 0 by omega) fun u hu => by simpa using hU (hS u hu)
    have hlb := level_add_two_le_klaweMeasure htop
    rw [PyramidVertex.top_level] at hlb
    omega
  by_cases hlt : S.card < s - 1
  · exact finish_pot (hinvS.1 (.inl (by simpa [BWConfig.card] using hlt)))
  · have hS_eq : S.card = s - 1 := by omega
    rcases hinvS.2 ⟨hS_eq, rfl⟩ with hpotS | hposS
    · exact finish_pot hpotS
    · dsimp only at hposS
      let p₁ : PyramidVertex h := ⟨h - 1, 0, by omega⟩
      let p₂ : PyramidVertex h := ⟨h - 1, 1, by omega⟩
      have htop_lvl : (PyramidVertex.top h).level = (h - 1) + 1 :=
        (PyramidVertex.top_level h).trans (Nat.sub_add_cancel (by omega)).symm
      have hp₁ : p₁ ∈ S := hS p₁ (pyramid_adj.2 ⟨htop_lvl, .inl rfl⟩)
      have hp₂ : p₂ ∈ S := hS p₂ (pyramid_adj.2 ⟨htop_lvl, .inr rfl⟩)
      have h2le : 2 ≤ (geLevel S (h - 1)).card :=
        Finset.one_lt_card.2 ⟨p₁, mem_geLevel.2 ⟨hp₁, le_rfl⟩, p₂, mem_geLevel.2 ⟨hp₂, le_rfl⟩,
          fun e => by simpa [p₁, p₂] using congrArg PyramidVertex.pos e⟩
      have hpos_le := le_klaweMeasurePos hp₁ (show 1 ≤ p₁.level from by
        dsimp only [p₁]
        omega)
      dsimp only [p₁] at hpos_le
      omega

private theorem visiting_pyramid_top_lb {h s : ℕ} (hh : h ≠ 0)
    (hs : BlackWhitePebblable (pyramid h) s (PyramidVertex.top h)) :
    (h + 1) / 2 + 2 ≤ s := by
  have h3 : 3 ≤ s := three_le_of_blackWhitePebblable_pyramid_top hh hs
  by_cases h1 : h = 1
  · omega
  · obtain ⟨ms₁, ms₂, D, h₁, htopD, h₂⟩ :=
      (blackWhitePebblable_iff_exists_black pyramid_irrefl).1 hs
    obtain ⟨C₁, msa, msb, hma, _, hpred, hC₁card, hmb⟩ :=
      exists_split_first_placeBlack h₁ (Finset.notMem_empty _) htopD
    have hinv_fwd := klaweInv_of_mTr_empty_left (by omega) hma (by omega)
    have hinv_rev := klaweInv_of_mTr_empty_right (by omega) (LTS.MTr.comp _ hmb h₂) (by omega)
    let B₀ := C₁.dedup.black
    let W₀ := C₁.dedup.white
    have hcard0 : B₀.card + W₀.card ≤ s - 1 := C₁.dedup_card_le.trans (by omega)
    have hpred0 : ∀ u, (pyramid h).Adj u (PyramidVertex.top h) → u ∈ B₀ ∪ W₀ := fun u hu => by
      have hm := hpred u hu
      rwa [← BWConfig.dedup_pebbles] at hm
    by_cases hW0 : W₀ = ∅
    · have heq : C₁.dedup = ⟨B₀, ∅⟩ := by ext <;> simp [B₀, W₀, hW0]
      exact visiting_top_lb_of_pure (by omega) (fun u hu => by simpa [hW0] using hpred0 u hu)
        (by omega) (heq ▸ hinv_fwd)
    · by_cases hB0 : B₀ = ∅
      · have heq : C₁.dedup.swap = ⟨W₀, ∅⟩ := by ext <;> simp [B₀, W₀, BWConfig.swap, hB0]
        exact visiting_top_lb_of_pure (by omega) (fun u hu => by simpa [hB0] using hpred0 u hu)
          (by omega) (heq ▸ hinv_rev)
      · obtain ⟨U_B, hUB, hUBm⟩ :=
          klawePot_le_iff.1 (hinv_fwd.1 (.inr (Finset.ne_empty_iff_nonempty.1 hW0)))
        obtain ⟨U_W, hUW, hUWm⟩ :=
          klawePot_le_iff.1 (hinv_rev.1 (.inr (Finset.ne_empty_iff_nonempty.1 hB0)))
        have hboth := union_subset_blockedSet_of_mutual C₁.dedup_disjoint hUB hUW
        have htop : PyramidVertex.top h ∈ blockedSet (U_B ∪ U_W) :=
          mem_blockedSet_of_forall_adj hh fun u hu => hboth (hpred0 u hu)
        have hlb := level_add_one_le_max_klaweMeasure htop
        rw [PyramidVertex.top_level] at hlb
        have := max_le hUBm hUWm
        omega

/-! ## Subgraph-embedding pullback to arbitrary non-source vertices -/

private def pullbackSet {V W : Type*} [DecidableEq V] [Fintype W]
    (f : W ↪ V) (S : Finset V) : Finset W :=
  Finset.univ.filter fun w => f w ∈ S

@[local simp]
private theorem mem_pullbackSet {V W : Type*} [DecidableEq V] [Fintype W]
    {f : W ↪ V} {S : Finset V} {w : W} : w ∈ pullbackSet f S ↔ f w ∈ S := by
  simp [pullbackSet]

private def pullbackConfig {V W : Type*} [DecidableEq V] [Fintype W]
    (f : W ↪ V) (C : BWConfig V) : BWConfig W :=
  ⟨pullbackSet f C.black, pullbackSet f C.white⟩

private theorem pullbackConfig_empty {V W : Type*} [DecidableEq V] [Fintype W] (f : W ↪ V) :
    pullbackConfig f BWConfig.empty = .empty := by
  ext <;> simp [pullbackConfig]

private theorem pullbackConfig_card_le {V W : Type*} [DecidableEq V] [Fintype W]
    (f : W ↪ V) (C : BWConfig V) : (pullbackConfig f C).card ≤ C.card :=
  Nat.add_le_add
    (Finset.card_le_card_of_injOn f (fun _ hw => mem_pullbackSet.1 hw) f.injective.injOn)
    (Finset.card_le_card_of_injOn f (fun _ hw => mem_pullbackSet.1 hw) f.injective.injOn)

private theorem pullbackSet_insert_of_not_mem {V W : Type*} [DecidableEq V] [Fintype W]
    (f : W ↪ V) (S : Finset V) {a : V} (ha : ∀ w, f w ≠ a) :
    pullbackSet f (insert a S) = pullbackSet f S :=
  Finset.ext fun u => by simp [ha u]

private theorem pullbackSet_insert_apply {V W : Type*} [DecidableEq V] [DecidableEq W] [Fintype W]
    (f : W ↪ V) (S : Finset V) (w : W) :
    pullbackSet f (insert (f w) S) = insert w (pullbackSet f S) :=
  Finset.ext fun u => by simp [f.injective.eq_iff]

private theorem pullbackSet_erase_of_not_mem {V W : Type*} [DecidableEq V] [Fintype W]
    (f : W ↪ V) (S : Finset V) {a : V} (ha : ∀ w, f w ≠ a) :
    pullbackSet f (S.erase a) = pullbackSet f S :=
  Finset.ext fun u => by simp [ha u]

private theorem pullbackSet_erase_apply {V W : Type*} [DecidableEq V] [DecidableEq W] [Fintype W]
    (f : W ↪ V) (S : Finset V) (w : W) :
    pullbackSet f (S.erase (f w)) = (pullbackSet f S).erase w :=
  Finset.ext fun u => by simp [f.injective.ne_iff]

/-- Pull back a black-white run along any injective graph homomorphism `f : W ↪ V`. -/
private theorem exists_mTr_pullback {V W : Type*} [DecidableEq V] [DecidableEq W] [Fintype W]
    {G : Digraph V} {H : Digraph W} (f : W ↪ V) (hf : ∀ u w, H.Adj u w → G.Adj (f u) (f w))
    {s : ℕ} {C D : BWConfig V} {ms : List (BWMove V)}
    (hrun : (blackWhitePebbleGame G s).MTr C ms D) :
    ∃ ms', (blackWhitePebbleGame H s).MTr (pullbackConfig f C) ms' (pullbackConfig f D) := by
  induction hrun with
  | refl => exact ⟨[], .refl⟩
  | @stepL C₁ m C₂ ms C₃ htr _ ih =>
    obtain ⟨ms', ih'⟩ := ih
    have hcard : (pullbackConfig f C₂).card ≤ s := (pullbackConfig_card_le f C₂).trans htr.2
    have hpred {w : W} (hp : ∀ u, G.Adj u (f w) → u ∈ C₁.pebbles) :
        ∀ u, H.Adj u w → u ∈ (pullbackConfig f C₁).pebbles := fun u hu => by
      simpa only [BWConfig.pebbles, pullbackConfig, Finset.mem_union, mem_pullbackSet] using
        hp (f u) (hf u w hu)
    cases htr.1 with
    | @placeBlack a hpa =>
      by_cases ha : ∃ w, f w = a
      · obtain ⟨w, rfl⟩ := ha
        exact ⟨.placeBlack w :: ms', .stepL ⟨by
          simpa only [pullbackConfig, pullbackSet_insert_apply] using
            BlackWhiteStep.placeBlack (hpred hpa), hcard⟩ ih'⟩
      · exact ⟨ms', by
          simpa only [pullbackConfig,
            pullbackSet_insert_of_not_mem f C₁.black fun w hw => ha ⟨w, hw⟩] using ih'⟩
    | @removeBlack a =>
      by_cases ha : ∃ w, f w = a
      · obtain ⟨w, rfl⟩ := ha
        exact ⟨.removeBlack w :: ms', .stepL ⟨by
          simpa only [pullbackConfig, pullbackSet_erase_apply] using
            BlackWhiteStep.removeBlack (G := H) (C := pullbackConfig f C₁) (v := w), hcard⟩ ih'⟩
      · exact ⟨ms', by
          simpa only [pullbackConfig,
            pullbackSet_erase_of_not_mem f C₁.black fun w hw => ha ⟨w, hw⟩] using ih'⟩
    | @placeWhite a =>
      by_cases ha : ∃ w, f w = a
      · obtain ⟨w, rfl⟩ := ha
        exact ⟨.placeWhite w :: ms', .stepL ⟨by
          simpa only [pullbackConfig, pullbackSet_insert_apply] using
            BlackWhiteStep.placeWhite (G := H) (C := pullbackConfig f C₁) (v := w), hcard⟩ ih'⟩
      · exact ⟨ms', by
          simpa only [pullbackConfig,
            pullbackSet_insert_of_not_mem f C₁.white fun w hw => ha ⟨w, hw⟩] using ih'⟩
    | @removeWhite a hpa =>
      by_cases ha : ∃ w, f w = a
      · obtain ⟨w, rfl⟩ := ha
        exact ⟨.removeWhite w :: ms', .stepL ⟨by
          simpa only [pullbackConfig, pullbackSet_erase_apply] using
            BlackWhiteStep.removeWhite (hpred hpa), hcard⟩ ih'⟩
      · exact ⟨ms', by
          simpa only [pullbackConfig,
            pullbackSet_erase_of_not_mem f C₁.white fun w hw => ha ⟨w, hw⟩] using ih'⟩

private def subPyramidEmb {h : ℕ} (v : PyramidVertex h) :
    PyramidVertex v.level ↪ PyramidVertex h where
  toFun u := ⟨u.level, v.pos + u.pos, by
    have := u.le
    have := v.le
    omega⟩
  inj' a b hab := by
    simp only [PyramidVertex.mk.injEq] at hab
    exact PyramidVertex.ext hab.1 (by omega)

private theorem subPyramidEmb_adj {h : ℕ} (v : PyramidVertex h) {u w : PyramidVertex v.level}
    (huw : (pyramid v.level).Adj u w) :
    (pyramid h).Adj (subPyramidEmb v u) (subPyramidEmb v w) := by
  simp only [pyramid_adj] at huw ⊢
  change w.level = u.level + 1 ∧ (v.pos + u.pos = v.pos + w.pos ∨ v.pos + u.pos = v.pos + w.pos + 1)
  omega

private theorem subPyramidEmb_top {h : ℕ} (v : PyramidVertex h) :
    subPyramidEmb v (PyramidVertex.top v.level) = v :=
  PyramidVertex.ext rfl (Nat.add_zero _)

/-- Every non-source vertex `v` of `Π_h` needs at least `(v.level + 1) / 2 + 2` pebbles in any
visiting black-white run. -/
theorem PyramidVertex.le_of_blackWhitePebblable {h s : ℕ} {v : PyramidVertex h} (hv : v.level ≠ 0)
    (hs : BlackWhitePebblable (pyramid h) s v) : (v.level + 1) / 2 + 2 ≤ s := by
  obtain ⟨ms₁, ms₂, C, h₁, hvC, h₂⟩ := hs
  obtain ⟨ms₁', h₁'⟩ := exists_mTr_pullback (subPyramidEmb v) (fun _ _ => subPyramidEmb_adj v) h₁
  obtain ⟨ms₂', h₂'⟩ := exists_mTr_pullback (subPyramidEmb v) (fun _ _ => subPyramidEmb_adj v) h₂
  rw [pullbackConfig_empty] at h₁' h₂'
  have hv_in : PyramidVertex.top v.level ∈ (pullbackConfig (subPyramidEmb v) C).pebbles := by
    simpa only [BWConfig.pebbles, pullbackConfig, Finset.mem_union, mem_pullbackSet,
      subPyramidEmb_top] using hvC
  exact visiting_pyramid_top_lb hv ⟨ms₁', ms₂', _, h₁', hv_in, h₂'⟩

/-- Every non-source vertex `v` of `Π_h` needs at least `v.level / 2 + 3` pebbles in any
persistent black-white run. -/
theorem PyramidVertex.le_of_persistentBlackWhitePebblable {h s : ℕ} {v : PyramidVertex h}
    (hv : v.level ≠ 0) (hs : PersistentBlackWhitePebblable (pyramid h) s v) :
    v.level / 2 + 3 ≤ s := by
  obtain ⟨ms, hms⟩ := hs
  obtain ⟨ms', hms'⟩ := exists_mTr_pullback (subPyramidEmb v) (fun _ _ => subPyramidEmb_adj v) hms
  have hsing : pullbackConfig (subPyramidEmb v) (⟨{v}, ∅⟩ : BWConfig (PyramidVertex h)) =
      ⟨{PyramidVertex.top v.level}, ∅⟩ := by
    ext x
    · simp only [pullbackConfig, mem_pullbackSet, Finset.mem_singleton, ← subPyramidEmb_top v,
        (subPyramidEmb v).injective.eq_iff]
    · simp [pullbackConfig]
  rw [pullbackConfig_empty, hsing] at hms'
  exact persistent_pyramid_top_lb hv ⟨ms', hms'⟩

end Cslib.Pebbling
