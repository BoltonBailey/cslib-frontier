/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.PMF.Coin
public import CslibFrontier.Probability.PMF.Uniform
public import Mathlib.Data.Finset.Powerset

import CslibFrontier.Probability.PMF.Pointwise
import CslibFrontier.Probability.PMF.UniformImage
import CslibFrontier.Tactic.ENNRealToReal
import Mathlib.Tactic.FieldSimp

/-!
# Bernoulli splitting of uniform subset draws

A uniform draw of a `c`-element subset of `U` can be generated in two stages: first flip a coin
of bias `c / |U|` deciding whether a fixed `x ∈ U` belongs to the subset, then draw the rest
uniformly from `U.erase x`. Likewise a uniform element of `U` is a coin choosing between uniform
elements of `U \ S` and of `S`.

## Main definitions

* `Cslib.Probability.PMF.natRatioI`: the ratio `a / b` of naturals `a ≤ b` in the unit interval.

## Main results

* `Cslib.Probability.PMF.one_sub_natRatioI`: `1 - a / b = (b - a) / b` for `0 < b`.
* `Cslib.Probability.PMF.uniformPowersetCard_split`: the two-stage description of a uniform
  `c`-subset draw through a coin on a fixed element.
* `Cslib.Probability.PMF.uniformPowersetCard_one_eq_map_singleton`: a uniform `1`-subset draw is
  the singleton of a uniform element draw.
* `Cslib.Probability.PMF.uniformOfFinset_split_subset`: a uniform draw from `U` as a coin choosing
  between uniform draws from `U \ S` and from `S`.
-/

public section

namespace Cslib.Probability.PMF

open scoped ENNReal unitInterval

/-- The ratio `a / b` of naturals `a ≤ b` as an element of the unit interval. -/
@[expose] noncomputable def natRatioI (a b : ℕ) (hab : a ≤ b) : I :=
  ⟨(a : ℝ) / (b : ℝ), by positivity, by
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · simp
    · exact (div_le_one (Nat.cast_pos.mpr hb)).mpr (by exact_mod_cast hab)⟩

/-- Complement of `natRatioI a b` when `0 < b`: `1 - a / b = (b - a) / b`. -/
theorem one_sub_natRatioI {a b : ℕ} (hab : a ≤ b) (hb : 0 < b) :
    (1 : ℝ) - (natRatioI a b hab : ℝ) = ((b - a : ℕ) : ℝ) / (b : ℝ) := by
  change (1 : ℝ) - (a : ℝ) / (b : ℝ) = _
  rw [Nat.cast_sub hab]
  field_simp [Nat.cast_ne_zero.mpr hb.ne']

/-- The coin mass `a / b` times `d⁻¹` equals `n⁻¹` when `n * a = b * d`. -/
private theorem ofReal_div_mul_inv_eq {a b d n : ℕ} (hb : 0 < b) (hd : 0 < d) (hn : 0 < n)
    (h : n * a = b * d) :
    ENNReal.ofReal ((a : ℝ) / b) * (d : ℝ≥0∞)⁻¹ = (n : ℝ≥0∞)⁻¹ := by
  have hd0 : (d : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hn0 : (n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  ennreal_to_real
  field_simp [Nat.cast_ne_zero.mpr hb.ne', Nat.cast_ne_zero.mpr hd.ne', Nat.cast_ne_zero.mpr hn.ne']
  exact_mod_cast (Nat.mul_comm a n).trans h

variable {α : Type*} [DecidableEq α]

/-- Inserting `x` maps the `(c - 1)`-subsets of `U.erase x` onto the `c`-subsets of `U`
containing `x`. -/
private theorem mem_image_insert_powersetCard_erase {U : Finset α} {x : α} (hx : x ∈ U) {c : ℕ}
    (hc : 1 ≤ c) (S : Finset α) :
    S ∈ ((U.erase x).powersetCard (c - 1)).image (insert x) ↔
      S ∈ U.powersetCard c ∧ x ∈ S := by
  simp only [Finset.mem_image, Finset.mem_powersetCard]
  refine ⟨?_, fun ⟨⟨hSU, hSc⟩, hxS⟩ =>
    ⟨S.erase x, ⟨Finset.erase_subset_erase x hSU, by rw [Finset.card_erase_of_mem hxS, hSc]⟩,
      Finset.insert_erase hxS⟩⟩
  rintro ⟨T, ⟨hTU, hTc⟩, rfl⟩
  have hxT : x ∉ T := fun h => Finset.notMem_erase x U (hTU h)
  exact ⟨⟨Finset.insert_subset hx (hTU.trans (Finset.erase_subset x U)),
    by rw [Finset.card_insert_of_notMem hxT, hTc]; omega⟩, Finset.mem_insert_self x T⟩

/-- **Uniform subset splitting.** Drawing a uniform `c`-subset `S ⊆ U` (`x ∈ U`, `1 ≤ c ≤ |U|`)
is the same as flipping `coin (c / |U|)` for whether `x ∈ S` and drawing the remainder uniformly
from `U.erase x`. -/
theorem uniformPowersetCard_split (U : Finset α) {x : α} (hx : x ∈ U) {c : ℕ} (hc1 : 1 ≤ c)
    (hcU : c ≤ U.card) :
    uniformOfFinset (U.powersetCard c) (Finset.powersetCard_nonempty.mpr hcU) =
      (coin (natRatioI c U.card hcU)).bind fun b =>
        if b then
          (uniformOfFinset ((U.erase x).powersetCard (c - 1))
            (Finset.powersetCard_nonempty.mpr (by
              rw [Finset.card_erase_of_mem hx]
              omega))).map (insert x)
        else if h : c ≤ (U.erase x).card then
          uniformOfFinset ((U.erase x).powersetCard c) (Finset.powersetCard_nonempty.mpr h)
        else
          PMF.pure ∅ := by
  have hU : 0 < U.card := by omega
  have hcard : (U.erase x).card = U.card - 1 := Finset.card_erase_of_mem hx
  have hinj : Set.InjOn (insert x) ((U.erase x).powersetCard (c - 1) : Set (Finset α)) := by
    intro A hA B hB h
    have hAx : x ∉ A := fun h' => Finset.notMem_erase x U ((Finset.mem_powersetCard.mp hA).1 h')
    have hBx : x ∉ B := fun h' => Finset.notMem_erase x U ((Finset.mem_powersetCard.mp hB).1 h')
    rw [← Finset.erase_insert hAx, h, Finset.erase_insert hBx]
  ext S
  rw [bind_bool_apply, coin_apply, coin_apply, ite_eq_left rfl, ite_eq_right Bool.false_ne_true,
    ite_eq_left rfl, ite_eq_right Bool.false_ne_true, map_uniformOfFinset_of_injOn _ _ hinj,
    uniformOfFinset_apply, uniformOfFinset_apply, Finset.card_image_of_injOn hinj,
    one_sub_natRatioI hcU hU]
  simp only [mem_image_insert_powersetCard_erase hx hc1, Finset.card_powersetCard]
  change _ = ENNReal.ofReal ((c : ℝ) / U.card) * _ + _
  obtain ⟨u, hu⟩ : ∃ u, U.card = u + 1 := ⟨U.card - 1, by omega⟩
  by_cases hS : S ∈ U.powersetCard c
  · have hSc := Finset.mem_powersetCard.mp hS
    by_cases hxS : x ∈ S
    · have hnm : S ∉ (U.erase x).powersetCard c := fun hm =>
        Finset.notMem_erase x U ((Finset.mem_powersetCard.mp hm).1 hxS)
      rw [ite_eq_left hS, ite_eq_left ⟨hS, hxS⟩, ofReal_div_mul_inv_eq hU
        (Nat.choose_pos (show c - 1 ≤ (U.erase x).card by omega)) (Nat.choose_pos hcU)]
      · split_ifs <;> simp [uniformOfFinset_apply, hnm, Finset.ne_empty_of_mem hxS]
      · obtain ⟨k, rfl⟩ : ∃ k, c = k + 1 := ⟨c - 1, by omega⟩
        rw [hcard, hu, Nat.add_sub_cancel, Nat.add_sub_cancel]
        exact (Nat.add_one_mul_choose_eq u k).symm
    · have hSub : S ⊆ U.erase x := Finset.subset_erase.mpr ⟨hSc.1, hxS⟩
      have hle : c ≤ (U.erase x).card := hSc.2 ▸ Finset.card_le_card hSub
      rw [ite_eq_left hS, ite_eq_right (fun h => hxS h.2), mul_zero, zero_add, dite_eq_left hle,
        uniformOfFinset_apply, ite_eq_left (Finset.mem_powersetCard.mpr ⟨hSub, hSc.2⟩),
        Finset.card_powersetCard,
        ofReal_div_mul_inv_eq hU (Nat.choose_pos hle) (Nat.choose_pos hcU)]
      rw [hcard, hu, Nat.add_sub_cancel, ← Nat.choose_mul_succ_eq, Nat.mul_comm]
  · rw [ite_eq_right hS, ite_eq_right (fun h => hS h.1), mul_zero, zero_add]
    split_ifs with hle
    · rw [uniformOfFinset_apply, ite_eq_right fun hm => hS (Finset.mem_powersetCard.mpr
        ⟨(Finset.mem_powersetCard.mp hm).1.trans (Finset.erase_subset x U),
          (Finset.mem_powersetCard.mp hm).2⟩), mul_zero]
    · simp [show U.card - c = 0 by omega]

/-- **Uniform splitting along a subset.** A uniform draw from `U` is a coin of bias
`|U \ S| / |U|` choosing between uniform draws from `U \ S` and from `S` (both nonempty). -/
theorem uniformOfFinset_split_subset {U S : Finset α} (hSU : S ⊆ U) (hS : S.Nonempty)
    (hUS : (U \ S).Nonempty) :
    uniformOfFinset U (hS.mono hSU) =
      (coin (natRatioI (U.card - S.card) U.card (Nat.sub_le _ _))).bind
        fun g => if g then uniformOfFinset (U \ S) hUS else uniformOfFinset S hS := by
  have hU : 0 < U.card := (hS.mono hSU).card_pos
  have hUS' : (U \ S).card = U.card - S.card := Finset.card_sdiff_of_subset hSU
  ext y
  rw [bind_bool_apply, coin_apply, coin_apply, ite_eq_left rfl, ite_eq_right Bool.false_ne_true,
    ite_eq_left rfl, ite_eq_right Bool.false_ne_true, one_sub_natRatioI (Nat.sub_le _ _) hU,
    Nat.sub_sub_self (Finset.card_le_card hSU)]
  simp only [uniformOfFinset_apply, hUS']
  change _ = ENNReal.ofReal (((U.card - S.card : ℕ) : ℝ) / U.card) * _ + _
  by_cases hyS : y ∈ S
  · rw [ite_eq_left (hSU hyS), ite_eq_left hyS,
      ite_eq_right fun hm => (Finset.mem_sdiff.mp hm).2 hyS, mul_zero, zero_add,
      ofReal_div_mul_inv_eq hU hS.card_pos hU rfl]
  · by_cases hyU : y ∈ U
    · rw [ite_eq_left hyU, ite_eq_right hyS, ite_eq_left (Finset.mem_sdiff.mpr ⟨hyU, hyS⟩),
        mul_zero, add_zero, ofReal_div_mul_inv_eq hU (hUS' ▸ hUS.card_pos) hU rfl]
    · simp [hyU, hyS]

omit [DecidableEq α] in
/-- A uniform `1`-subset `{y}` of `U` is the singleton of a uniform element `y ∈ U`. -/
theorem uniformPowersetCard_one_eq_map_singleton (U : Finset α) (hU : U.Nonempty) :
    uniformOfFinset (U.powersetCard 1) (Finset.powersetCard_nonempty.mpr hU.card_pos) =
      (uniformOfFinset U hU).map fun y => ({y} : Finset α) := by
  classical
  rw [map_uniformOfFinset_of_injOn U hU (fun _ _ _ _ h => Finset.singleton_injective h)]
  congr 1
  simp [Finset.powersetCard_one, Finset.map_eq_image]

end Cslib.Probability.PMF
