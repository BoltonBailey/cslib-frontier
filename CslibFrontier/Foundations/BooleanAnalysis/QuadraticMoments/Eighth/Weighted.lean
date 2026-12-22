/-
Copyright (c) 2026 pjscruggs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: pjscruggs
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.BooleanAnalysis.QuadraticMoments
public import CslibFrontier.Foundations.BooleanAnalysis.QuadraticMoments.ThreeFlats
import CslibFrontier.Foundations.Data.ZMod.Two
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.NormNum

/-!
# The exact eighth-moment deficit of quadratic phases

At order eight the surviving terms in the difference of moments come from
minimum-weight words of the dual Reed–Muller code. Each failed three-flat
contributes the product of its weights once for each of its `8!` orderings.
The change in sign contributes another factor of two.

## Main results

* `Cslib.BooleanAnalysis.DicksonBent.quadraticMoment_sub_eight` gives the exact sum
  over distinct point sets, including for weights of either sign.

## References

The formula is derived here from `quadraticMoment_sub` and the binary
minimum-weight argument in `QuadraticMoments.ThreeFlats`.
-/

namespace Cslib.BooleanAnalysis.DicksonBent

open Finset

variable {n : ℕ}

private theorem contributing_tuple_iff (f : (Fin n → ZMod 2) → ZMod 2)
    (x : Fin 8 → Fin n → ZMod 2) :
    ((∀ q : (Fin n → ZMod 2) → ZMod 2, boolAlgDeg q ≤ 2 → ∑ i, q (x i) = 0) ∧
      ∑ i, f (x i) ≠ 0) ↔ univ.image x ∈ badThreeFlats f := by
  classical
  have hc : (univ.image x).card ≤ 8 := card_image_le.trans (by simp)
  constructor
  · rintro ⟨hq, hf⟩
    -- Even multiplicities disappear in every binary sum.
    let s := (univ.image x).filter fun y => ((univ.filter fun i => x i = y).card : ZMod 2) ≠ 0
    have hsum (g : (Fin n → ZMod 2) → ZMod 2) : ∑ y ∈ s, g y = ∑ i, g (x i) := by
      rw [← sum_fiberwise_of_maps_to' (g := x) (t := univ.image x)
        (fun _ => mem_image_of_mem x) g]
      unfold s
      rw [sum_filter]
      refine sum_congr rfl fun y _ => ?_
      rw [sum_const, nsmul_eq_mul]
      rcases ZMod.eq_zero_or_one ((univ.filter fun i => x i = y).card : ZMod 2) with h | h <;>
        simp [h]
    have hsub : s ⊆ univ.image x := filter_subset _ _
    have hne : s.Nonempty := nonempty_of_ne_empty fun he => hf (by rw [← hsum, he, sum_empty])
    have hbad : s ∈ badThreeFlats f := by
      refine mem_filter.mpr ⟨mem_univ _, (sum_quadratics_eq_zero_iff_threeFlat hne).mp
        ⟨(card_le_card hsub).trans hc, fun q h => (hsum q).trans (hq q h)⟩, ?_⟩
      exact (hsum f).trans (ZMod.eq_one_of_ne_zero hf)
    -- All eight slots are needed, so there can be no repeated point.
    have he := eq_of_subset_of_card_le hsub (hc.trans (card_eq_eight_of_mem_badThreeFlats hbad).ge)
    exact he ▸ hbad
  · intro h
    have hcard := card_eq_eight_of_mem_badThreeFlats h
    have hinj : Set.InjOn x ↑(univ : Finset (Fin 8)) :=
      card_image_iff.mp (by simpa using hcard)
    obtain ⟨_, hA, hf⟩ := mem_filter.mp h
    have hn : (univ.image x).Nonempty := univ_nonempty.image x
    have hq := ((sum_quadratics_eq_zero_iff_threeFlat hn).mpr hA).2
    rw [sum_image hinj] at hf
    exact ⟨fun q hq' => (sum_image hinj).symm.trans (hq q hq'), hf ▸ one_ne_zero⟩

private theorem sum_orderings {α : Type*} [Fintype α] [DecidableEq α]
    {k : ℕ} (s : Finset α) (hs : s.card = k) (a : α → ℝ) :
    (∑ x : Fin k → α with univ.image x = s, ∏ i, a (x i)) =
      (k.factorial : ℝ) * ∏ y ∈ s, a y := by
  let e := (Fintype.equivFinOfCardEq (show Fintype.card ↥s = k by simpa using hs)).symm
  have count : (∑ _ : Fin k ≃ ↥s, ∏ y ∈ s, a y) = (k.factorial : ℝ) * ∏ y ∈ s, a y := by
    rw [sum_const, card_univ, Fintype.card_equiv e, Fintype.card_fin, nsmul_eq_mul]
  rw [← count]
  symm
  refine sum_bij (fun p _ i => (p i).val) ?_ ?_ ?_ ?_
  · intro p _
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    ext y
    simp only [mem_image, mem_univ, true_and]
    exact ⟨by rintro ⟨i, rfl⟩; exact (p i).property,
      fun hy => ⟨p.symm ⟨y, hy⟩, by simp⟩⟩
  · intro p _ q _ h
    exact Equiv.ext fun i => Subtype.ext (congrFun h i)
  · intro x hx
    have he := (mem_filter.mp hx).2
    let r : Fin k → ↥s := fun i => ⟨x i, by rw [← he]; exact mem_image_of_mem x (mem_univ i)⟩
    have hi : Set.InjOn x ↑(univ : Finset (Fin k)) :=
      card_image_iff.mp (by rw [he, hs, card_univ, Fintype.card_fin])
    have hr : Function.Bijective r := (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun i j hij => hi (mem_univ i) (mem_univ j) (congrArg Subtype.val hij), by simp [hs]⟩
    exact ⟨Equiv.ofBijective r hr, mem_univ _, rfl⟩
  · intro p _
    rw [← prod_coe_sort]
    exact (Fintype.prod_equiv p _ _ (fun _ => rfl)).symm

/-- For arbitrary real weights the eighth-moment deficit is `2 · 8!` times
the sum of the weight products over distinct failed affine three-flats.
The products can have either sign. -/
public theorem quadraticMoment_sub_eight (a : (Fin n → ZMod 2) → ℝ)
    (f : (Fin n → ZMod 2) → ZMod 2) :
    quadraticMoment a 0 8 - quadraticMoment a f 8 =
      80640 * ∑ s ∈ badThreeFlats f, ∏ y ∈ s, a y := by
  rw [quadraticMoment_sub]
  simp_rw [contributing_tuple_iff]
  rw [← sum_fiberwise_eq_sum_filter univ (badThreeFlats f) (fun x => univ.image x)
    (fun x : Fin 8 → Fin n → ZMod 2 => ∏ i, a (x i))]
  rw [show (80640 : ℝ) = 2 * (Nat.factorial 8 : ℝ) by norm_num [Nat.factorial],
    mul_assoc, mul_sum (s := badThreeFlats f) _ (Nat.factorial 8 : ℝ)]
  congr 1
  exact sum_congr rfl fun s hs => sum_orderings s (card_eq_eight_of_mem_badThreeFlats hs) a

end Cslib.BooleanAnalysis.DicksonBent
