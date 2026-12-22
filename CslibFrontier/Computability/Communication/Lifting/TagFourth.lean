/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Communication.Lifting.TagStep
public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
import CslibFrontier.Foundations.BooleanAnalysis.FourierRestriction
import CslibFrontier.Foundations.Data.Finset.Expect.Bounds
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fourth moment of averages conditioned on a random tag

Each coordinate group of four bits reveals one bit at a uniformly chosen position.
The fourth moment after averaging the hidden bits is controlled by a weighted sum of
squared Fourier coefficients. The proof tensorizes a scalar fourth-moment inequality.
-/

public section

namespace Cslib.Communication.Lifting

open Finset BitString
open scoped BigOperators

section

variable {τ : Type*} [DecidableEq τ]

private def selectedTags (J : Finset τ) (u : τ → Tag) : Finset (τ × Fin 4) :=
  J.image fun i => (i, (u i).position)

/-- The part of the Fourier polynomial supported on the revealed coordinates. -/
private noncomputable def tagPoly (J : Finset τ) (c : Finset (τ × Fin 4) → ℝ)
    (u : τ → Tag) : ℝ :=
  ∑ S ∈ (selectedTags J u).powerset, c S * chi ℝ S (fun p => (u p.1).value)

private theorem tagPoly_insert {J : Finset τ} {i : τ} (hi : i ∉ J)
    (c : Finset (τ × Fin 4) → ℝ) (u : τ → Tag) (t : Tag) :
    tagPoly (insert i J) c (Function.update u i t) =
      tagPoly J c u + (-1 : ℝ) ^ t.value.toNat *
        tagPoly J (fun S => c (insert (i, t.position) S)) u := by
  have hfresh {p : τ × Fin 4} (hp : p ∈ selectedTags J u) : p.1 ≠ i := by
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hp
    exact ne_of_mem_of_not_mem hj hi
  have hJ : selectedTags (insert i J) (Function.update u i t) =
      insert (i, t.position) (selectedTags J u) := by
    simp only [selectedTags, image_insert, Function.update_self]
    exact congrArg (insert _) (image_congr fun j hj => by
      rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hi)])
  have hn : (i, t.position) ∉ selectedTags J u := fun h => hfresh h rfl
  have hc {S} (hS : S ∈ (selectedTags J u).powerset) :
      chi ℝ S (fun p => (Function.update u i t p.1).value) = chi ℝ S (fun p => (u p.1).value) :=
    prod_congr rfl fun p hp => by simp only [Function.update_of_ne (hfresh (mem_powerset.mp hS hp))]
  rw [tagPoly, hJ, sum_powerset_insert hn, tagPoly, tagPoly, mul_sum]
  refine congrArg₂ (· + ·) (sum_congr rfl fun S hS => by rw [hc hS]) (sum_congr rfl fun S hS => ?_)
  rw [chi, prod_insert (fun h => hn (mem_powerset.mp hS h)), Function.update_self, ← chi, hc hS]
  ring

private noncomputable def tagEnergy (U : Finset (τ × Fin 4))
    (c : Finset (τ × Fin 4) → ℝ) : ℝ :=
  ∑ S ∈ U.powerset, (3 / 4 : ℝ) ^ S.card * c S ^ 2

omit [DecidableEq τ] in
private theorem tagEnergy_nonneg (U : Finset (τ × Fin 4)) (c : Finset (τ × Fin 4) → ℝ) :
    0 ≤ tagEnergy U c := sum_nonneg fun _ _ => by positivity

-- Keep only sets containing zero or one coordinate from the newly added elements.
private theorem tagEnergy_union {A V : Finset (τ × Fin 4)} (hd : Disjoint A V)
    (c : Finset (τ × Fin 4) → ℝ) :
    tagEnergy V c + (3 / 4 : ℝ) * ∑ a ∈ A, tagEnergy V (fun S => c (insert a S)) ≤
      tagEnergy (A ∪ V) c := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a A ha ih =>
    have ha' : a ∉ A ∪ V := by simp [ha, disjoint_left.mp hd (mem_insert_self a A)]
    have hstep : tagEnergy (insert a (A ∪ V)) c =
        tagEnergy (A ∪ V) c + (3 / 4 : ℝ) * tagEnergy (A ∪ V) (fun S => c (insert a S)) := by
      rw [tagEnergy, sum_powerset_insert ha', tagEnergy, tagEnergy, mul_sum]
      refine congrArg (_ + ·) (sum_congr rfl fun S hS => ?_)
      rw [card_insert_of_notMem fun h => ha' (mem_powerset.mp hS h), pow_succ]
      ring
    have hmono : tagEnergy V (fun S => c (insert a S)) ≤
        tagEnergy (A ∪ V) (fun S => c (insert a S)) :=
      sum_le_sum_of_subset_of_nonneg (powerset_mono.mpr subset_union_right)
        fun _ _ _ => by positivity
    rw [insert_union, hstep, sum_insert ha, mul_add]
    linarith [ih (hd.mono_left (subset_insert a A))]

private theorem tag_scalar_fourth (a : ℝ) (b : Fin 4 → ℝ) :
    (𝔼 t : Tag, (a + (-1 : ℝ) ^ t.value.toNat * b t.position) ^ 4) =
      a ^ 4 + (6 / 4 : ℝ) * ∑ j, a ^ 2 * b j ^ 2 + (1 / 4 : ℝ) * ∑ j, b j ^ 4 := by
  simp only [Tag.expect_eq, Fintype.expect_bool, Bool.toNat_false, Bool.toNat_true]
  simp only [expect_eq_sum_div_card, card_univ, Fintype.card_fin, Nat.cast_ofNat, Fin.sum_univ_four]
  ring

-- The new tag is independent of the old ones. Cauchy–Schwarz controls the mixed term
-- even though the coefficient functions A and B may depend on the same old tags.
private theorem tag_random_fourth {α : Type*} [Fintype α] (A : α → ℝ) (B : Fin 4 → α → ℝ)
    (U : ℝ) (V : Fin 4 → ℝ) (hU : 0 ≤ U) (hV : ∀ j, 0 ≤ V j)
    (hA : (𝔼 x, A x ^ 4) ≤ U ^ 2) (hB : ∀ j, (𝔼 x, B j x ^ 4) ≤ V j ^ 2) :
    (𝔼 x, 𝔼 t : Tag, (A x + (-1 : ℝ) ^ t.value.toNat * B t.position x) ^ 4) ≤
      (U + (3 / 4 : ℝ) * ∑ j, V j) ^ 2 := by
  have hAB j := ForMathlib.Fintype.expect_sq_mul_sq_le A (B j) hU (hV j) hA (hB j)
  have hbound (x : α) := tag_scalar_fourth (A x) (fun j => B j x)
  simp only [hbound, expect_add_distrib, ← mul_expect, expect_sum_comm]
  refine le_trans (b := U ^ 2 + (6 / 4 : ℝ) * ∑ j, U * V j +
      (1 / 4 : ℝ) * (∑ j, V j) ^ 2) ?_ ?_
  · exact add_le_add (add_le_add hA (mul_le_mul_of_nonneg_left
      (sum_le_sum fun j _ => hAB j) (by positivity))) (mul_le_mul_of_nonneg_left
      ((sum_le_sum fun j _ => hB j).trans (sum_sq_le_sq_sum_of_nonneg fun j _ => hV j))
      (by positivity))
  · rw [← mul_sum]
    nlinarith [sq_nonneg (∑ j, V j)]

private theorem tagPoly_fourth [Fintype τ] (J : Finset τ) (c : Finset (τ × Fin 4) → ℝ) :
    (𝔼 u, tagPoly J c u ^ 4) ≤ tagEnergy (J ×ˢ univ) c ^ 2 := by
  induction J using Finset.induction_on generalizing c with
  | empty =>
    simp [tagPoly, selectedTags, tagEnergy, chi, ← pow_mul]
  | @insert i J hi ih =>
    rw [← Fintype.expect_expect_update (fun u => tagPoly (insert i J) c u ^ 4) i]
    simp only [tagPoly_insert hi]
    let d (j : Fin 4) (S : Finset (τ × Fin 4)) := c (insert (i, j) S)
    refine (tag_random_fourth (tagPoly J c) (fun j => tagPoly J (d j))
      _ _ (tagEnergy_nonneg _ _) (fun _ => tagEnergy_nonneg _ _) (ih c)
      (fun j => ih (d j))).trans ?_
    have hdisj : Disjoint ({i} ×ˢ (univ : Finset (Fin 4))) (J ×ˢ univ) :=
      disjoint_left.mpr fun _ h1 h2 =>
        hi (mem_singleton.mp (mem_product.mp h1).1 ▸ (mem_product.mp h2).1)
    rw [insert_eq, union_product]
    exact pow_le_pow_left₀ (add_nonneg (tagEnergy_nonneg _ _)
      (mul_nonneg (by positivity) (sum_nonneg fun _ _ => tagEnergy_nonneg _ _)))
      (by simpa only [sum_product, sum_singleton] using tagEnergy_union hdisj c) _

end

variable {ι : Type*}

/-- Replace the revealed position in each group of four bits with the value carried by `u`. -/
@[expose] def fillRow (u : ι → Reveal) (x : RowBit ι → Bool) (p : RowBit ι) : Bool :=
  if p.position = (u p.coord p.group).position then (u p.coord p.group).value else x p

variable [Fintype ι] [DecidableEq ι]

/-- Conditional mean after revealing one tagged bit from each group per index. -/
@[expose] noncomputable def tagMean (f : (RowBit ι → Bool) → ℝ) (u : ι → Reveal) : ℝ :=
  𝔼 x : RowBit ι → Bool, f (fillRow u x)

/-- The fourth moment of the conditional mean is bounded by the squared discounted Fourier
energy of the row function. -/
theorem tagMean_fourth (f : (RowBit ι → Bool) → ℝ) :
    (𝔼 u, tagMean f u ^ 4) ≤ (∑ S, (3 / 4 : ℝ) ^ S.card * fourierCoeff f S ^ 2) ^ 2 := by
  let e := (RowBit.equivProd (ι := ι)).symm
  let g (x : (ι × Bool) × Fin 4 → Bool) := f fun p => x (e.symm p)
  have hm (u : ι × Bool → Tag) :
      tagMean f (Equiv.curry ι Bool Tag u) = tagPoly univ (fourierCoeff g) u := by
    rw [tagMean, tagPoly, show (selectedTags univ u).powerset =
      univ.filter (· ⊆ selectedTags univ u) from Finset.ext fun _ => by simp,
      ← expect_piecewise_eq_sum]
    refine (Fintype.expect_equiv (e.arrowCongr (Equiv.refl Bool)) _ _ fun x => ?_).symm
    refine congrArg f (funext fun ⟨i, b, j⟩ => ?_)
    simp [fillRow, piecewise, selectedTags, e, RowBit.equivProd, eq_comm (b := j)]
  have hs : tagEnergy (univ ×ˢ univ) (fourierCoeff g) =
      ∑ S, (3 / 4 : ℝ) ^ S.card * fourierCoeff f S ^ 2 := by
    simp only [tagEnergy, univ_product_univ, powerset_univ]
    refine Fintype.sum_equiv (Equiv.finsetCongr e) _ _ fun S => ?_
    simp [g, fourierCoeff_comp_arrowCongr e f S]
  rw [← Fintype.expect_equiv (Equiv.curry ι Bool Tag) _ _ fun u => congrArg (· ^ 4) (hm u).symm,
    ← hs]
  exact tagPoly_fourth univ (fourierCoeff g)

end Cslib.Communication.Lifting
