/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Communication.Lifting.TagStep
public import CslibFrontier.Foundations.Data.BitString.Sign
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Fourth moment of three dependent tags

The two independent tags determine a third by XOR. Their positions are pairwise independent.
A sum of three squares bounds the mixed term left after averaging the two independent signs.
-/

public section

namespace Cslib.Communication.Lifting

open Finset BitString
open scoped BigOperators

/-- Bitwise addition modulo two on two-bit positions. -/
@[expose] def maskAdd (i j : Fin 4) : Fin 4 := ⟨(i.val ^^^ j.val) % 4, Nat.mod_lt _ (by decide)⟩

/-- Adding the same position twice cancels. -/
private theorem maskAdd_left (i j : Fin 4) : maskAdd i (maskAdd i j) = j := by
  revert i j
  decide

/-- Bitwise addition is symmetric. -/
private theorem maskAdd_comm (i j : Fin 4) : maskAdd i j = maskAdd j i := by
  revert i j
  decide

/-- Average over both positions first and then over the two independent bits. -/
theorem mask_expand (v : Tag → Tag → ℝ) :
    (𝔼 u : Reveal, v (u false) (u true)) =
      𝔼 i, 𝔼 j, 𝔼 s, 𝔼 t, v ⟨i, s⟩ ⟨j, t⟩ := by
  have h : (𝔼 u : Reveal, v (u false) (u true)) = 𝔼 x, 𝔼 y, v x y := by
    rw [← Fintype.expect_prod_type (fun p : Tag × Tag => v p.1 p.2)]
    exact Fintype.expect_equiv (Equiv.boolArrowEquivProd Tag) _ _ (fun _ => rfl)
  rw [h]
  simp only [Tag.expect_eq]
  exact expect_congr rfl fun _ _ => expect_comm _ _ _

private theorem mask_sign_bound (a x y z : ℝ) :
    (𝔼 s : Bool, 𝔼 t : Bool,
      (a + signVal s * x + signVal t * y + signVal s * signVal t * z) ^ 4) ≤
      a ^ 4 + 7 * a ^ 2 * (x ^ 2 + y ^ 2 + z ^ 2) + (x ^ 4 + y ^ 4 + z ^ 4) +
        22 * (x ^ 2 * y ^ 2 + x ^ 2 * z ^ 2 + y ^ 2 * z ^ 2) := by
  simp only [Fintype.expect_bool, signVal_false, signVal_true]
  linarith only [sq_nonneg (a * x - 4 * y * z), sq_nonneg (a * y - 4 * x * z),
    sq_nonneg (a * z - 4 * x * y)]

private theorem expect_maskAdd (f : Fin 4 → ℝ) (i : Fin 4) :
    (𝔼 j, f (maskAdd i j)) = 𝔼 j, f j :=
  Fintype.expect_equiv ⟨maskAdd i, maskAdd i, maskAdd_left i, maskAdd_left i⟩ _ _ fun _ => rfl

private theorem expect_mask_prod (g h : Fin 4 → ℝ) :
    (𝔼 i, 𝔼 j, g j ^ 2 * h (maskAdd i j) ^ 2) = (𝔼 j, g j ^ 2) * (𝔼 j, h j ^ 2) := by
  rw [expect_comm, expect_mul]
  refine expect_congr rfl fun j _ => ?_
  rw [← mul_expect]
  simp only [maskAdd_comm _ j, expect_maskAdd (fun k => h k ^ 2)]

private theorem expect_mask_fourth (f : Fin 4 → ℝ) :
    (𝔼 i, f i ^ 4) ≤ (∑ i, f i ^ 2) ^ 2 / 4 := by
  rw [expect_eq_sum_div_card, card_univ, Fintype.card_fin, Nat.cast_ofNat]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  simpa only [← pow_mul, show 2 * 2 = 4 by rfl] using
    sum_sq_le_sq_sum_of_nonneg (s := univ) (f := fun i => f i ^ 2) (fun i _ => sq_nonneg _)

/-- Fourth moment bound for two independent tags and their bitwise sum. -/
theorem mask_fourth (a : ℝ) (f g h : Fin 4 → ℝ) :
    (𝔼 u : Reveal, (a + signVal (u false).value * f (u false).position +
      signVal (u true).value * g (u true).position +
      signVal (u false).value * signVal (u true).value *
        h (maskAdd (u false).position (u true).position)) ^ 4) ≤
      (a ^ 2 + (7 / 8 : ℝ) * (∑ i, (f i ^ 2 + g i ^ 2 + h i ^ 2))) ^ 2 := by
  rw [mask_expand (fun x y => (a + signVal x.value * f x.position + signVal y.value * g y.position +
    signVal x.value * signVal y.value * h (maskAdd x.position y.position)) ^ 4)]
  refine (expect_le_expect (fun i _ => expect_le_expect fun j _ =>
    mask_sign_bound a (f i) (g j) (h (maskAdd i j)))).trans ?_
  simp only [expect_add_distrib, Fintype.expect_const, ← mul_expect, ← expect_mul,
    expect_maskAdd (fun k => h k ^ 2), expect_maskAdd (fun k => h k ^ 4),
    expect_mask_prod, sum_add_distrib]
  have hf := expect_mask_fourth f
  have hg := expect_mask_fourth g
  have hh := expect_mask_fourth h
  simp only [expect_eq_sum_div_card, card_univ, Fintype.card_fin, Nat.cast_ofNat] at hf hg hh ⊢
  have hp (r s : Fin 4 → ℝ) : 0 ≤ (∑ i, r i ^ 2) * (∑ i, s i ^ 2) := by positivity
  linarith only [hf, hg, hh, hp f g, hp f h, hp g h, sq_nonneg (∑ i, f i ^ 2),
    sq_nonneg (∑ i, g i ^ 2), sq_nonneg (∑ i, h i ^ 2)]

end Cslib.Communication.Lifting
