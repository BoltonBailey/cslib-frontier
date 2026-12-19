/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Data.ZMod.Defs

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.GroupWithZero.Action.Pointwise.Finset
import Mathlib.Algebra.GroupWithZero.Units.Equiv
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Nat.Sqrt
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Pure-`ℤ` Sárközy (2005) and Garaev (2008) Finite-Field Large-Set Pincer

Strictly zero-`Real` (`assert_not_exists Real`), character-free, pure-`ℤ` formalization of the
Sárközy–Garaev large-set incidence and sum–product estimates over finite fields:

* Multiplicative shift-orthogonality (`sum_erase_zero_sq_sum_sub_mul_eq`), exact `a + b = c * d`
  discrepancy (`sarkozy_card_add_eq_mul_sq_le`), sharpened solvability down to non-strict equality
  `q ^ 3 ≤ #A * #B * #C * #D` (`sarkozy_exists_add_eq_mul`), and odd-characteristic sharpness
  (`sarkozy_exists_no_add_eq_mul`).
* Expansion past `|F| / 2` and two-fold full-field covering from `|F| ^ 2 ≤ #A * #B * #C`
  (`card_add_mul_gt_half_and_two_eq_univ`), paired with the `|F| ≡ 3 (mod 4)` quadratic-residue
  obstruction (`exists_card_eq_half_not_zero_mem_add_mul`).
* Garaev's exact zero-slack large-set sum–product inequality (`garaev_sum_product_exact`),
  unrestricted all-field dichotomy (`garaev_sum_product_all`), and matching `< 4 * p * N` extremal
  construction in `ZMod p` for every `1 ≤ N ≤ p` (`garaev_exists_extremal_sum_product`).

## Main results

* `Cslib.Combinatorics.Additive.sum_erase_zero_sq_sum_sub_mul_eq`,
  `Cslib.Combinatorics.Additive.sarkozy_card_add_eq_mul_sq_le`,
  `Cslib.Combinatorics.Additive.sarkozy_exists_add_eq_mul`,
  `Cslib.Combinatorics.Additive.sarkozy_exists_no_add_eq_mul`,
  `Cslib.Combinatorics.Additive.card_add_mul_gt_half_and_two_eq_univ`,
  `Cslib.Combinatorics.Additive.exists_card_eq_half_not_zero_mem_add_mul`,
  `Cslib.Combinatorics.Additive.garaev_sum_product_exact`,
  `Cslib.Combinatorics.Additive.garaev_sum_product_all`,
  `Cslib.Combinatorics.Additive.garaev_exists_extremal_sum_product`.

## References

* M. Z. Garaev, *An explicit sum-product estimate in `𝔽_p`*, Int. Math. Res. Not. (2007).
* M. Z. Garaev, *The sum-product estimate for large subsets of prime fields*, Proc. Amer. Math.
  Soc. (2008).
* A. Sárközy, *On sums and products of residues modulo `p`*, Acta Arith. (2005).
-/

assert_not_exists Real

public section

namespace Cslib.Combinatorics.Additive

open Finset
open scoped BigOperators Pointwise

universe u

/-- **Pure-`ℤ` multiplicative shift-orthogonality identity** over every finite field `F`: for any
zero-sum function `u : F → ℤ` and any `D : Finset F`, summing the squared shift sum
`(∑ d ∈ D, u (x - c * d)) ^ 2` over all nonzero dilates `c ∈ F \ {0}` and `x ∈ F` equals
`#D * (|F| - #D) * ∑ y, u y ^ 2`. -/
theorem sum_erase_zero_sq_sum_sub_mul_eq (F : Type u) [Field F] [Fintype F] [DecidableEq F]
    (D : Finset F) (u : F → ℤ) (hu : ∑ x : F, u x = 0) :
    ∑ c ∈ Finset.univ.erase (0 : F), ∑ x : F, (∑ d ∈ D, u (x - c * d)) ^ 2 =
      (#D : ℤ) * ((Fintype.card F - #D : ℕ) : ℤ) * ∑ y : F, u y ^ 2 := by
  let q : ℤ := Fintype.card F
  have hswap :
      ∑ c ∈ univ.erase (0 : F), ∑ x : F, (∑ d ∈ D, u (x - c * d)) ^ 2 =
        ∑ d₁ ∈ D, ∑ d₂ ∈ D, ∑ y : F, u y * ∑ c ∈ univ.erase (0 : F), u (y + c * (d₁ - d₂)) := by
    simp_rw [sq, sum_mul, mul_sum]
    calc ∑ c ∈ univ.erase (0 : F), ∑ x : F, ∑ d₁ ∈ D, ∑ d₂ ∈ D,
            u (x - c * d₁) * u (x - c * d₂)
        = ∑ c ∈ univ.erase (0 : F), ∑ d₁ ∈ D, ∑ d₂ ∈ D, ∑ x : F,
            u (x - c * d₁) * u (x - c * d₂) := sum_congr rfl fun _ _ => by
            rw [sum_comm]
            exact sum_congr rfl fun _ _ => sum_comm
      _ = ∑ d₁ ∈ D, ∑ d₂ ∈ D, ∑ c ∈ univ.erase (0 : F), ∑ x : F,
            u (x - c * d₁) * u (x - c * d₂) := by
            rw [sum_comm]
            exact sum_congr rfl fun _ _ => sum_comm
      _ = ∑ d₁ ∈ D, ∑ d₂ ∈ D, ∑ c ∈ univ.erase (0 : F), ∑ y : F,
            u y * u (y + c * (d₁ - d₂)) :=
          sum_congr rfl fun d₁ _ => sum_congr rfl fun d₂ _ => sum_congr rfl fun c _ => by
            rw [← Equiv.sum_comp (Equiv.addRight (c * d₁))
              (fun x => u (x - c * d₁) * u (x - c * d₂))]
            refine sum_congr rfl fun y _ => ?_
            change u ((y + c * d₁) - c * d₁) * u ((y + c * d₁) - c * d₂) = _
            rw [add_sub_cancel_right, show y + c * d₁ - c * d₂ = y + c * (d₁ - d₂) by ring]
      _ = ∑ d₁ ∈ D, ∑ d₂ ∈ D, ∑ y : F, ∑ c ∈ univ.erase (0 : F),
            u y * u (y + c * (d₁ - d₂)) :=
          sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm
  have hinner (d₁ d₂ : F) :
      ∑ y : F, u y * ∑ c ∈ univ.erase (0 : F), u (y + c * (d₁ - d₂)) =
        (if d₁ = d₂ then q - 1 else -1) * ∑ y : F, u y ^ 2 := by
    by_cases hd : d₁ = d₂
    · subst hd
      simp only [sub_self, mul_zero, add_zero, sum_const, card_erase_of_mem (mem_univ _),
        card_univ, nsmul_eq_mul, ↓reduceIte, mul_sum]
      refine sum_congr rfl fun y _ => ?_
      rw [Nat.cast_sub Fintype.card_pos, Nat.cast_one]
      dsimp only [q]
      ring
    · simp only [hd, ↓reduceIte, neg_one_mul, ← sum_neg_distrib]
      refine sum_congr rfl fun y _ => ?_
      let e : F ≃ F := (Equiv.mulRight₀ (d₁ - d₂) (sub_ne_zero.2 hd)).trans (Equiv.addLeft y)
      have hadd := add_sum_erase univ (fun c : F => u (e c)) (mem_univ (0 : F))
      rw [(Equiv.sum_comp e u).trans hu, show e 0 = y by simp [e]] at hadd
      have hsum_c : ∑ c ∈ univ.erase (0 : F), u (y + c * (d₁ - d₂)) = -u y := by
        change u y + ∑ c ∈ univ.erase (0 : F), u (y + c * (d₁ - d₂)) = 0 at hadd
        linarith
      rw [hsum_c]
      ring
  rw [hswap]
  simp_rw [hinner, ← sum_mul]
  congr 1
  have hrow (d₁ : F) (hd₁ : d₁ ∈ D) :
      ∑ d₂ ∈ D, (if d₁ = d₂ then q - 1 else (-1 : ℤ)) = q - (#D : ℤ) := by
    have hpt (d₂ : F) : (if d₁ = d₂ then q - 1 else (-1 : ℤ)) =
        (if d₁ = d₂ then q else 0) - 1 := by
      split_ifs <;> ring
    simp_rw [hpt, sum_sub_distrib, sum_ite_eq D d₁ (fun _ => q), ite_eq_left hd₁, sum_const,
      nsmul_eq_mul, mul_one]
  rw [sum_congr rfl hrow, sum_const, nsmul_eq_mul, Nat.cast_sub (card_le_univ D)]

private def balancedIndicator {F : Type u} [Fintype F] [DecidableEq F]
    (S : Finset F) (x : F) : ℤ :=
  if x ∈ S then (Fintype.card F : ℤ) - #S else -(#S : ℤ)

private lemma balancedIndicator_eq {F : Type u} [Fintype F] [DecidableEq F]
    (S : Finset F) (x : F) :
    balancedIndicator S x = (if x ∈ S then (Fintype.card F : ℤ) else 0) - (#S : ℤ) := by
  dsimp only [balancedIndicator]
  split_ifs <;> ring

private lemma sum_balancedIndicator {F : Type u} [Fintype F] [DecidableEq F] (S : Finset F) :
    ∑ x : F, balancedIndicator S x = 0 := by
  simp_rw [balancedIndicator_eq, sum_sub_distrib, sum_ite_mem, univ_inter, sum_const,
    card_univ, nsmul_eq_mul]
  ring

private lemma sum_balancedIndicator_sq {F : Type u} [Fintype F] [DecidableEq F] (S : Finset F) :
    ∑ x : F, balancedIndicator S x ^ 2 =
      (Fintype.card F : ℤ) * (#S : ℤ) * ((Fintype.card F - #S : ℕ) : ℤ) := by
  have hc1 : #(univ.filter fun x : F => x ∈ S) = #S := by rw [filter_mem_eq_inter, univ_inter]
  have hc2 : #(univ.filter fun x : F => x ∉ S) = Fintype.card F - #S := by
    have hpart := card_filter_add_card_filter_not (s := (univ : Finset F)) (p := (· ∈ S))
    rw [hc1, card_univ] at hpart
    omega
  have hsq (x : F) : balancedIndicator S x ^ 2 =
      if x ∈ S then ((Fintype.card F : ℤ) - (#S : ℤ)) ^ 2 else (#S : ℤ) ^ 2 := by
    dsimp only [balancedIndicator]
    split_ifs <;> ring
  simp_rw [hsq, sum_ite, sum_const, nsmul_eq_mul]
  rw [hc1, hc2, Nat.cast_sub (card_le_univ S)]
  ring

private lemma sum_balancedIndicator_mul {F : Type u} [Fintype F] [DecidableEq F]
    (S : Finset F) {ψ : F → ℤ} (hψ : ∑ x : F, ψ x = 0) :
    ∑ x : F, balancedIndicator S x * ψ x = (Fintype.card F : ℤ) * ∑ x ∈ S, ψ x := by
  have hpt (x : F) : balancedIndicator S x * ψ x =
      (if x ∈ S then (Fintype.card F : ℤ) * ψ x else 0) - (#S : ℤ) * ψ x := by
    rw [balancedIndicator_eq]
    split_ifs <;> ring
  simp_rw [hpt, sum_sub_distrib, sum_ite_mem, univ_inter, ← mul_sum, hψ, mul_zero, sub_zero]

private lemma sarkozy_zero_sum_operator_sq_le (F : Type u) [Field F] [Fintype F]
    (A C D : Finset F) (hC0 : (0 : F) ∉ C) (u : F → ℤ) (hu : ∑ x : F, u x = 0) :
    ((Fintype.card F : ℤ) * ∑ a ∈ A, ∑ c ∈ C, ∑ d ∈ D, u (a - c * d)) ^ 2 ≤
      ((Fintype.card F : ℤ) * (#A : ℤ) * ((Fintype.card F - #A : ℕ) : ℤ)) *
        ((#C : ℤ) * (#D : ℤ) * ((Fintype.card F - #D : ℕ) : ℤ) * ∑ x : F, u x ^ 2) := by
  classical
  let ψ : F → ℤ := fun x => ∑ c ∈ C, ∑ d ∈ D, u (x - c * d)
  have hzero : ∑ x : F, ψ x = 0 := by
    simp only [ψ]
    rw [sum_comm]
    refine sum_eq_zero fun c _ => ?_
    rw [sum_comm]
    exact sum_eq_zero fun d _ => (Equiv.sum_comp (Equiv.subRight (c * d)) u).trans hu
  have hψ_cs : ∑ x : F, ψ x ^ 2 ≤
      (#C : ℤ) * ∑ c ∈ univ.erase (0 : F), ∑ x : F, (∑ d ∈ D, u (x - c * d)) ^ 2 := by
    have hx_cs (x : F) : ψ x ^ 2 ≤ (#C : ℤ) * ∑ c ∈ C, (∑ d ∈ D, u (x - c * d)) ^ 2 := by
      simpa only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, ψ] using
        sum_mul_sq_le_sq_mul_sq C (fun _ => (1 : ℤ)) (fun c => ∑ d ∈ D, u (x - c * d))
    calc ∑ x : F, ψ x ^ 2
        ≤ ∑ x : F, (#C : ℤ) * ∑ c ∈ C, (∑ d ∈ D, u (x - c * d)) ^ 2 :=
          sum_le_sum fun x _ => hx_cs x
      _ = (#C : ℤ) * ∑ c ∈ C, ∑ x : F, (∑ d ∈ D, u (x - c * d)) ^ 2 := by
          rw [← mul_sum, sum_comm]
      _ ≤ (#C : ℤ) * ∑ c ∈ univ.erase (0 : F), ∑ x : F, (∑ d ∈ D, u (x - c * d)) ^ 2 :=
          mul_le_mul_of_nonneg_left
            (sum_le_sum_of_subset_of_nonneg
              (fun c hc => mem_erase.2 ⟨fun h0 => hC0 (h0 ▸ hc), mem_univ c⟩)
              fun _ _ _ => sum_nonneg fun _ _ => sq_nonneg _)
            (Int.natCast_nonneg _)
  have hcs := sum_mul_sq_le_sq_mul_sq univ (balancedIndicator A) ψ
  rw [sum_balancedIndicator_mul A hzero, sum_balancedIndicator_sq] at hcs
  rw [sum_erase_zero_sq_sum_sub_mul_eq F D u hu] at hψ_cs
  refine hcs.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  simpa only [mul_assoc] using hψ_cs

/-- **Pure-`ℤ` Sárközy `a + b = c * d` discrepancy inequality** over every finite field `F`. -/
theorem sarkozy_card_add_eq_mul_sq_le (F : Type u) [Field F] [Fintype F] [DecidableEq F]
    (A B C D : Finset F) (hC0 : (0 : F) ∉ C) :
    (((Fintype.card F *
        ∑ ab ∈ A ×ˢ B, #{cd ∈ C ×ˢ D | ab.fst + ab.snd = cd.fst * cd.snd} : ℕ) : ℤ) -
      (#A * #B * #C * #D : ℤ)) ^ 2 ≤
      ((#A * (Fintype.card F - #A) * #B * (Fintype.card F - #B) *
        #C * #D * (Fintype.card F - #D) : ℕ) : ℤ) := by
  let q : ℤ := Fintype.card F
  let N : ℕ := ∑ ab ∈ A ×ˢ B, #{cd ∈ C ×ˢ D | ab.fst + ab.snd = cd.fst * cd.snd}
  have hN_eq :
      ∑ a ∈ A, ∑ c ∈ C, ∑ d ∈ D, (if a - c * d ∈ -B then (1 : ℤ) else 0) = (N : ℤ) := by
    have h1 (a c d : F) :
        (if a - c * d ∈ -B then (1 : ℤ) else 0) =
          ∑ b ∈ B, if a + b = c * d then (1 : ℤ) else 0 := by
      have hiff (b : F) : (a + b = c * d) ↔ (b = -(a - c * d)) :=
        ⟨fun h => by linear_combination h, fun h => by linear_combination h⟩
      simp_rw [hiff, sum_ite_eq' B (-(a - c * d)) (fun _ => (1 : ℤ))]
      simp
    simp_rw [h1]
    rw [sum_congr rfl fun _ _ => by rw [sum_congr rfl fun _ _ => sum_comm, sum_comm],
      sum_congr rfl fun a _ => sum_congr rfl fun b _ => (sum_product (s := C) (t := D)
        (f := fun cd : F × F => if a + b = cd.1 * cd.2 then (1 : ℤ) else 0)).symm]
    simp only [N, Nat.cast_sum, sum_product, sum_boole]
  have hsum_u : ∑ a ∈ A, ∑ c ∈ C, ∑ d ∈ D, balancedIndicator (-B) (a - c * d) =
      q * (N : ℤ) - (#A * #B * #C * #D : ℤ) := by
    have hpt (a c d : F) : balancedIndicator (-B) (a - c * d) =
        q * (if a - c * d ∈ -B then (1 : ℤ) else 0) - (#B : ℤ) := by
      rw [balancedIndicator_eq, card_neg]
      split_ifs <;> ring
    simp_rw [hpt, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
    rw [hN_eq]
    ring
  have hop := sarkozy_zero_sum_operator_sq_le F A C D hC0 (balancedIndicator (-B))
    (sum_balancedIndicator (-B))
  rw [hsum_u, sum_balancedIndicator_sq, card_neg] at hop
  refine le_of_mul_le_mul_left ?_ (pow_pos (Int.natCast_pos.2 Fintype.card_pos) 2 : (0 : ℤ) < q ^ 2)
  calc q ^ 2 * (((Fintype.card F * N : ℕ) : ℤ) - (#A * #B * #C * #D : ℤ)) ^ 2
      = (q * (q * (N : ℤ) - (#A * #B * #C * #D : ℤ))) ^ 2 := by
        simp only [q, Nat.cast_mul]
        ring
    _ ≤ (q * (#A : ℤ) * ((Fintype.card F - #A : ℕ) : ℤ)) *
          ((#C : ℤ) * (#D : ℤ) * ((Fintype.card F - #D : ℕ) : ℤ) *
            (q * (#B : ℤ) * ((Fintype.card F - #B : ℕ) : ℤ))) := hop
    _ = q ^ 2 * ((#A * (Fintype.card F - #A) * #B * (Fintype.card F - #B) *
          #C * #D * (Fintype.card F - #D) : ℕ) : ℤ) := by
        simp only [Nat.cast_mul]
        ring

private lemma sarkozy_zero_free_bound (F : Type u) [Field F] [Fintype F]
    {A B C D : Finset F} (hC0 : (0 : F) ∉ C)
    (hno : ∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ C, ∀ d ∈ D, a + b ≠ c * d) :
    #A * #B * #C * #D ≤ (Fintype.card F - #A) * (Fintype.card F - #B) * (Fintype.card F - #D) := by
  classical
  rcases Nat.eq_zero_or_pos (#A * #B * #C * #D) with hzero | hpos
  · exact hzero.symm ▸ Nat.zero_le _
  have hN0 : ∑ ab ∈ A ×ˢ B, #{cd ∈ C ×ˢ D | ab.fst + ab.snd = cd.fst * cd.snd} = 0 :=
    sum_eq_zero fun ab hab => card_eq_zero.2 <| eq_empty_iff_forall_notMem.2 fun cd hcd =>
      let ⟨hcd', heq⟩ := mem_filter.1 hcd
      hno ab.1 (mem_product.1 hab).1 ab.2 (mem_product.1 hab).2
        cd.1 (mem_product.1 hcd').1 cd.2 (mem_product.1 hcd').2 heq
  have hsq := sarkozy_card_add_eq_mul_sq_le F A B C D hC0
  rw [hN0, mul_zero, Nat.cast_zero, zero_sub, neg_sq] at hsq
  have hnat : (#A * #B * #C * #D) ^ 2 ≤ #A * (Fintype.card F - #A) * #B *
      (Fintype.card F - #B) * #C * #D * (Fintype.card F - #D) := by exact_mod_cast hsq
  exact Nat.le_of_mul_le_mul_right (by linarith) hpos

/-- **Sharpened all-field Sárközy solvability of `a + b = c * d`** down to `q ^ 3 ≤ ∏ #`. -/
theorem sarkozy_exists_add_eq_mul (F : Type u) [Field F] [Fintype F]
    {A B C D : Finset F} (hcard : Fintype.card F ^ 3 ≤ #A * #B * #C * #D) :
    ∃ a ∈ A, ∃ b ∈ B, ∃ c ∈ C, ∃ d ∈ D, a + b = c * d := by
  classical
  by_contra hno
  push Not at hno
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hprod_pos : 0 < #A * #B * #C * #D := (pow_pos Fintype.card_pos 3).trans_le hcard
  have hA_pos : 0 < #A := Nat.pos_of_ne_zero fun h => by simp [h] at hprod_pos
  have hB_pos : 0 < #B := Nat.pos_of_ne_zero fun h => by simp [h] at hprod_pos
  have hC_pos : 0 < #C := Nat.pos_of_ne_zero fun h => by simp [h] at hprod_pos
  have hD_pos : 0 < #D := Nat.pos_of_ne_zero fun h => by simp [h] at hprod_pos
  have hzero_free : ∀ {C₁ D₁ : Finset F}, (0 : F) ∉ C₁ →
      (∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ C₁, ∀ d ∈ D₁, a + b ≠ c * d) →
      Fintype.card F ^ 3 ≤ #A * #B * #C₁ * #D₁ → False := fun {C₁ D₁} hC₁0 hno₁ hcard₁ => by
    have hle := sarkozy_zero_free_bound F hC₁0 hno₁
    have h1 : (Fintype.card F - #A) * (Fintype.card F - #B) * (Fintype.card F - #D₁) ≤
        (Fintype.card F - #A) * Fintype.card F * Fintype.card F :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) (Nat.sub_le _ _)
    have h2 := Nat.mul_lt_mul_of_pos_right
      (Nat.mul_lt_mul_of_pos_right (by omega : Fintype.card F - #A < Fintype.card F)
        (Fintype.card_pos (α := F))) (Fintype.card_pos (α := F))
    linarith [show Fintype.card F * Fintype.card F * Fintype.card F = Fintype.card F ^ 3 by ring]
  by_cases hC0 : (0 : F) ∉ C
  · exact hzero_free hC0 hno hcard
  · push Not at hC0
    by_cases hD0 : (0 : F) ∉ D
    · exact hzero_free hD0
        (fun a ha b hb d hd c hc => by
          rw [mul_comm]
          exact hno a ha b hb c hc d hd)
        (by simpa [mul_assoc, mul_comm, mul_left_comm] using hcard)
    · push Not at hD0
      have hdisj : Disjoint A (-B) := disjoint_left.2 fun a ha hneg => by
        obtain ⟨b, hb, hba⟩ := mem_neg.1 hneg
        exact hno a ha b hb 0 hC0 0 hD0 (by rw [← hba, neg_add_cancel, mul_zero])
      have hAB_le : #A + #B ≤ Fintype.card F := by
        have h := card_le_univ (A ∪ -B)
        rwa [card_union_of_disjoint hdisj, card_neg] at h
      have hle := sarkozy_zero_free_bound F (notMem_erase 0 C)
        (fun a ha b hb c hc d hd => hno a ha b hb c (mem_of_mem_erase hc) d hd)
      rw [card_erase_of_mem hC0] at hle
      have hident : ((Fintype.card F - #A) * (Fintype.card F - #B) * (Fintype.card F - #D) +
          #A * #B * #D : ℕ) < Fintype.card F ^ 3 := by
        zify [card_le_univ A, card_le_univ B, card_le_univ D] at hq2 hA_pos hB_pos hD_pos hAB_le ⊢
        have h1 : (0 : ℤ) ≤ (Fintype.card F : ℤ) * #D * ((Fintype.card F : ℤ) - #A - #B) :=
          mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
        have h2 : (0 : ℤ) < (Fintype.card F : ℤ) *
            ((Fintype.card F : ℤ) * #A + #B * ((Fintype.card F : ℤ) - #A)) :=
          mul_pos (by linarith) (by nlinarith)
        linarith [show ((Fintype.card F : ℤ) - #A) * ((Fintype.card F : ℤ) - #B) *
            ((Fintype.card F : ℤ) - #D) + (#A : ℤ) * #B * #D = (Fintype.card F : ℤ) ^ 3 -
              (Fintype.card F : ℤ) * ((Fintype.card F : ℤ) * #A +
                #B * ((Fintype.card F : ℤ) - #A)) -
              (Fintype.card F : ℤ) * #D * ((Fintype.card F : ℤ) - #A - #B) by ring]
      have hsplit : #A * #B * #C * #D = #A * #B * (#C - 1) * #D + #A * #B * #D := by
        conv_lhs => rw [← Nat.sub_add_cancel hC_pos]
        ring
      omega

private lemma card_nonzero_squares (F : Type u) [Field F] [Fintype F] [DecidableEq F]
    (hchar : ringChar F ≠ 2) :
    let H : Finset F := Finset.univ.filter fun x : F => x ≠ 0 ∧ IsSquare x
    2 * #H = Fintype.card F - 1 := by
  classical
  intro H
  have hsum := quadraticChar_sum_zero (F := F) hchar
  rw [← add_sum_erase _ _ (mem_univ (0 : F)), MulChar.map_zero, zero_add] at hsum
  have hpt (a : F) (ha : a ∈ univ.erase (0 : F)) :
      quadraticChar F a = (if a ∈ H then (2 : ℤ) else 0) - 1 := by
    have ha0 : a ≠ 0 := ne_of_mem_erase ha
    by_cases hsq : IsSquare a
    · simp [H, ha0, hsq, (quadraticChar_one_iff_isSquare ha0).2 hsq]
    · simp [H, ha0, hsq, quadraticChar_neg_one_iff_not_isSquare.2 hsq]
  have hinter : univ.erase (0 : F) ∩ H = H := inter_eq_right.2 fun x hx =>
    mem_erase.2 ⟨(mem_filter.1 hx).2.1, mem_univ x⟩
  rw [sum_congr rfl hpt, sum_sub_distrib, sum_ite_mem, hinter, sum_const, sum_const,
    card_erase_of_mem (mem_univ _), card_univ, nsmul_eq_mul, nsmul_eq_mul, mul_one] at hsum
  omega

/-- **Sharpness of Sárközy's `q ^ 3` threshold** over every odd-characteristic finite field `F`. -/
theorem sarkozy_exists_no_add_eq_mul (F : Type u) [Field F] [Fintype F]
    (hchar : ringChar F ≠ 2) :
    ∃ A B C D : Finset F,
      8 * (#A * #B * #C * #D) = (Fintype.card F - 1) ^ 2 * (Fintype.card F + 1) ∧
      ∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ C, ∀ d ∈ D, a + b ≠ c * d := by
  classical
  let H : Finset F := univ.filter fun x : F => x ≠ 0 ∧ IsSquare x
  have hH : 2 * #H = Fintype.card F - 1 := card_nonzero_squares F hchar
  let B : Finset F := univ \ H
  have hB : 2 * #B = Fintype.card F + 1 := by
    have hcard := card_sdiff_add_card_eq_card (subset_univ H)
    rw [card_univ] at hcard
    have hq1 : 1 ≤ Fintype.card F := Fintype.card_pos
    change 2 * #(univ \ H) = Fintype.card F + 1
    omega
  refine ⟨{0}, B, H, H, ?_, fun a ha b hb c hc d hd heq => ?_⟩
  · calc 8 * (#({0} : Finset F) * #B * #H * #H) = (2 * #H) ^ 2 * (2 * #B) := by
          rw [card_singleton]
          ring
      _ = (Fintype.card F - 1) ^ 2 * (Fintype.card F + 1) := by rw [hH, hB]
  · rw [mem_singleton.1 ha, zero_add] at heq
    have hc' := (mem_filter.1 hc).2
    have hd' := (mem_filter.1 hd).2
    exact (mem_sdiff.1 hb).2 (mem_filter.2
      ⟨mem_univ b, heq ▸ mul_ne_zero hc'.1 hd'.1, heq ▸ hc'.2.mul hd'.2⟩)

private lemma add_sub_eq_univ_of_card_gt_half {F : Type u} [AddCommGroup F] [Fintype F]
    [DecidableEq F] {S : Finset F} (hS : Fintype.card F < 2 * #S) :
    S + S = univ ∧ S - S = univ := by
  have hhit (f : F → F) (hf : Function.Injective f) : ∃ x ∈ S, ∃ y ∈ S, f y = x := by
    obtain ⟨x, hxS, hxImg⟩ := not_disjoint_iff.1 fun hd => by
      have hle := card_le_univ (S ∪ S.image f)
      rw [card_union_of_disjoint hd, card_image_of_injective S hf] at hle
      omega
    obtain ⟨y, hyS, hyx⟩ := mem_image.1 hxImg
    exact ⟨x, hxS, y, hyS, hyx⟩
  refine ⟨eq_univ_iff_forall.2 fun z => ?_, eq_univ_iff_forall.2 fun z => ?_⟩
  · obtain ⟨x, hxS, y, hyS, hyx⟩ := hhit (z - ·) sub_right_injective
    exact (show x + y = z by rw [← hyx, sub_add_cancel]) ▸ add_mem_add hxS hyS
  · obtain ⟨x, hxS, y, hyS, hyx⟩ := hhit (· + z) (add_left_injective z)
    exact (show x - y = z by rw [← hyx, add_sub_cancel_left]) ▸ sub_mem_sub hxS hyS

/-- **Sum-product expansion past `|F| / 2` and two-fold full-field covering** from
`|F| ^ 2 ≤ #A * #B * #C`. -/
theorem card_add_mul_gt_half_and_two_eq_univ (F : Type u) [Field F] [Fintype F] [DecidableEq F]
    {A B C : Finset F} (hcard : Fintype.card F ^ 2 ≤ #A * #B * #C) :
    Fintype.card F < 2 * #(A + B * C) ∧
      (A + B * C) + (A + B * C) = univ ∧ (A + B * C) - (A + B * C) = univ := by
  let S : Finset F := A + B * C
  have hA_le : #A ≤ Fintype.card F := card_le_univ A
  have hC_le : #C ≤ Fintype.card F := card_le_univ C
  have hprod_pos : 0 < #A * #B * #C := (pow_pos Fintype.card_pos 2).trans_le hcard
  have hA_pos : 0 < #A := Nat.pos_of_ne_zero fun h => by simp [h] at hprod_pos
  have hB_pos : 0 < #B := Nat.pos_of_ne_zero fun h => by simp [h] at hprod_pos
  have hC_pos : 0 < #C := Nat.pos_of_ne_zero fun h => by simp [h] at hprod_pos
  have hS_gt : Fintype.card F < 2 * #S := by
    rcases hA_le.eq_or_lt with hAq | hA_lt
    · obtain ⟨b, hb⟩ := card_pos.1 hB_pos
      obtain ⟨c, hc⟩ := card_pos.1 hC_pos
      have hSuniv : S = univ := eq_univ_iff_forall.2 fun x => by
        simpa [S, eq_univ_of_card A hAq] using
          add_mem_add (mem_univ (x - b * c)) (mul_mem_mul hb hc)
      rw [hSuniv, card_univ]
      linarith [Fintype.card_pos (α := F)]
    · have hB_ge2 : 2 ≤ #B := by
        by_contra h
        have := Nat.mul_le_mul (Nat.mul_le_mul_left #A (by omega : #B ≤ 1)) hC_le
        nlinarith
      let B₀ : Finset F := B.erase 0
      have hB₀_ge : #B - 1 ≤ #B₀ := pred_card_le_card_erase
      rcases hC_le.eq_or_lt with hCq | hC_lt
      · obtain ⟨a, ha⟩ := card_pos.1 hA_pos
        obtain ⟨b, hb₀⟩ := card_pos.1 (by omega : 0 < #B₀)
        have hSuniv : S = univ := eq_univ_iff_forall.2 fun x =>
          (show a + b * (b⁻¹ * (x - a)) = x by
            rw [← mul_assoc, mul_inv_cancel₀ (ne_of_mem_erase hb₀), one_mul, add_sub_cancel]) ▸
            add_mem_add ha (mul_mem_mul (mem_of_mem_erase hb₀)
              (eq_univ_of_card C hCq ▸ mem_univ _))
        rw [hSuniv, card_univ]
        linarith [Fintype.card_pos (α := F)]
      · by_contra hle
        have hS_pos : 0 < #S :=
          ((card_pos.1 hA_pos).add ((card_pos.1 hB_pos).mul (card_pos.1 hC_pos))).card_pos
        have hno : ∀ a ∈ A, ∀ t ∈ -(univ \ S), ∀ b ∈ B₀, ∀ d ∈ -C, a + t ≠ b * d :=
          fun a ha t ht b hb d hd heq => by
            obtain ⟨y, hy, rfl⟩ := mem_neg.1 ht
            obtain ⟨c, hc, rfl⟩ := mem_neg.1 hd
            exact (mem_sdiff.1 hy).2 ((show y = a + b * c by linear_combination -heq) ▸
              add_mem_add ha (mul_mem_mul (mem_of_mem_erase hb) hc))
        have hbound := sarkozy_zero_free_bound F (notMem_erase 0 B) hno
        rw [card_neg, card_neg, card_sdiff_of_subset (subset_univ S), card_univ,
          Nat.sub_sub_self (card_le_univ S)] at hbound
        have hABC₀ : #A * #B₀ * #C ≤ (Fintype.card F - #A) * (Fintype.card F - #C) :=
          Nat.le_of_mul_le_mul_left (by
            have := Nat.mul_le_mul_right (#A * #B₀ * #C) (by omega : #S ≤ Fintype.card F - #S)
            change #A * (Fintype.card F - #S) * #B₀ * #C ≤ _ at hbound
            linarith) hS_pos
        have h1 : #A * #B * #C ≤ #A * #B₀ * #C + #A * #C :=
          (Nat.mul_le_mul_right #C (Nat.mul_le_mul_left #A (by omega : #B ≤ #B₀ + 1))).trans_eq
            (by ring)
        have h2 : ((Fintype.card F - #A) * (Fintype.card F - #C) + #A * #C : ℕ) <
            Fintype.card F ^ 2 := by
          zify [hA_le, hC_le] at hA_pos hC_pos hA_lt hC_lt ⊢
          nlinarith
        omega
  exact ⟨hS_gt, add_sub_eq_univ_of_card_gt_half hS_gt⟩

/-- **Quadratic-residue obstruction** over every finite field `F` with `|F| % 4 = 3`. -/
theorem exists_card_eq_half_not_zero_mem_add_mul (F : Type u) [Field F] [Fintype F] [DecidableEq F]
    (hmod : Fintype.card F % 4 = 3) :
    ∃ H : Finset F, 2 * #H = Fintype.card F - 1 ∧ (0 : F) ∉ H + H * H := by
  classical
  have hchar : ringChar F ≠ 2 := fun h2 => by
    have := FiniteField.even_card_of_char_two h2
    omega
  let H : Finset F := univ.filter fun x : F => x ≠ 0 ∧ IsSquare x
  refine ⟨H, card_nonzero_squares F hchar, fun h0 => ?_⟩
  obtain ⟨h₁, hh₁, w, hw, hsum⟩ := mem_add.1 h0
  obtain ⟨h₂, hh₂, h₃, hh₃, rfl⟩ := mem_mul.1 hw
  have h1' := (mem_filter.1 hh₁).2
  have h2' := (mem_filter.1 hh₂).2
  have h3' := (mem_filter.1 hh₃).2
  have hneg1_sq : IsSquare (-1 : F) := by
    have hEq : (-1 : F) = h₂ * h₃ * h₁⁻¹ := by
      rw [show h₂ * h₃ = -h₁ by linear_combination hsum, neg_mul, mul_inv_cancel₀ h1'.1]
    exact hEq ▸ (h2'.2.mul h3'.2).mul h1'.2.inv
  exact FiniteField.isSquare_neg_one_iff.1 hneg1_sq hmod

/-- **Garaev's exact zero-slack large-set sum–product inequality** over every finite field `F`. -/
theorem garaev_sum_product_exact (F : Type u) [Field F] [Fintype F] [DecidableEq F]
    (A : Finset F) (h0 : (0 : F) ∉ A) (hle : #(A + A) * #(A * A) ≤ Fintype.card F * #A) :
    #A ^ 2 * (Fintype.card F * #A - #(A + A) * #(A * A)) ^ 2 ≤
      (Fintype.card F - #A) * #(A + A) * (Fintype.card F - #(A + A)) *
        #(A * A) * (Fintype.card F - #(A * A)) := by
  rcases hle.eq_or_lt with heq | hlt
  · simp [heq]
  have hA_pos : 0 < #A := Nat.pos_of_ne_zero fun h => by
    rw [h, mul_zero] at hlt
    exact Nat.not_lt_zero _ hlt
  have hC0 : (0 : F) ∉ A⁻¹ := fun h => by
    obtain ⟨a, ha, ha0⟩ := mem_inv.1 h
    exact h0 ((inv_eq_zero.1 ha0) ▸ ha)
  let N : ℕ :=
    ∑ ab ∈ (A + A) ×ˢ (-A), #{cd ∈ A⁻¹ ×ˢ (A * A) | ab.fst + ab.snd = cd.fst * cd.snd}
  have hN_ge : #A ^ 3 ≤ N := by
    let S : Finset ((F × F) × (F × F)) :=
      (((A + A) ×ˢ (-A)) ×ˢ (A⁻¹ ×ˢ (A * A))).filter fun p => p.1.1 + p.1.2 = p.2.1 * p.2.2
    have hS_eq : #S = N := by
      dsimp only [S, N]
      rw [card_filter, sum_product]
      exact sum_congr rfl fun _ _ => (card_filter _ _).symm
    rw [← hS_eq, show #A ^ 3 = #(A ×ˢ (A ×ˢ A)) by
      rw [card_product, card_product]
      ring]
    refine card_le_card_of_injOn
      (fun t : F × (F × F) => ((t.1 + t.2.1, -t.1), (t.2.2⁻¹, t.2.2 * t.2.1))) ?_ ?_
    · intro t ht
      rcases mem_product.1 ht with ⟨ha₁, ht2⟩
      rcases mem_product.1 ht2 with ⟨ha₂, hc⟩
      refine mem_filter.2 ⟨mem_product.2
        ⟨mem_product.2 ⟨add_mem_add ha₁ ha₂, neg_mem_neg ha₁⟩,
         mem_product.2 ⟨inv_mem_inv hc, mul_mem_mul hc ha₂⟩⟩, ?_⟩
      dsimp only
      rw [← mul_assoc, inv_mul_cancel₀ (fun h => h0 (h ▸ hc)), one_mul]
      ring
    · intro t₁ _ t₂ _ heq
      have h1 : t₁.1 = t₂.1 := neg_injective (congrArg (fun p => p.1.2) heq)
      have h2 : t₁.2.1 = t₂.2.1 := by simpa [h1] using congrArg (fun p => p.1.1) heq
      exact Prod.ext h1 (Prod.ext h2 (inv_injective (congrArg (fun p => p.2.1) heq)))
  have hsq := sarkozy_card_add_eq_mul_sq_le F (A + A) (-A) A⁻¹ (A * A) hC0
  rw [card_neg, card_inv] at hsq
  have hdiff_le : ((#A : ℤ) ^ 2 * ((Fintype.card F * #A - #(A + A) * #(A * A) : ℕ) : ℤ)) ≤
      ((Fintype.card F * N : ℕ) : ℤ) - (#(A + A) * #A * #A * #(A * A) : ℤ) := by
    have hqN : (Fintype.card F : ℤ) * (#A : ℤ) ^ 3 ≤ (Fintype.card F : ℤ) * (N : ℤ) := by
      exact_mod_cast Nat.mul_le_mul_left (Fintype.card F) hN_ge
    rw [Nat.cast_sub hlt.le, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul]
    linarith
  have hsq_le := (pow_le_pow_left₀ (by positivity) hdiff_le 2).trans hsq
  have hnat : (#A ^ 2 * (Fintype.card F * #A - #(A + A) * #(A * A))) ^ 2 ≤
      #(A + A) * (Fintype.card F - #(A + A)) * #A * (Fintype.card F - #A) *
        #A * #(A * A) * (Fintype.card F - #(A * A)) := by
    exact_mod_cast hsq_le
  exact Nat.le_of_mul_le_mul_right (by linarith) (by positivity : 0 < #A ^ 2)

private lemma garaev_sum_product_ne_zero (F : Type u) [Field F] [Fintype F] [DecidableEq F]
    (A : Finset F) (h0 : (0 : F) ∉ A) :
    Fintype.card F * #A ≤ 2 * #(A + A) * #(A * A) ∨
      #A ^ 4 ≤ 4 * Fintype.card F * #(A + A) * #(A * A) := by
  by_cases h1 : Fintype.card F * #A ≤ 2 * #(A + A) * #(A * A)
  · exact Or.inl h1
  · right
    have hgt : 2 * (#(A + A) * #(A * A)) < Fintype.card F * #A := by
      rw [← mul_assoc]
      exact Nat.lt_of_not_ge h1
    have hex := garaev_sum_product_exact F A h0 (by omega)
    have hhalf : Fintype.card F * #A ≤ 2 * (Fintype.card F * #A - #(A + A) * #(A * A)) := by omega
    have hsq : Fintype.card F ^ 2 * #A ^ 4 ≤
        4 * (#A ^ 2 * (Fintype.card F * #A - #(A + A) * #(A * A)) ^ 2) := by
      have := Nat.mul_le_mul_left (#A ^ 2) (Nat.pow_le_pow_left hhalf 2)
      linarith
    have hrhs : (Fintype.card F - #A) * #(A + A) * (Fintype.card F - #(A + A)) *
        #(A * A) * (Fintype.card F - #(A * A)) ≤ Fintype.card F ^ 3 * #(A + A) * #(A * A) := by
      have := Nat.sub_le (Fintype.card F) #A
      have := Nat.sub_le (Fintype.card F) #(A + A)
      have := Nat.sub_le (Fintype.card F) #(A * A)
      calc (Fintype.card F - #A) * #(A + A) * (Fintype.card F - #(A + A)) *
              #(A * A) * (Fintype.card F - #(A * A))
          ≤ Fintype.card F * #(A + A) * Fintype.card F * #(A * A) * Fintype.card F := by gcongr
        _ = Fintype.card F ^ 3 * #(A + A) * #(A * A) := by ring
    have htot := hsq.trans (Nat.mul_le_mul_left 4 (hex.trans hrhs))
    exact Nat.le_of_mul_le_mul_right (by linarith) (by positivity : 0 < Fintype.card F ^ 2)

/-- **Unrestricted all-field Garaev sum–product dichotomy** for every `A : Finset F`. -/
theorem garaev_sum_product_all (F : Type u) [Field F] [Fintype F] [DecidableEq F]
    (A : Finset F) :
    Fintype.card F * #A ≤ 3 * #(A + A) * #(A * A) ∨
      #A ^ 4 ≤ 9 * Fintype.card F * #(A + A) * #(A * A) := by
  by_cases hsmall : #A ≤ 9
  · right
    rcases A.eq_empty_or_nonempty with rfl | hAne
    · simp
    · by_cases h1 : #A = 1
      · obtain ⟨a, rfl⟩ := card_eq_one.1 h1
        have hq : 1 ≤ Fintype.card F := Fintype.card_pos
        simp only [card_singleton, one_pow, singleton_add_singleton, singleton_mul_singleton,
          mul_one]
        omega
      · have hpred : #A - 1 ≤ #(A.erase 0) := pred_card_le_card_erase
        obtain ⟨a, ha_er⟩ := card_pos.1 (by have := hAne.card_pos; omega : 0 < #(A.erase 0))
        have hS : #A ≤ #(A + A) := A.card_le_card_add_left hAne
        have hP : #A ≤ #(A * A) := by
          rw [← card_image_of_injective A (mul_right_injective₀ (ne_of_mem_erase ha_er))]
          exact card_le_card fun _ hz => by
            obtain ⟨b, hb, rfl⟩ := mem_image.1 hz
            exact mul_mem_mul (mem_of_mem_erase ha_er) hb
        have hq : #A ≤ Fintype.card F := card_le_univ A
        calc #A ^ 4 = #A * #A * #A * #A := by ring
          _ ≤ 9 * Fintype.card F * #(A + A) * #(A * A) := by gcongr
  · let A₀ : Finset F := A.erase 0
    have hsub : A₀ ⊆ A := erase_subset 0 A
    have hS_le : #(A₀ + A₀) ≤ #(A + A) := card_le_card (add_subset_add hsub hsub)
    have hP_le : #(A₀ * A₀) ≤ #(A * A) := card_le_card (mul_subset_mul hsub hsub)
    have hpred : #A - 1 ≤ #A₀ := pred_card_le_card_erase
    rcases garaev_sum_product_ne_zero F A₀ (notMem_erase 0 A) with h1 | h2
    · left
      have h1' : Fintype.card F * #A₀ ≤ 2 * #(A + A) * #(A * A) := h1.trans (by gcongr)
      have := Nat.mul_le_mul_left (Fintype.card F) (by omega : 2 * #A ≤ 3 * #A₀)
      linarith
    · right
      have h2' : #A₀ ^ 4 ≤ 4 * (Fintype.card F * (#(A + A) * #(A * A))) := by
        rw [← mul_assoc, ← mul_assoc]
        exact h2.trans (by gcongr)
      have h4 : 1296 * #A ^ 4 ≤ 2401 * #A₀ ^ 4 := by
        simpa [mul_pow] using Nat.pow_le_pow_left (by omega : 6 * #A ≤ 7 * #A₀) 4
      rw [mul_assoc, mul_assoc]
      omega

@[to_additive]
private lemma card_mul_le_of_subset_image_range {α : Type*} [Mul α] [DecidableEq α]
    {L : ℕ} {A : Finset α} {f h : ℕ → α}
    (hA : A ⊆ (range L).image f) (hop : ∀ a b, f a * f b = h (a + b)) :
    #(A * A) ≤ 2 * L - 1 := by
  refine (card_le_card (t := (range (2 * L - 1)).image h) fun z hz => ?_).trans
    (card_image_le.trans_eq (card_range _))
  obtain ⟨_, hx, _, hy, rfl⟩ := mem_mul.1 hz
  obtain ⟨a, ha, rfl⟩ := mem_image.1 (hA hx)
  obtain ⟨b, hb, rfl⟩ := mem_image.1 (hA hy)
  rw [mem_range] at ha hb
  exact mem_image.2 ⟨a + b, mem_range.2 (by omega), (hop a b).symm⟩

private lemma card_fiber_mul_inv_le_card_inter {F : Type u} [Field F] [DecidableEq F]
    {I J : Finset F} (hI0 : (0 : F) ∉ I) (hJ0 : (0 : F) ∉ J) (t : F) :
    #{q ∈ I ×ˢ J | q.1 * q.2⁻¹ = t} ≤ #(I ∩ t • J) :=
  card_le_card_of_injOn Prod.fst (fun q hq => by
    obtain ⟨hmem, heq⟩ := mem_filter.1 hq
    obtain ⟨hqI, hqJ⟩ := mem_product.1 hmem
    refine mem_inter.2 ⟨hqI, mem_smul_finset.2 ⟨q.2, hqJ, ?_⟩⟩
    rw [smul_eq_mul, ← heq, mul_assoc, inv_mul_cancel₀ (fun h => hJ0 (h ▸ hqJ)), mul_one])
  fun q₁ hq₁ q₂ hq₂ hfst => Prod.ext hfst <| inv_injective <|
    mul_left_cancel₀ (fun h => hI0 (h ▸ (mem_product.1 (mem_filter.1 hq₁).1).1))
      ((mem_filter.1 hq₁).2.trans (hfst ▸ (mem_filter.1 hq₂).2).symm)

/-- **Garaev's matching extremal sum–product construction in `ZMod p`** for every `1 ≤ N ≤ p`. -/
theorem garaev_exists_extremal_sum_product {p : ℕ} [Fact p.Prime] {N : ℕ}
    (hN1 : 1 ≤ N) (hNp : N ≤ p) :
    ∃ A : Finset (ZMod p), #A = N ∧ (N < p → (0 : ZMod p) ∉ A) ∧
      max (#(A + A)) (#(A * A)) ^ 2 < 4 * p * N := by
  have hp : p.Prime := Fact.out
  rcases hNp.eq_or_lt with rfl | hNlt
  · exact ⟨univ, by simp [ZMod.card], fun h => absurd h (lt_irrefl _),
      (Nat.pow_le_pow_left (max_le (by simp [ZMod.card]) (by simp [ZMod.card]) : _ ≤ N) 2).trans_lt
        (by nlinarith only [hp.two_le])⟩
  · let s : ℕ := Nat.sqrt ((p - 1) * (N - 1))
    let L : ℕ := s + 1
    have hp2 : 2 ≤ p := hp.two_le
    have hL_le : L ≤ p - 1 := Nat.succ_le_of_lt <| Nat.sqrt_lt'.2 <|
      sq (p - 1) ▸ Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    let I : Finset (ZMod p) := (range L).image fun k => ((k + 1 : ℕ) : ZMod p)
    have hI_card : #I = L := (card_image_of_injOn fun a ha b hb heq => by
      rw [mem_coe, mem_range] at ha hb
      have hmod := (ZMod.natCast_eq_natCast_iff' _ _ p).1 heq
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
      omega).trans (card_range L)
    have hI0 : (0 : ZMod p) ∉ I := fun h0 => by
      obtain ⟨k, hk, hk0⟩ := mem_image.1 h0
      exact not_lt_of_ge (Nat.le_of_dvd (Nat.succ_pos k) ((ZMod.natCast_eq_zero_iff _ p).1 hk0))
        ((Nat.succ_lt_succ (mem_range.1 hk)).trans_le (by omega))
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
    let fJ : ℕ → ZMod p := fun k => ((g ^ k : (ZMod p)ˣ) : ZMod p)
    let J : Finset (ZMod p) := (range L).image fJ
    have hJ_card : #J = L := (card_image_of_injOn fun a ha b hb heq => by
      rw [mem_coe, mem_range] at ha hb
      have hord : orderOf g = p - 1 := by
        rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, Fintype.card_units,
          ZMod.card]
      have hmod : a % orderOf g = b % orderOf g := pow_inj_mod.1 (Units.ext heq)
      rwa [hord, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod).trans
      (card_range L)
    have hJ0 : (0 : ZMod p) ∉ J := fun h0 =>
      (mem_image.1 h0).elim fun k hk => (g ^ k).ne_zero hk.2
    obtain ⟨t, ht, hfib⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
      (s := I ×ˢ J) (t := (univ : Finset (ZMod p)).erase 0)
      (f := fun q : ZMod p × ZMod p => q.1 * q.2⁻¹) (n := N - 1)
      (fun q hq => mem_erase.2 ⟨mul_ne_zero (fun h => hI0 (h ▸ (mem_product.1 hq).1))
        (inv_ne_zero fun h => hJ0 (h ▸ (mem_product.1 hq).2)), mem_univ _⟩)
      (by
        rw [card_erase_of_mem (mem_univ _), card_univ, ZMod.card, card_product, hI_card, hJ_card]
        exact Nat.lt_succ_sqrt _)
    obtain ⟨A, hAsub, hAcard⟩ := exists_subset_card_eq
      (show N ≤ #(I ∩ t • J) from (Nat.sub_add_cancel hN1).symm.trans_le
        (Nat.succ_le_of_lt (hfib.trans_le (card_fiber_mul_inv_le_card_inter hI0 hJ0 t))))
    have hAA_add : #(A + A) ≤ 2 * L - 1 := card_add_le_of_subset_image_range
      (h := fun m => ((m + 2 : ℕ) : ZMod p)) (hAsub.trans inter_subset_left) fun a b => by
        rw [← Nat.cast_add, show a + 1 + (b + 1) = a + b + 2 by omega]
    have hAA_mul : #(A * A) ≤ 2 * L - 1 :=
      ((card_le_card (mul_subset_mul (hAsub.trans inter_subset_right)
          (hAsub.trans inter_subset_right))).trans_eq <| by
        rw [smul_mul_smul_comm, card_smul_finset₀ (mul_ne_zero (ne_of_mem_erase ht)
          (ne_of_mem_erase ht))]).trans <|
        card_mul_le_of_subset_image_range (A := J) (f := fJ) (h := fJ) Subset.rfl fun a b =>
          (Units.val_mul (g ^ a) (g ^ b)).symm.trans (by rw [← pow_add])
    refine ⟨A, hAcard, fun _ h0 => hI0 (inter_subset_left (hAsub h0)),
      (Nat.pow_le_pow_left (max_le (by omega) (by omega) : _ ≤ 2 * s + 1) 2).trans_lt ?_⟩
    have hs_sq : s ^ 2 ≤ (p - 1) * (N - 1) := by simpa [sq] using Nat.sqrt_le ((p - 1) * (N - 1))
    zify [show 1 ≤ p by omega, hN1] at hs_sq hp2 hN1 ⊢
    nlinarith only [hs_sq, sq_nonneg ((p - 1 : ℤ) - (N - 1)), hp2, hN1]

end Cslib.Combinatorics.Additive
