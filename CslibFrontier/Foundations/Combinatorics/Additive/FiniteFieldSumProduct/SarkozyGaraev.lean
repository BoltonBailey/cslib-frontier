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

import CslibFrontier.Tactic.SumRing
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.GroupWithZero.Action.Pointwise.Finset
import Mathlib.Algebra.GroupWithZero.Units.Equiv
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Nat.Sqrt
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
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
  have hsum_c (d₁ d₂ y : F) : ∑ c ∈ univ.erase (0 : F), u (y + c * (d₁ - d₂)) =
      (if d₁ = d₂ then (Fintype.card F : ℤ) - 1 else -1) * u y := by
    by_cases hd : d₁ = d₂
    · simp [hd, Nat.cast_sub Fintype.card_pos]
    · let e : F ≃ F := (Equiv.mulRight₀ (d₁ - d₂) (sub_ne_zero.2 hd)).trans (Equiv.addLeft y)
      have hadd := add_sum_erase univ (fun c : F => u (e c)) (mem_univ (0 : F))
      rw [(Equiv.sum_comp e u).trans hu, show e 0 = y by simp [e]] at hadd
      simp [hd, show ∑ c ∈ univ.erase (0 : F), u (y + c * (d₁ - d₂)) = -u y from
        eq_neg_of_add_eq_zero_right hadd]
  have hD : ∑ d₁ ∈ D, ∑ d₂ ∈ D, (if d₁ = d₂ then (Fintype.card F : ℤ) - 1 else -1) =
      (#D : ℤ) * ((Fintype.card F - #D : ℕ) : ℤ) := by
    simp_rw [show ∀ d₁ d₂ : F, (if d₁ = d₂ then (Fintype.card F : ℤ) - 1 else -1) =
        (if d₁ = d₂ then (Fintype.card F : ℤ) else 0) - 1 from fun _ _ => by split_ifs <;> ring,
      sum_sub_distrib, sum_ite_eq, sum_const, nsmul_eq_mul, mul_one, sum_ite_mem, inter_self,
      sum_const, nsmul_eq_mul, Nat.cast_sub (card_le_univ D)]
    ring
  calc ∑ c ∈ univ.erase (0 : F), ∑ x : F, (∑ d ∈ D, u (x - c * d)) ^ 2
      = ∑ d₁ ∈ D, ∑ d₂ ∈ D, ∑ c ∈ univ.erase 0, ∑ x, u (x - c * d₁) * u (x - c * d₂) := by sum_ring
    _ = ∑ d₁ ∈ D, ∑ d₂ ∈ D, ∑ c ∈ univ.erase (0 : F), ∑ y : F, u y * u (y + c * (d₁ - d₂)) :=
        sum_congr rfl fun d₁ _ => sum_congr rfl fun d₂ _ => sum_congr rfl fun c _ =>
          (Equiv.sum_comp (Equiv.addRight (c * d₁)) _).symm.trans <| sum_congr rfl fun y _ => by
            change u (y + c * d₁ - c * d₁) * u (y + c * d₁ - c * d₂) = _
            congr 1 <;> congr 1 <;> ring
    _ = ∑ d₁ ∈ D, ∑ d₂ ∈ D, ∑ y, u y * ∑ c ∈ univ.erase 0, u (y + c * (d₁ - d₂)) := by sum_ring
    _ = _ := by
        simp_rw [hsum_c]
        rw [← hD]
        sum_ring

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

private lemma sum_balancedIndicator_mul {F : Type u} [Fintype F] [DecidableEq F]
    (S : Finset F) {ψ : F → ℤ} (hψ : ∑ x : F, ψ x = 0) :
    ∑ x : F, balancedIndicator S x * ψ x = (Fintype.card F : ℤ) * ∑ x ∈ S, ψ x := by
  simp_rw [balancedIndicator_eq, sub_mul, sum_sub_distrib, ite_mul, zero_mul, sum_ite_mem,
    univ_inter, ← mul_sum, hψ, mul_zero, sub_zero]

private lemma sum_balancedIndicator_sq {F : Type u} [Fintype F] [DecidableEq F] (S : Finset F) :
    ∑ x : F, balancedIndicator S x ^ 2 =
      (Fintype.card F : ℤ) * (#S : ℤ) * ((Fintype.card F - #S : ℕ) : ℤ) := by
  simp_rw [sq]
  rw [sum_balancedIndicator_mul S (sum_balancedIndicator S),
    sum_congr rfl (f := balancedIndicator S) fun _ hx => ite_eq_left hx,
    sum_const, nsmul_eq_mul, Nat.cast_sub (card_le_univ S)]
  ring

private lemma sarkozy_zero_sum_operator_sq_le (F : Type u) [Field F] [Fintype F]
    (A C D : Finset F) (hC0 : (0 : F) ∉ C) (u : F → ℤ) (hu : ∑ x : F, u x = 0) :
    ((Fintype.card F : ℤ) * ∑ a ∈ A, ∑ c ∈ C, ∑ d ∈ D, u (a - c * d)) ^ 2 ≤
      ((Fintype.card F : ℤ) * (#A : ℤ) * ((Fintype.card F - #A : ℕ) : ℤ)) *
        ((#C : ℤ) * (#D : ℤ) * ((Fintype.card F - #D : ℕ) : ℤ) * ∑ x : F, u x ^ 2) := by
  classical
  let ψ : F → ℤ := fun x => ∑ c ∈ C, ∑ d ∈ D, u (x - c * d)
  have hzero : ∑ x : F, ψ x = 0 :=
    (by sum_ring [ψ] : ∑ x : F, ψ x = ∑ c ∈ C, ∑ d ∈ D, ∑ x : F, u (x - c * d)).trans <|
      sum_eq_zero fun c _ => sum_eq_zero fun d _ => (Equiv.sum_comp (Equiv.subRight _) u).trans hu
  have h1 : ∑ x : F, ψ x ^ 2 ≤ (#C : ℤ) * ∑ c ∈ C, ∑ x : F, (∑ d ∈ D, u (x - c * d)) ^ 2 :=
    (sum_le_sum fun x _ => by
      simpa only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, ψ] using
        sum_mul_sq_le_sq_mul_sq C (fun _ => 1) (fun c => ∑ d ∈ D, u (x - c * d))).trans_eq
      (by sum_ring)
  have h2 := (sum_le_sum_of_subset_of_nonneg (t := univ.erase (0 : F))
      (f := fun c => ∑ x : F, (∑ d ∈ D, u (x - c * d)) ^ 2)
      (fun c hc => mem_erase.2 ⟨fun h0 => hC0 (h0 ▸ hc), mem_univ c⟩)
      fun _ _ _ => sum_nonneg fun _ _ => sq_nonneg _).trans_eq
    (sum_erase_zero_sq_sum_sub_mul_eq F D u hu)
  have hcs := sum_mul_sq_le_sq_mul_sq univ (balancedIndicator A) ψ
  rw [sum_balancedIndicator_mul A hzero, sum_balancedIndicator_sq] at hcs
  exact hcs.trans <| mul_le_mul_of_nonneg_left
    ((h1.trans (mul_le_mul_of_nonneg_left h2 (Int.natCast_nonneg _))).trans_eq (by ring))
    (by positivity)

/-- **Pure-`ℤ` Sárközy `a + b = c * d` discrepancy inequality** over every finite field `F`. -/
theorem sarkozy_card_add_eq_mul_sq_le (F : Type u) [Field F] [Fintype F] [DecidableEq F]
    (A B C D : Finset F) (hC0 : (0 : F) ∉ C) :
    (((Fintype.card F *
        ∑ ab ∈ A ×ˢ B, #{cd ∈ C ×ˢ D | ab.fst + ab.snd = cd.fst * cd.snd} : ℕ) : ℤ) -
      (#A * #B * #C * #D : ℤ)) ^ 2 ≤
      ((#A * (Fintype.card F - #A) * #B * (Fintype.card F - #B) *
        #C * #D * (Fintype.card F - #D) : ℕ) : ℤ) := by
  have hsum_u : ∑ a ∈ A, ∑ c ∈ C, ∑ d ∈ D, balancedIndicator (-B) (a - c * d) =
    (Fintype.card F : ℤ) * ((∑ ab ∈ A ×ˢ B, #{cd ∈ C ×ˢ D | ab.1 + ab.2 = cd.1 * cd.2} : ℕ) : ℤ) -
      (#A * #B * #C * #D : ℤ) := by
    have hpt (a c d : F) : balancedIndicator (-B) (a - c * d) =
        (Fintype.card F : ℤ) * (∑ b ∈ B, if a + b = c * d then (1 : ℤ) else 0) - (#B : ℤ) := by
      rw [balancedIndicator_eq, card_neg, ← mul_boole]
      simp only [mem_neg', neg_sub, ← sum_ite_eq' B (c * d - a) (fun _ => (1 : ℤ)),
        eq_sub_iff_add_eq']
    simp only [hpt, card_filter, Nat.cast_sum, sum_product,
      Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    sum_ring
  have hop := sarkozy_zero_sum_operator_sq_le F A C D hC0
    (balancedIndicator (-B)) (sum_balancedIndicator (-B))
  rw [hsum_u, sum_balancedIndicator_sq, card_neg] at hop
  refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℤ) < (Fintype.card F : ℤ) ^ 2)
  push_cast at hop ⊢
  exact (by ring : _ = _).trans_le (hop.trans_eq (by ring))

private lemma sarkozy_zero_free_bound (F : Type u) [Field F] [Fintype F]
    {A B C D : Finset F} (hC0 : (0 : F) ∉ C)
    (hno : ∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ C, ∀ d ∈ D, a + b ≠ c * d) :
    #A * #B * #C * #D ≤ (Fintype.card F - #A) * (Fintype.card F - #B) * (Fintype.card F - #D) := by
  classical
  rcases Nat.eq_zero_or_pos (#A * #B * #C * #D) with hzero | hpos
  · exact hzero.symm ▸ Nat.zero_le _
  have hsq := sarkozy_card_add_eq_mul_sq_le F A B C D hC0
  rw [sum_eq_zero fun ab hab => card_eq_zero.2 <| filter_eq_empty_iff.2 fun cd hcd =>
      hno _ (mem_product.1 hab).1 _ (mem_product.1 hab).2 _ (mem_product.1 hcd).1 _
        (mem_product.1 hcd).2,
    mul_zero, Nat.cast_zero, zero_sub, neg_sq] at hsq
  have hnat : (#A * #B * #C * #D) ^ 2 ≤ #A * (Fintype.card F - #A) * #B * (Fintype.card F - #B) *
      #C * #D * (Fintype.card F - #D) := by exact_mod_cast hsq
  exact Nat.le_of_mul_le_mul_right (by linarith) hpos

/-- **Sharpened all-field Sárközy solvability of `a + b = c * d`** down to `q ^ 3 ≤ ∏ #`. -/
theorem sarkozy_exists_add_eq_mul (F : Type u) [Field F] [Fintype F]
    {A B C D : Finset F} (hcard : Fintype.card F ^ 3 ≤ #A * #B * #C * #D) :
    ∃ a ∈ A, ∃ b ∈ B, ∃ c ∈ C, ∃ d ∈ D, a + b = c * d := by
  classical
  by_contra hno
  push Not at hno
  have hpos : 0 < #A ∧ 0 < #B ∧ 0 < #C ∧ 0 < #D := by
    simpa only [ne_eq, mul_eq_zero, not_or, ← Nat.pos_iff_ne_zero, and_assoc] using
      ((pow_pos Fintype.card_pos 3).trans_le hcard).ne'
  have hzero_free {C₁ D₁ : Finset F} (hC₁0 : (0 : F) ∉ C₁)
      (hno₁ : ∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ C₁, ∀ d ∈ D₁, a + b ≠ c * d)
      (hcard₁ : Fintype.card F ^ 3 ≤ #A * #B * #C₁ * #D₁) : False := by
    have hle := hcard₁.trans (sarkozy_zero_free_bound F hC₁0 hno₁)
    have : (Fintype.card F - #A) * (Fintype.card F - #B) * (Fintype.card F - #D₁) ≤
        (Fintype.card F - 1) * Fintype.card F * Fintype.card F := by gcongr <;> omega
    nlinarith [pow_three (Fintype.card F), Nat.sub_add_cancel (Fintype.card_pos (α := F))]
  by_cases hC0 : (0 : F) ∈ C
  · by_cases hD0 : (0 : F) ∈ D
    · have hAB_le : #A + #B ≤ Fintype.card F := by
        simpa only [card_union_of_disjoint (disjoint_left.2 fun a ha hneg =>
          let ⟨b, hb, hba⟩ := mem_neg.1 hneg
          hno a ha b hb 0 hC0 0 hD0 (by rw [← hba, neg_add_cancel, mul_zero])), card_neg] using
          card_le_univ (A ∪ -B)
      have hle := card_erase_of_mem hC0 ▸ sarkozy_zero_free_bound F (notMem_erase 0 C)
        fun a ha b hb c hc d hd => hno a ha b hb c (mem_of_mem_erase hc) d hd
      zify [card_le_univ A, card_le_univ B, card_le_univ D, hpos.2.2.1] at hle hcard hAB_le hpos
      have hq : (0 : ℤ) < Fintype.card F := Int.natCast_pos.2 Fintype.card_pos
      nlinarith [mul_nonneg (mul_nonneg hq.le (by linarith : (0 : ℤ) ≤ #D))
        (by linarith : (0 : ℤ) ≤ Fintype.card F - #A - #B),
        mul_pos hq (by nlinarith : (0 : ℤ) < Fintype.card F * #A + #B * (Fintype.card F - #A))]
    · exact hzero_free hD0 (fun a ha b hb d hd c hc => mul_comm c d ▸ hno a ha b hb c hc d hd)
        (by simpa [mul_assoc, mul_comm, mul_left_comm] using hcard)
  · exact hzero_free hC0 hno hcard

private lemma card_nonzero_squares (F : Type u) [Field F] [Fintype F] [DecidableEq F]
    (hchar : ringChar F ≠ 2) :
    let H : Finset F := Finset.univ.filter fun x : F => x ≠ 0 ∧ IsSquare x
    2 * #H = Fintype.card F - 1 := by
  classical
  intro H
  have hsum := quadraticChar_sum_zero (F := F) hchar
  rw [← add_sum_erase _ _ (mem_univ (0 : F)), MulChar.map_zero, zero_add,
    sum_congr rfl (g := fun a => (if a ∈ H then (2 : ℤ) else 0) - 1) fun a ha => by
      by_cases hsq : IsSquare a <;>
        simp [H, ne_of_mem_erase ha, hsq, quadraticChar_apply, quadraticCharFun],
    sum_sub_distrib, sum_ite_mem,
    inter_eq_right.2 fun x hx => mem_erase.2 ⟨(mem_filter.1 hx).2.1, mem_univ x⟩,
    sum_const, sum_const, card_erase_of_mem (mem_univ _), card_univ,
    nsmul_eq_mul, nsmul_eq_mul, mul_one] at hsum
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
  refine ⟨{0}, univ \ H, H, H, ?_, fun a ha b hb c hc d hd heq => ?_⟩
  · have hc := card_sdiff_add_card_eq_card (subset_univ H)
    have := Fintype.card_pos (α := F)
    rw [card_univ] at hc
    rw [card_singleton, one_mul,
      show 8 * (#(univ \ H) * #H * #H) = (2 * #H) ^ 2 * (2 * #(univ \ H)) by ring,
      hH, show 2 * #(univ \ H) = Fintype.card F + 1 by omega]
  · rw [mem_singleton.1 ha, zero_add] at heq
    exact (mem_sdiff.1 hb).2 (mem_filter.2 ⟨mem_univ b,
      heq ▸ mul_ne_zero (mem_filter.1 hc).2.1 (mem_filter.1 hd).2.1,
      heq ▸ (mem_filter.1 hc).2.2.mul (mem_filter.1 hd).2.2⟩)

private lemma add_sub_eq_univ_of_card_gt_half {F : Type u} [AddCommGroup F] [Fintype F]
    [DecidableEq F] {S : Finset F} (hS : Fintype.card F < 2 * #S) :
    S + S = univ ∧ S - S = univ := by
  have hhit {f : F → F} (hf : Function.Injective f) : ∃ y ∈ S, f y ∈ S := by
    obtain ⟨_, hxS, hx⟩ := not_disjoint_iff.1 fun hd : Disjoint S (S.image f) => hS.not_ge <| by
      simpa only [card_union_of_disjoint hd, card_image_of_injective S hf, ← two_mul] using
        card_le_univ (S ∪ S.image f)
    obtain ⟨y, hyS, rfl⟩ := mem_image.1 hx
    exact ⟨y, hyS, hxS⟩
  refine ⟨eq_univ_iff_forall.2 fun z => ?_, eq_univ_iff_forall.2 fun z => ?_⟩
  · obtain ⟨y, hy, hx⟩ := hhit (f := (z - ·)) sub_right_injective
    exact sub_add_cancel z y ▸ add_mem_add hx hy
  · obtain ⟨y, hy, hx⟩ := hhit (f := (· + z)) (add_left_injective z)
    exact add_sub_cancel_left y z ▸ sub_mem_sub hx hy

/-- **Sum-product expansion past `|F| / 2` and two-fold full-field covering** from
`|F| ^ 2 ≤ #A * #B * #C`. -/
theorem card_add_mul_gt_half_and_two_eq_univ (F : Type u) [Field F] [Fintype F] [DecidableEq F]
    {A B C : Finset F} (hcard : Fintype.card F ^ 2 ≤ #A * #B * #C) :
    Fintype.card F < 2 * #(A + B * C) ∧
      (A + B * C) + (A + B * C) = univ ∧ (A + B * C) - (A + B * C) = univ := by
  let S : Finset F := A + B * C
  have hS_gt : Fintype.card F < 2 * #S := by
    by_contra hle
    have hpos : 0 < #A ∧ 0 < #B ∧ 0 < #C := by
      simpa only [ne_eq, mul_eq_zero, not_or, ← Nat.pos_iff_ne_zero, and_assoc] using
        ((pow_pos Fintype.card_pos 2).trans_le hcard).ne'
    have hA_le_S : #A ≤ #S :=
      A.card_le_card_add_right ((card_pos.1 hpos.2.1).mul (card_pos.1 hpos.2.2))
    have hB₀_ge : #B - 1 ≤ #(B.erase 0) := card_sub_one_le_card_erase
    have hno : ∀ a ∈ A, ∀ t ∈ -(univ \ S), ∀ b ∈ B.erase 0, ∀ d ∈ -C, a + t ≠ b * d :=
      fun a ha t ht b hb d hd heq => (mem_sdiff.1 (mem_neg'.1 ht)).2 <|
        (show -t = a + b * -d by linear_combination -heq) ▸
          add_mem_add ha (mul_mem_mul (mem_of_mem_erase hb) (mem_neg'.1 hd))
    have hbound := sarkozy_zero_free_bound F (notMem_erase 0 B) hno
    rw [card_neg, card_neg, card_sdiff_of_subset (subset_univ S), card_univ,
      Nat.sub_sub_self (card_le_univ S)] at hbound
    zify [card_le_univ A, card_le_univ C, card_le_univ S] at hpos hA_le_S hle hbound hB₀_ge hcard
    have hABC₀ : (#A : ℤ) * #(B.erase 0) * #C ≤ (Fintype.card F - #A) * (Fintype.card F - #C) :=
      le_of_mul_le_mul_left (by
        nlinarith [mul_le_mul_of_nonneg_left (show (#S : ℤ) ≤ Fintype.card F - #S by omega)
          (by positivity : (0 : ℤ) ≤ #A * #(B.erase 0) * #C)]) (by omega : (0 : ℤ) < #S)
    nlinarith [Int.natCast_pos.2 (Fintype.card_pos (α := F)),
      mul_le_mul_of_nonneg_left (show (#B : ℤ) ≤ #(B.erase 0) + 1 by omega)
        (by positivity : (0 : ℤ) ≤ #A * #C),
      mul_le_mul_of_nonneg_right (show (2 : ℤ) * #A ≤ Fintype.card F by linarith)
        (by positivity : (0 : ℤ) ≤ #C)]
  exact ⟨hS_gt, add_sub_eq_univ_of_card_gt_half hS_gt⟩

/-- **Quadratic-residue obstruction** over every finite field `F` with `|F| % 4 = 3`. -/
theorem exists_card_eq_half_not_zero_mem_add_mul (F : Type u) [Field F] [Fintype F] [DecidableEq F]
    (hmod : Fintype.card F % 4 = 3) :
    ∃ H : Finset F, 2 * #H = Fintype.card F - 1 ∧ (0 : F) ∉ H + H * H := by
  classical
  have hchar : ringChar F ≠ 2 := fun h2 => absurd (FiniteField.even_card_of_char_two h2) (by omega)
  refine ⟨univ.filter fun x : F => x ≠ 0 ∧ IsSquare x, card_nonzero_squares F hchar, fun h0 => ?_⟩
  obtain ⟨h₁, hh₁, _, hw, hsum⟩ := mem_add.1 h0
  obtain ⟨h₂, hh₂, h₃, hh₃, rfl⟩ := mem_mul.1 hw
  refine FiniteField.isSquare_neg_one_iff.1 ?_ hmod
  rw [show (-1 : F) = h₂ * h₃ * h₁⁻¹ by
    rw [show h₂ * h₃ = -h₁ by linear_combination hsum, neg_mul,
      mul_inv_cancel₀ (mem_filter.1 hh₁).2.1]]
  exact ((mem_filter.1 hh₂).2.2.mul (mem_filter.1 hh₃).2.2).mul (mem_filter.1 hh₁).2.2.inv

/-- **Garaev's exact zero-slack large-set sum–product inequality** over every finite field `F`. -/
theorem garaev_sum_product_exact (F : Type u) [Field F] [Fintype F] [DecidableEq F]
    (A : Finset F) (h0 : (0 : F) ∉ A) (hle : #(A + A) * #(A * A) ≤ Fintype.card F * #A) :
    #A ^ 2 * (Fintype.card F * #A - #(A + A) * #(A * A)) ^ 2 ≤
      (Fintype.card F - #A) * #(A + A) * (Fintype.card F - #(A + A)) *
        #(A * A) * (Fintype.card F - #(A * A)) := by
  rcases hle.eq_or_lt with heq | hlt
  · simp [heq]
  have hA : 0 < #A := Nat.pos_of_ne_zero fun h => by simp [h] at hlt
  set N : ℕ :=
    ∑ ab ∈ (A + A) ×ˢ (-A), #{cd ∈ A⁻¹ ×ˢ (A * A) | ab.fst + ab.snd = cd.fst * cd.snd}
  have hN_ge : #A ^ 3 ≤ N :=
    (show #A ^ 3 = #((A ×ˢ A) ×ˢ A) by simp only [card_product, pow_three, mul_assoc]).trans_le <|
      (card_le_card_of_injOn (t := (((A + A) ×ˢ (-A)) ×ˢ (A⁻¹ ×ˢ (A * A))).filter
          fun p => p.1.1 + p.1.2 = p.2.1 * p.2.2)
        (fun t : (F × F) × F => ((t.1.1 + t.1.2, -t.1.1), (t.2⁻¹, t.2 * t.1.2)))
        (fun ⟨⟨a, b⟩, c⟩ ht => by
          simp only [mem_coe, mem_product, mem_filter] at ht ⊢
          exact ⟨⟨⟨add_mem_add ht.1.1 ht.1.2, neg_mem_neg ht.1.1⟩,
            ⟨inv_mem_inv ht.2, mul_mem_mul ht.2 ht.1.2⟩⟩, by
              rw [← mul_assoc, inv_mul_cancel₀ (fun h => h0 (h ▸ ht.2)), one_mul]
              ring⟩)
        fun ⟨⟨a₁, b₁⟩, c₁⟩ _ ⟨⟨a₂, b₂⟩, c₂⟩ _ heq => by
          simp only [Prod.mk.injEq, neg_inj, inv_inj] at heq
          grind).trans_eq (by simp only [N, card_filter, sum_product])
  have hsq := sarkozy_card_add_eq_mul_sq_le F (A + A) (-A) A⁻¹ (A * A)
    (by simpa only [mem_inv', inv_zero] using h0)
  change (((Fintype.card F * N : ℕ) : ℤ) - _) ^ 2 ≤ _ at hsq
  rw [card_neg, card_inv] at hsq
  zify [hlt.le, card_le_univ A, card_le_univ (A + A), card_le_univ (A * A)] at hsq hN_ge hA hlt ⊢
  have hdiff : (#A : ℤ) ^ 2 * ((Fintype.card F : ℤ) * #A - #(A + A) * #(A * A)) ≤
      (Fintype.card F : ℤ) * N - #(A + A) * #A * #A * #(A * A) := by nlinarith
  exact le_of_mul_le_mul_right (by linarith [(pow_le_pow_left₀ (by nlinarith) hdiff 2).trans hsq])
    (by positivity : (0 : ℤ) < (#A : ℤ) ^ 2)

private lemma garaev_sum_product_ne_zero (F : Type u) [Field F] [Fintype F] [DecidableEq F]
    (A : Finset F) (h0 : (0 : F) ∉ A) :
    Fintype.card F * #A ≤ 2 * #(A + A) * #(A * A) ∨
      #A ^ 4 ≤ 4 * Fintype.card F * #(A + A) * #(A * A) := by
  by_cases h1 : Fintype.card F * #A ≤ 2 * #(A + A) * #(A * A)
  · exact Or.inl h1
  · right
    rw [mul_assoc] at h1
    have hex := garaev_sum_product_exact F A h0 (by omega)
    have hsq := Nat.mul_le_mul_left (#A ^ 2) (Nat.pow_le_pow_left
      (by omega : Fintype.card F * #A ≤ 2 * (Fintype.card F * #A - #(A + A) * #(A * A))) 2)
    have hrhs : (Fintype.card F - #A) * #(A + A) * (Fintype.card F - #(A + A)) *
        #(A * A) * (Fintype.card F - #(A * A)) ≤ Fintype.card F ^ 3 * #(A + A) * #(A * A) :=
      calc _ ≤ Fintype.card F * #(A + A) * Fintype.card F * #(A * A) * Fintype.card F := by
            gcongr <;> exact Nat.sub_le _ _
        _ = _ := by ring
    exact Nat.le_of_mul_le_mul_right (by linarith [Nat.mul_le_mul_left 4 (hex.trans hrhs)])
      (by positivity : 0 < Fintype.card F ^ 2)

/-- **Unrestricted all-field Garaev sum–product dichotomy** for every `A : Finset F`. -/
theorem garaev_sum_product_all (F : Type u) [Field F] [Fintype F] [DecidableEq F]
    (A : Finset F) :
    Fintype.card F * #A ≤ 3 * #(A + A) * #(A * A) ∨
      #A ^ 4 ≤ 9 * Fintype.card F * #(A + A) * #(A * A) := by
  by_cases hsmall : #A ≤ 9
  · right
    rcases A.eq_empty_or_nonempty with rfl | hAne
    · simp
    · have hS := A.card_le_card_add_left hAne
      have hP : #A ≤ #(A * A) := by
        rcases (A.erase 0).eq_empty_or_nonempty with hemp | ⟨a, ha⟩
        · have : #A - 1 ≤ 0 := by
            simpa [hemp] using card_sub_one_le_card_erase (a := (0 : F)) (s := A)
          have := (hAne.mul hAne).card_pos
          omega
        · exact (card_smul_finset₀ (ne_of_mem_erase ha) A).symm.trans_le (card_le_card fun _ hz =>
            let ⟨b, hb, hb'⟩ := mem_smul_finset.1 hz
            hb' ▸ mul_mem_mul (mem_of_mem_erase ha) hb)
      have hq := card_le_univ A
      calc #A ^ 4 = #A * #A * #A * #A := by ring
        _ ≤ 9 * Fintype.card F * #(A + A) * #(A * A) := by gcongr
  · let A₀ : Finset F := A.erase 0
    have hsub : A₀ ⊆ A := erase_subset 0 A
    have hS : #(A₀ + A₀) ≤ #(A + A) := card_le_card (add_subset_add hsub hsub)
    have hP : #(A₀ * A₀) ≤ #(A * A) := card_le_card (mul_subset_mul hsub hsub)
    have hpred : #A - 1 ≤ #A₀ := card_sub_one_le_card_erase
    rcases garaev_sum_product_ne_zero F A₀ (notMem_erase 0 A) with h1 | h2
    · left
      have := h1.trans (show 2 * #(A₀ + A₀) * #(A₀ * A₀) ≤ 2 * #(A + A) * #(A * A) by gcongr)
      have := Nat.mul_le_mul_left (Fintype.card F) (by omega : 2 * #A ≤ 3 * #A₀)
      linarith
    · right
      have h2' := h2.trans (show 4 * Fintype.card F * #(A₀ + A₀) * #(A₀ * A₀) ≤
        4 * Fintype.card F * #(A + A) * #(A * A) by gcongr)
      have h4 : 1296 * #A ^ 4 ≤ 2401 * #A₀ ^ 4 := by
        simpa [mul_pow] using Nat.pow_le_pow_left (by omega : 6 * #A ≤ 7 * #A₀) 4
      simp only [mul_assoc] at h2' ⊢
      omega

@[to_additive]
private lemma card_mul_le_of_subset_image_range {α : Type*} [Mul α] [DecidableEq α]
    {L : ℕ} {A : Finset α} {f h : ℕ → α}
    (hA : A ⊆ (range L).image f) (hop : ∀ a b, f a * f b = h (a + b)) :
    #(A * A) ≤ 2 * L - 1 :=
  (card_le_card (t := (range (2 * L - 1)).image h) fun z hz => by
    obtain ⟨_, hx, _, hy, rfl⟩ := mem_mul.1 hz
    obtain ⟨a, ha, rfl⟩ := mem_image.1 (hA hx)
    obtain ⟨b, hb, rfl⟩ := mem_image.1 (hA hy)
    exact mem_image.2 ⟨a + b, mem_range.2 (by grind), (hop a b).symm⟩).trans
    (card_image_le.trans_eq (card_range _))

private lemma card_fiber_mul_inv_le_card_inter {F : Type u} [Field F] [DecidableEq F]
    {I J : Finset F} (hI0 : (0 : F) ∉ I) (hJ0 : (0 : F) ∉ J) (t : F) :
    #{q ∈ I ×ˢ J | q.1 * q.2⁻¹ = t} ≤ #(I ∩ t • J) :=
  card_le_card_of_injOn Prod.fst (fun q hq => by
    obtain ⟨⟨hqI, hqJ⟩, rfl⟩ := (mem_filter.1 hq).imp mem_product.1 id
    exact mem_inter.2 ⟨hqI, mem_smul_finset.2 ⟨q.2, hqJ, by
      rw [smul_eq_mul, mul_assoc, inv_mul_cancel₀ (fun h => hJ0 (h ▸ hqJ)), mul_one]⟩⟩)
  fun q₁ hq₁ q₂ hq₂ hfst => Prod.ext hfst <| inv_injective <|
    mul_left_cancel₀ (fun h => hI0 (h ▸ (mem_product.1 (mem_filter.1 hq₁).1).1))
      ((mem_filter.1 hq₁).2.trans (hfst ▸ (mem_filter.1 hq₂).2).symm)

/-- **Garaev's matching extremal sum–product construction in `ZMod p`** for every `1 ≤ N ≤ p`. -/
theorem garaev_exists_extremal_sum_product {p : ℕ} [Fact p.Prime] {N : ℕ}
    (hN1 : 1 ≤ N) (hNp : N ≤ p) :
    ∃ A : Finset (ZMod p), #A = N ∧ (N < p → (0 : ZMod p) ∉ A) ∧
      max (#(A + A)) (#(A * A)) ^ 2 < 4 * p * N := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  rcases hNp.eq_or_lt with rfl | hNlt
  · exact ⟨univ, by simp [ZMod.card], (lt_irrefl _).elim,
      (Nat.pow_le_pow_left (max_le (by simp [ZMod.card]) (by simp [ZMod.card]) : _ ≤ N) 2).trans_lt
        (by nlinarith only [hp2])⟩
  · let L : ℕ := Nat.sqrt ((p - 1) * (N - 1)) + 1
    have hL_le : L ≤ p - 1 := Nat.succ_le_of_lt <| Nat.sqrt_lt'.2 <|
      sq (p - 1) ▸ Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    let I : Finset (ZMod p) := (range L).image fun k => ((k + 1 : ℕ) : ZMod p)
    have hIv {k} (hk : k < L) := ZMod.val_natCast_of_lt (n := p) (a := k + 1) (by omega)
    have hI_card : #I = L := card_range L ▸ card_image_of_injOn fun a ha b hb h => Nat.succ.inj <|
      by simpa only [hIv (mem_range.1 ha), hIv (mem_range.1 hb)] using congrArg ZMod.val h
    have hI0 : (0 : ZMod p) ∉ I := fun h0 => (mem_image.1 h0).elim fun k hk =>
      Nat.succ_ne_zero k <| (hIv (mem_range.1 hk.1)).symm.trans (hk.2 ▸ ZMod.val_zero)
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
    let fJ : ℕ → ZMod p := fun k => ((g ^ k : (ZMod p)ˣ) : ZMod p)
    let J : Finset (ZMod p) := (range L).image fJ
    have hJ_card : #J = L := card_range L ▸ card_image_of_injOn fun a ha b hb h => by
      simpa only [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
        Fintype.card_units, ZMod.card, Nat.mod_eq_of_lt ((mem_range.1 ha).trans_le hL_le),
        Nat.mod_eq_of_lt ((mem_range.1 hb).trans_le hL_le)] using pow_inj_mod.1 (Units.ext h)
    have hJ0 : (0 : ZMod p) ∉ J := fun h0 => (mem_image.1 h0).elim fun k hk => (g ^ k).ne_zero hk.2
    obtain ⟨t, ht, hfib⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to (s := I ×ˢ J)
      (t := (univ : Finset (ZMod p)).erase 0) (f := fun q => q.1 * q.2⁻¹) (n := N - 1)
      (fun q hq => mem_erase.2 ⟨mul_ne_zero (fun h => hI0 (h ▸ (mem_product.1 hq).1))
        (inv_ne_zero fun h => hJ0 (h ▸ (mem_product.1 hq).2)), mem_univ _⟩)
      (by simpa only [card_erase_of_mem (mem_univ _), card_univ, ZMod.card, card_product,
        hI_card, hJ_card] using Nat.lt_succ_sqrt _)
    obtain ⟨A, hAsub, hAcard⟩ := exists_subset_card_eq (show N ≤ #(I ∩ t • J) from
      (Nat.sub_add_cancel hN1).symm.trans_le <| Nat.succ_le_of_lt <|
        hfib.trans_le (card_fiber_mul_inv_le_card_inter hI0 hJ0 t))
    have hAA_add : #(A + A) ≤ 2 * L - 1 := card_add_le_of_subset_image_range
      (h := fun m => ((m + 2 : ℕ) : ZMod p)) (hAsub.trans inter_subset_left) fun a b => by
        rw [← Nat.cast_add, show a + 1 + (b + 1) = a + b + 2 by omega]
    have hAA_mul : #(A * A) ≤ 2 * L - 1 := card_mul_le_of_subset_image_range
      (f := fun k => t * fJ k) (h := fun m => t ^ 2 * fJ m)
      (by simpa only [J, smul_finset_def, image_image, Function.comp_def, smul_eq_mul] using
        hAsub.trans inter_subset_right)
      fun a b => by
        simp only [fJ, pow_add, Units.val_mul]
        ring
    refine ⟨A, hAcard, fun _ h0 => hI0 (inter_subset_left (hAsub h0)),
      (Nat.pow_le_pow_left (max_le hAA_add hAA_mul) 2).trans_lt ?_⟩
    have hs := Nat.sqrt_le ((p - 1) * (N - 1))
    rw [show 2 * L - 1 = 2 * Nat.sqrt ((p - 1) * (N - 1)) + 1 by omega]
    zify [show 1 ≤ p by omega, hN1] at hs hp2 ⊢
    nlinarith only [hs, sq_nonneg ((p - 1 : ℤ) - (N - 1)), hp2, (by omega : (1 : ℤ) ≤ N)]

end Cslib.Combinatorics.Additive
