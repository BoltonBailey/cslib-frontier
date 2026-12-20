/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Formula.PseudorandomShrinkage
import Mathlib.Algebra.Order.BigOperators.Expect

/-!
# Expected shrinkage under limited independence

The fixed-free-count Subbotovskaya estimate yields a bound for independent restrictions by
conditioning on the number of free positions and bounding its first two moments. We apply the
same estimate to ordinary blocks and to each cofactor of a unary block. The block decomposition
then transfers the exponent-`3/2` estimate to limited independence, following the strategy of
[HiraharaSanthanam2017, Section 4.1].

## Main results

* `Cslib.Circuits.Boolean.expect_formulaSize_comp_hashFill_le` bounds expected leaf size
  under a limited-independence restriction with balanced fixed signs.
-/

public section

namespace Cslib.Circuits.Boolean

open Cslib.BitString Function Finset
open scoped BigOperators Finset

variable {n : ℕ} {Y : Type*} [Fintype Y]

private theorem sum_mul_by_freeCount (cost : PartialAssignment (Fin n) → ℚ≥0) (w : ℕ → ℚ≥0) :
    ∑ ρ : PartialAssignment (Fin n), w #ρ.free * cost ρ =
      ∑ k ∈ range (n + 1), w k * ∑ ρ ∈ PartialAssignment.withFree (Fin n) k, cost ρ := by
  classical
  refine (sum_fiberwise_of_maps_to (g := fun ρ : PartialAssignment (Fin n) => #ρ.free)
    (fun ρ _ => mem_range.2 (Nat.lt_succ_of_le ((card_le_univ _).trans_eq
      (Fintype.card_fin n)))) fun ρ => w #ρ.free * cost ρ).symm.trans <|
    sum_congr rfl fun k _ => (sum_congr (Finset.ext fun ρ =>
        (mem_filter.trans (and_iff_right (mem_univ ρ))).trans PartialAssignment.mem_withFree.symm)
      fun ρ hρ => by rw [PartialAssignment.mem_withFree.1 hρ]).trans (mul_sum _ _ _).symm

/-- A distribution giving equal mass to restrictions with the same free count preserves
each bound on the corresponding uniform average. -/
private theorem expect_cost_le_of_sum_withFree_le (draw : Y → PartialAssignment (Fin n))
    (cost : PartialAssignment (Fin n) → ℚ≥0) (w bound : ℕ → ℚ≥0)
    (hw : ∀ ρ, (𝔼 y, if draw y = ρ then (1 : ℚ≥0) else 0) = w #ρ.free)
    (hbound : ∀ k ≤ n, ∑ ρ ∈ PartialAssignment.withFree (Fin n) k, cost ρ ≤
      #(PartialAssignment.withFree (Fin n) k) * bound k) :
    (𝔼 y, cost (draw y)) ≤ 𝔼 y, bound #(draw y).free := by
  rw [expect_comp_eq_sum_fiber draw cost, expect_comp_eq_sum_fiber draw (fun ρ => bound #ρ.free)]
  simp only [hw, sum_mul_by_freeCount]
  exact sum_le_sum fun k hk => mul_le_mul_of_nonneg_left
    ((hbound k (Nat.le_of_lt_succ (mem_range.1 hk))).trans_eq <|
      ((nsmul_eq_mul _ _).symm.trans (sum_const _).symm).trans <|
        sum_congr rfl fun ρ hρ => congrArg bound (PartialAssignment.mem_withFree.1 hρ).symm) zero_le

private theorem expect_decode_fiber_eq {Y : Type*} [Fintype Y]
    (decode : Y → Option Bool) (p q : ℚ≥0)
    (hp : (𝔼 y, if decode y = none then (1 : ℚ≥0) else 0) = p)
    (hq : ∀ b : Bool, (𝔼 y, if decode y = some b then (1 : ℚ≥0) else 0) = q)
    (ρ : PartialAssignment (Fin n)) :
    (𝔼 y : Fin n → Y, if (fun j => decode (y j)) = ρ then (1 : ℚ≥0) else 0) =
      p ^ #ρ.free * q ^ (n - #ρ.free) := by
  rw [expect_decode_fiber_eq_prod decode ρ,
    prod_congr rfl fun j _ => show _ = if j ∈ ρ.free then p else q by
      cases hj : ρ j with
      | none => simpa only [PartialAssignment.mem_free, hj, ↓reduceIte] using hp
      | some b => simpa only [PartialAssignment.mem_free, hj, reduceCtorEq, ↓reduceIte] using hq b,
    prod_ite, filter_univ_mem, filter_notMem_eq_sdiff, prod_const, prod_const,
    card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]

private theorem sq_bound_le (x L t P : ℚ≥0) (hP : 0 < P)
    (hx : x ^ 2 ≤ L ^ 2 * t ^ 3) : x ≤ L * (P * t ^ 2 + t / P) := by
  refine (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).1 <|
    (mul_pow L (P * t ^ 2 + t / P) 2).symm ▸ hx.trans (mul_le_mul_of_nonneg_left ?_ zero_le)
  rw [add_sq, mul_assoc, show P * t ^ 2 * (t / P) = t ^ 3 by
    rw [mul_comm P, mul_assoc, mul_div_cancel₀ _ hP.ne', ← pow_succ], two_mul]
  exact le_self_add.trans (le_add_self.trans le_self_add)

private theorem sum_size_withFree_le (f : BooleanFunction n) (hn : 0 < n)
    {P : ℚ≥0} (hP : 0 < P) (k : ℕ) (hk : k ≤ n) :
    (∑ ρ ∈ PartialAssignment.withFree (Fin n) k, (formulaSize (f ∘ ρ.fill) : ℚ≥0)) ≤
      #(PartialAssignment.withFree (Fin n) k) *
        ((P * ((k : ℚ≥0) / n) ^ 2 + ((k : ℚ≥0) / n) / P) * formulaSize f + 1) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · exact (sum_eq_zero fun ρ hρ => Nat.cast_eq_zero.2 <| formulaSize_eq_zero_of_dependsOn_empty
      fun _ _ _ => PartialAssignment.dependsOn_comp_fill_free f ρ fun j hj => by
        simp [card_eq_zero.1 (PartialAssignment.mem_withFree.1 hρ)] at hj).trans_le zero_le
  · rw [← Nat.cast_sum, mul_add, mul_one, mul_comm (_ + _), ← mul_assoc]
    refine (Nat.cast_le.2 (Nat.le_add_of_sub_le (b := #_) le_rfl)).trans
      ((Nat.cast_add _ _).trans_le (add_le_add (sq_bound_le _ _ _ _ hP ?_) le_rfl))
    rw [mul_pow, div_pow, ← mul_div_assoc, le_div_iff₀ (pow_pos (Nat.cast_pos.2 hn) 3),
      mul_assoc, mul_comm ((#(PartialAssignment.withFree (Fin n) k) : ℚ≥0) ^ 2)]
    simp only [← Nat.cast_pow, ← Nat.cast_mul]
    have hcard : #(PartialAssignment.empty : PartialAssignment (Fin n)).free = n :=
      (congrArg card PartialAssignment.free_empty).trans (card_univ.trans (Fintype.card_fin n))
    exact Nat.cast_le.2 <| (congrArg (fun m => _ * m ^ 3) hcard.symm).trans_le
      (sum_extensions_formulaSize_sub_card_sq_le f .empty hk0 (hcard.symm ▸ hk))

private theorem expect_decode_coord {Y : Type*} [Fintype Y] [Nonempty Y]
    (f : Y → ℚ≥0) (i : Fin n) : (𝔼 y : Fin n → Y, f (y i)) = 𝔼 y, f y := by
  classical
  simpa only [prod_singleton, id_eq] using
    (Probability.isKWiseIndependentHash_id (X := Fin n) (Y := Y) 1).expect_prod
      (T := {i}) (card_singleton i).le fun _ => f

private theorem expect_freeFrac_eq {Y : Type*} [Fintype Y] [Nonempty Y]
    (hn : 0 < n) (decode : Y → Option Bool) (p : ℚ≥0)
    (hp : (𝔼 y, if decode y = none then (1 : ℚ≥0) else 0) = p) :
    (𝔼 y : Fin n → Y, (#(PartialAssignment.free fun j => decode (y j)) : ℚ≥0) / n) = p := by
  simp only [← expect_div, PartialAssignment.free, ← sum_boole, expect_sum_comm,
    expect_decode_coord (fun y => if decode y = none then (1 : ℚ≥0) else 0), hp,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero (R := ℚ≥0).2 hn.ne')]

private theorem expect_freeFrac_sq_le {Y : Type*} [Fintype Y] [Nonempty Y]
    (hn : 0 < n) (decode : Y → Option Bool) (p : ℚ≥0)
    (hp : (𝔼 y, if decode y = none then (1 : ℚ≥0) else 0) = p) :
    (𝔼 y : Fin n → Y, ((#(PartialAssignment.free fun j => decode (y j)) : ℚ≥0) / n) ^ 2) ≤
      p ^ 2 + p / n := by
  classical
  have hn0 : (n : ℚ≥0) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  simp only [div_pow, ← expect_div, PartialAssignment.free, ← sum_boole]
  simp only [sq, sum_mul_sum, expect_sum_comm]
  refine (div_le_div_of_nonneg_right (sum_le_sum fun i _ => sum_le_sum
    (g := fun j => p * p + if i = j then p else 0) fun j _ => ?_) zero_le).trans_eq ?_
  · rcases eq_or_ne i j with rfl | hij
    · exact (expect_congr rfl fun _ _ => by split_ifs <;> simp only [mul_one, mul_zero]).trans_le
        (((expect_decode_coord _ i).trans hp).trans_le (ite_eq_left rfl ▸ le_add_self))
    · simpa only [prod_pair hij, id_eq, hp, hij, ↓reduceIte, add_zero] using
        ((Probability.isKWiseIndependentHash_id 2).expect_prod (T := {i, j}) (card_pair hij).le
          fun _ y => if decode y = none then (1 : ℚ≥0) else 0).le
  · simp only [sum_add_distrib, sum_ite_eq, mem_univ, ↓reduceIte, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, add_div, mul_div_mul_left _ _ hn0,
      mul_div_cancel_left₀ _ hn0]

private theorem expect_formulaSize_comp_independent_le
    {Y : Type*} [Fintype Y] [Nonempty Y] (decode : Y → Option Bool)
    {P q : ℚ≥0} (hP : 0 < P) (hn : P ^ 2 ≤ n)
    (hp : (𝔼 y, if decode y = none then (1 : ℚ≥0) else 0) = (P ^ 2)⁻¹)
    (hq : ∀ b : Bool, (𝔼 y, if decode y = some b then (1 : ℚ≥0) else 0) = q)
    (f : BooleanFunction n) :
    (𝔼 y : Fin n → Y,
      (formulaSize (f ∘ PartialAssignment.fill (fun j => decode (y j))) : ℚ≥0)) ≤
      (3 / P ^ 3) * formulaSize f + 1 := by
  have hnN : 0 < n := Nat.cast_pos.1 ((pow_pos hP 2).trans_le hn)
  refine (expect_cost_le_of_sum_withFree_le (fun (y : Fin n → Y) j => decode (y j)) _
    (fun k => (P ^ 2)⁻¹ ^ k * q ^ (n - k)) _
    (expect_decode_fiber_eq decode _ q hp hq) (sum_size_withFree_le f hnN hP)).trans ?_
  simp only [expect_add_distrib, ← expect_mul, Fintype.expect_const, ← mul_expect, ← expect_div,
    expect_freeFrac_eq hnN decode _ hp]
  refine add_le_add (mul_le_mul_of_nonneg_right ((add_le_add (mul_le_mul_of_nonneg_left
    ((expect_freeFrac_sq_le hnN decode _ hp).trans (add_le_add le_rfl
      ((div_le_div_of_nonneg_left zero_le (pow_pos hP 2) hn).trans_eq
        ((div_eq_mul_inv _ _).trans (sq _).symm)))) zero_le) le_rfl).trans_eq ?_) zero_le) le_rfl
  simp only [← two_mul, div_eq_mul_inv, ← inv_pow, ← pow_mul, ← pow_succ]
  rw [mul_left_comm, show P⁻¹ ^ (2 * 2) = P⁻¹ * P⁻¹ ^ 3 from pow_succ' P⁻¹ 3, ← mul_assoc P,
    mul_inv_cancel₀ hP.ne', one_mul, ← add_one_mul,
    show (2 : ℚ≥0) + 1 = 3 by exact_mod_cast (rfl : 2 + 1 = 3)]

/-- For limited-independence restrictions with free rate `p = 1 / P²`, the expected De Morgan
formula size is at most `(19 / P³) * formulaSize f + 4`, with shrinkage exponent `3/2`. -/
theorem expect_formulaSize_comp_hashFill_le {ι Y : Type*} [Fintype ι] [Fintype Y]
    [DecidableEq Y] [Nonempty Y] {h : ι → Fin n → Y} {d : ℕ}
    (hh : Probability.IsKWiseIndependentHash d h) (decode : Y → Option Bool)
    {P q : ℚ≥0} (hP : 0 < P) (hn : P ^ 2 ≤ n) (hdP : P ^ 3 ≤ d)
    (hp : (𝔼 y, if decode y = none then (1 : ℚ≥0) else 0) = (P ^ 2)⁻¹)
    (hq : ∀ b : Bool, (𝔼 y, if decode y = some b then (1 : ℚ≥0) else 0) = q)
    (f : BooleanFunction n) :
    (𝔼 i, (formulaSize (f ∘ PartialAssignment.fill (fun j => decode (h i j))) : ℚ≥0)) ≤
      (19 / P ^ 3) * formulaSize f + 4 := by
  have hd : 1 ≤ d := Nat.cast_le (α := ℚ≥0).1 <| (Nat.cast_one (R := ℚ≥0)).symm ▸
    (one_le_pow₀ ((one_le_pow_iff_of_nonneg hP.le two_ne_zero).1 ((inv_le_one₀ (pow_pos hP 2)).1 <|
      hp ▸ expect_le univ_nonempty fun _ _ => by split_ifs <;> simp only [le_rfl, zero_le]))).trans
        hdP
  refine le_trans (b := (2 * (3 / P ^ 3) + 8 / d) * formulaSize f + 2) (NNRat.cast_le (K := ℝ).1 ?_)
    (add_le_add (mul_le_mul_of_nonneg_right ?_ zero_le) (by exact_mod_cast (by decide : 2 ≤ 4)))
  · simpa only [NNRat.cast_add, NNRat.cast_mul, NNRat.cast_div, NNRat.cast_natCast,
      NNRat.cast_ofNat] using
      expect_formulaSize_comp_hashFill_le_of_independent (c := 3 / ((P ^ 3 : ℚ≥0) : ℝ))
        hd hh decode (fun G => by
          have hQ := (expect_formulaSize_comp_independent_le decode hP hn hp hq
            (G.eval interpretation)).trans (add_le_add (mul_le_mul_of_nonneg_left
              (Nat.cast_le.2 (formulaSize_le (F := G) fun _ => rfl)) zero_le) le_rfl)
          simpa only [Fintype.expect_eq_sum_div_card, ← Nat.cast_sum, NNRat.cast_div,
            NNRat.cast_natCast, NNRat.cast_add, NNRat.cast_mul, NNRat.cast_ofNat,
            NNRat.cast_one] using NNRat.cast_le (K := ℝ).2 hQ) f
  · refine (add_le_add le_rfl (div_le_div_of_nonneg_left zero_le (pow_pos hP 3) hdP)).trans ?_
    rw [mul_div_assoc', ← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast (by decide : 2 * 3 + 8 ≤ 19)) zero_le

end Cslib.Circuits.Boolean
