/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Foundations.Data.BitString
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Choose.Basic
import CslibFrontier.Foundations.Data.Fintype.AgreeOn
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Ring

/-!
# Two-colorings without large monochromatic rectangles

A fixed color on a rectangle of area `k * l` prescribes that many entries of a Boolean
matrix. Summing over both colors and all such rectangles gives a bipartite version of
the elementary counting argument for Ramsey graphs. This library-original application
allows different row and column sizes and a fixed bipartition.

## Main results

* `exists_no_monochromatic_rectangle_of_choose_lt` gives a sufficient condition for arbitrary
  finite row and column types.
* `Cslib.BitString.exists_no_monochromatic_rectangle` specializes this bound to two `n`-bit
  strings, ruling out monochromatic squares of side `2 * n + 2`.
-/

public section

open Cslib.ForMathlib.Fintype (card_filter_forall_mem_eq)

namespace Cslib

open Finset

/-- The union bound over rectangles and colors guarantees a Boolean matrix with no
monochromatic `k` by `l` submatrix when twice the number of rectangles is below `2 ^ (k * l)`. -/
theorem exists_no_monochromatic_rectangle_of_choose_lt {X Y : Type*} [Fintype X] [Fintype Y]
    {k l : ℕ} (h : (Fintype.card X).choose k * (Fintype.card Y).choose l * 2 < 2 ^ (k * l)) :
    ∃ E : X → Y → Bool, ∀ (A : Finset X) (B : Finset Y), k ≤ #A → l ≤ #B →
      ∀ b : Bool, ¬ ∀ x ∈ A, ∀ y ∈ B, E x y = b := by
  classical
  let R := (powersetCard k (univ : Finset X) ×ˢ powersetCard l (univ : Finset Y)) ×ˢ
    (univ : Finset Bool)
  let bad : (Finset X × Finset Y) × Bool → Finset (X × Y → Bool) :=
    fun ((A, B), b) => {f | ∀ p ∈ A ×ˢ B, f p = b}
  let N := Fintype.card (X × Y)
  have hlt : #(R.biUnion bad) < #(univ : Finset (X × Y → Bool)) := by
    rw [card_univ, Fintype.card_fun, Fintype.card_bool]
    refine lt_of_mul_lt_mul_right (a := 2 ^ (k * l)) ?_ (Nat.zero_le _)
    calc _ ≤ (∑ r ∈ R, #(bad r)) * 2 ^ (k * l) := Nat.mul_le_mul_right _ card_biUnion_le
      _ = ∑ _r ∈ R, 2 ^ N := by
        rw [sum_mul]
        refine sum_congr rfl ?_
        rintro ⟨⟨A, B⟩, b⟩ hr
        obtain ⟨⟨ha, hb⟩, -⟩ := by simpa only [R, mem_product] using hr
        change #{f : X × Y → Bool | ∀ p ∈ A ×ˢ B, f p = b} * 2 ^ (k * l) = _
        rw [card_filter_forall_mem_eq _ (fun _ => b), Fintype.card_bool,
          ← (mem_powersetCard.mp ha).2, ← (mem_powersetCard.mp hb).2, ← card_product,
          ← pow_add, card_compl, Nat.sub_add_cancel (card_le_univ _)]
      _ = #R * 2 ^ N := by simp
      _ < 2 ^ N * 2 ^ (k * l) := by
        rw [mul_comm (2 ^ N)]
        exact Nat.mul_lt_mul_of_pos_right (by simpa [R, card_powersetCard] using h)
          (Nat.two_pow_pos _)
  obtain ⟨f, -, hf⟩ := exists_mem_notMem_of_card_lt_card hlt
  refine ⟨Function.curry f, ?_⟩
  intro A B hA hB b hc
  obtain ⟨A', hA', ha⟩ := exists_subset_card_eq hA
  obtain ⟨B', hB', hb⟩ := exists_subset_card_eq hB
  refine hf (mem_biUnion.mpr ⟨((A', B'), b), by simp [R, ha, hb], ?_⟩)
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  rintro ⟨x, y⟩ hxy
  exact hc x (hA' (mem_product.mp hxy).1) y (hB' (mem_product.mp hxy).2)

/-- Some Boolean function of two `n`-bit strings avoids monochromatic rectangles
with both sides of size at least `2 * n + 2`. This is a nonconstructive existence bound. -/
theorem BitString.exists_no_monochromatic_rectangle (n : ℕ) :
    ∃ E : BitString n → BitString n → Bool, ∀ (A B : Finset (BitString n)),
      2 * n + 2 ≤ #A → 2 * n + 2 ≤ #B → ∀ b : Bool, ¬ ∀ x ∈ A, ∀ y ∈ B, E x y = b := by
  apply exists_no_monochromatic_rectangle_of_choose_lt
  refine (Nat.mul_le_mul_right 2 (Nat.mul_le_mul (Nat.choose_le_pow _ _)
    (Nat.choose_le_pow _ _))).trans_lt ?_
  simp only [BitString, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, ← pow_mul,
    ← pow_add, ← pow_succ]
  apply Nat.pow_lt_pow_right (by decide)
  ring_nf
  omega

end Cslib
