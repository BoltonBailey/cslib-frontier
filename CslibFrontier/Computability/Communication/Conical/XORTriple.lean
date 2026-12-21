/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Logic.Equiv.Fin.Basic
import CslibFrontier.Foundations.Data.Finset.ExpectPi
import Mathlib.Algebra.Order.BigOperators.Expect

/-!
# Random triples in three disjoint blocks

Each row samples one variable from each of three blocks of size `n`. The block
labels ensure that the three variables are distinct. Independence within and
between rows gives a bound for a specified collection of rows to use only a
prescribed set of variables, without requiring the rows themselves to be distinct.
-/

public section

namespace Cslib.Communication.Conical

open Finset
open Cslib.ForMathlib.Fintype (prod_expect)
open scoped BigOperators

variable {m n : ℕ}

/-- The three variables of row `i`, one in each block of size `n`. -/
@[expose] def tripleSet (f : Fin m → Fin 3 → Fin n) (i : Fin m) : Finset (Fin (3 * n)) :=
  univ.image fun j => finProdFinEquiv (j, f i j)

theorem tripleSet_card (f : Fin m → Fin 3 → Fin n) (i : Fin m) :
    (tripleSet f i).card = 3 := by
  rw [tripleSet, card_image_of_injective, card_univ, Fintype.card_fin]
  exact fun _ _ h => congrArg Prod.fst (finProdFinEquiv.injective h)

/-- A sample from a single block can hit at most `K.card` positions of that block. -/
private theorem one_draw (K : Finset (Fin (3 * n))) (j : Fin 3) :
    (𝔼 x : Fin n, if finProdFinEquiv (j, x) ∈ K then (1 : ℝ) else 0) ≤
      (K.card : ℝ) / n := by
  rw [Fintype.expect_eq_sum_div_card, sum_boole, Fintype.card_fin]
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (Nat.cast_nonneg _)
  refine card_le_card_of_injOn (fun x => finProdFinEquiv (j, x)) ?_ ?_
  · exact fun _ h => (mem_filter.mp h).2
  · exact fun _ _ _ _ h => congrArg Prod.snd (finProdFinEquiv.injective h)

private theorem one_row (K : Finset (Fin (3 * n))) :
    (𝔼 g : Fin 3 → Fin n, if (univ.image fun j => finProdFinEquiv (j, g j)) ⊆ K then
      (1 : ℝ) else 0) ≤ ((K.card : ℝ) / n) ^ 3 := by
  let hit (j : Fin 3) (x : Fin n) : ℝ := if finProdFinEquiv (j, x) ∈ K then 1 else 0
  calc
    _ = 𝔼 g : Fin 3 → Fin n, ∏ j, hit j (g j) := by
      refine expect_congr rfl fun g _ => ?_
      simp [hit, Fintype.prod_boole, image_subset_iff]
    _ = ∏ j, 𝔼 x, hit j x := (prod_expect hit).symm
    _ ≤ ∏ _j : Fin 3, (K.card : ℝ) / n := by
      refine prod_le_prod₀ (fun j _ => expect_nonneg fun x _ => ?_) (fun j _ => one_draw K j)
      unfold hit
      split <;> simp
    _ = _ := by rw [prod_const, card_univ, Fintype.card_fin]

/-- For fixed rows `S` and a fixed set of variables `K`, each of the `3 * S.card`
independent draws costs at most the proportion `K.card / n`. -/
theorem tripleSet_expect_le (hn : 1 ≤ n) (S : Finset (Fin m)) (K : Finset (Fin (3 * n))) :
    (𝔼 f : Fin m → Fin 3 → Fin n, if S.biUnion (tripleSet f) ⊆ K then (1 : ℝ) else 0) ≤
      ((K.card : ℝ) / n) ^ (3 * S.card) := by
  let : NeZero n := ⟨Nat.one_le_iff_ne_zero.mp hn⟩
  let good (g : Fin 3 → Fin n) : ℝ :=
    if (univ.image fun j => finProdFinEquiv (j, g j)) ⊆ K then 1 else 0
  let test (i : Fin m) (g : Fin 3 → Fin n) : ℝ := if i ∈ S then good g else 1
  calc
    _ = 𝔼 f : Fin m → Fin 3 → Fin n, ∏ i, test i (f i) := by
      refine expect_congr rfl fun f _ => ?_
      simp only [test, ← prod_filter, filter_mem_eq_inter, univ_inter, good,
        Finset.prod_boole, biUnion_subset_iff_forall_subset, tripleSet]
      split <;> rfl
    _ = ∏ i, 𝔼 g, test i g := (prod_expect test).symm
    _ = ∏ _i ∈ S, 𝔼 g, good g := by
      rw [← prod_subset (f := fun i => 𝔼 g, test i g) (subset_univ S) (by
        intro i _ hi
        simp [test, hi])]
      exact prod_congr rfl fun i hi => by simp [test, hi]
    _ ≤ ∏ _i ∈ S, ((K.card : ℝ) / n) ^ 3 := by
      refine prod_le_prod₀ (fun _ _ => expect_nonneg fun g _ => ?_) (fun _ _ => one_row K)
      unfold good
      split <;> simp
    _ = _ := by rw [prod_const, pow_mul]

end Cslib.Communication.Conical
