/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Nat.Factorial.Basic
import CslibFrontier.Foundations.GroupTheory.Perm.Counting
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Counting permutations by their image on a finite subset

A uniform permutation of `Fin n` maps a `k`-element subset `S_x` to each `k`-element subset `U`
equally often, `k! * (n - k)!` times (`Equiv.Perm.card_filter_image_eq`). Consequently, the number
of permutations `σ` whose image `S_x.image σ` satisfies a predicate `P` equals the number of
`k`-element subsets satisfying `P` multiplied by `k! * (n - k)!`
(`Cslib.ForMathlib.Finset.perm_image_card_eq_subset_card_mul`).
-/

public section

namespace Cslib.ForMathlib.Finset

open _root_.Finset

/-- Counting permutations of `Fin n` whose image on a `k`-element subset `S_x` satisfies `P`. -/
theorem perm_image_card_eq_subset_card_mul {n k : ℕ} (S_x : Finset (Fin n)) (hSx : S_x.card = k)
    (P : Finset (Fin n) → Prop) [DecidablePred P] :
    (univ.filter fun σ : Equiv.Perm (Fin n) => P (S_x.image (σ : Fin n → Fin n))).card =
      (univ.filter fun U : Finset (Fin n) => U.card = k ∧ P U).card *
        (k.factorial * (n - k).factorial) := by
  let U_set := univ.filter fun U : Finset (Fin n) => U.card = k ∧ P U
  have hpart := card_eq_sum_card_fiberwise
    (f := fun σ : Equiv.Perm (Fin n) => S_x.image (σ : Fin n → Fin n))
    (s := univ.filter fun σ : Equiv.Perm (Fin n) => P (S_x.image (σ : Fin n → Fin n)))
    (t := U_set) (fun σ hσ => by
      refine mem_filter.mpr ⟨mem_univ _, ?_, (mem_filter.mp hσ).2⟩
      rw [card_image_of_injective _ σ.injective, hSx])
  rw [hpart]
  refine (sum_congr rfl fun U hU => ?_).trans (sum_const_nat fun _ _ => rfl)
  have hUk : U.card = k := (mem_filter.mp hU).2.1
  have hPU : P U := (mem_filter.mp hU).2.2
  have hfiber_filter :
      ((univ.filter fun σ : Equiv.Perm (Fin n) =>
          P (S_x.image (σ : Fin n → Fin n))).filter
        fun σ : Equiv.Perm (Fin n) => S_x.image (σ : Fin n → Fin n) = U) =
      univ.filter fun σ : Equiv.Perm (Fin n) => S_x.image (σ : Fin n → Fin n) = U := by
    ext σ
    simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
    exact fun h => h ▸ hPU
  rw [hfiber_filter, Equiv.Perm.card_filter_image_eq, ite_eq_left (hSx.trans hUk.symm), hSx,
    Fintype.card_fin]

end Cslib.ForMathlib.Finset
