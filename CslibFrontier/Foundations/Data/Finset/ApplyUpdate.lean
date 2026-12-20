/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, Mathlib.Algebra.BigOperators.Group.Finset.Piecewise)

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Products and sums over an updated function

Changing one argument of a function changes only the matching factor of a product (or summand of
a sum) whose factors depend on the arguments one at a time
(`Finset.prod_apply_update_of_mem`). Unlike Mathlib's `Finset.prod_update_of_mem`, the factors may
apply a different map `g j` to each argument and the arguments may have dependent types, and the
untouched factors are collected over `s.erase i`, the form produced by `Finset.mul_prod_erase`.
The additive counterparts are generated via `to_additive`, and `Fintype.sum_update_sub_add_eq`
packages conservative transfer of a value `a` between two distinct coordinates of a finite sum.

## Main results

* `Finset.prod_apply_update_of_mem`, `Finset.sum_apply_update_of_mem`: for `i ∈ s`,
  `∏ j ∈ s, g j (Function.update f i b j) = g i b * ∏ j ∈ s.erase i, g j (f j)` (and the additive
  analog).
* `Finset.prod_apply_update_of_notMem`, `Finset.sum_apply_update_of_notMem`: for `i ∉ s`,
  the product or sum is unchanged.
* `Fintype.sum_update_sub_add_eq`: subtracting and adding the same amount at distinct
  coordinates preserves the total sum.
-/

public section

namespace Finset

/-! ### Updating one coordinate in a product or sum -/

/-- Changing the argument at `i ∈ s` changes only the `i`-th factor of a product whose `j`-th
factor depends only on the `j`-th argument. -/
@[to_additive /-- Changing the argument at `i ∈ s` changes only the `i`-th summand of a sum whose
`j`-th summand depends only on the `j`-th argument. -/]
theorem prod_apply_update_of_mem {ι M : Type*} {α : ι → Type*} [CommMonoid M] [DecidableEq ι]
    {s : Finset ι} {i : ι} (hi : i ∈ s) (g : ∀ j, α j → M) (f : ∀ j, α j) (b : α i) :
    ∏ j ∈ s, g j (Function.update f i b j) = g i b * ∏ j ∈ s.erase i, g j (f j) := by
  rw [← mul_prod_erase s _ hi, Function.update_self]
  congr 1
  exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]

/-- Updating a coordinate outside the index set leaves the product of coordinate maps unchanged. -/
@[to_additive /-- Updating a coordinate outside the index set leaves the sum of coordinate maps
unchanged. -/]
theorem prod_apply_update_of_notMem {ι M : Type*} {α : ι → Type*} [CommMonoid M] [DecidableEq ι]
    {s : Finset ι} {i : ι} (hi : i ∉ s) (g : ∀ j, α j → M) (f : ∀ j, α j) (b : α i) :
    ∏ j ∈ s, g j (Function.update f i b j) = ∏ j ∈ s, g j (f j) := by
  change (∏ j ∈ s, Pi.map g (Function.update f i b) j) = ∏ j ∈ s, Pi.map g f j
  rw [Pi.map_update, prod_update_of_notMem hi]

end Finset

namespace Fintype

/-! ### Conservative transfer across coordinates -/

/-- Transferring `a` from coordinate `i` to a distinct coordinate `j` preserves the total sum. -/
theorem sum_update_sub_add_eq {ι M : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup M]
    (f : ι → M) {i j : ι} (hij : i ≠ j) (a : M) :
    ∑ k, Function.update (Function.update f i (f i - a)) j (f j + a) k = ∑ k, f k := by
  have hi : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
  rw [Finset.sum_update_of_mem (Finset.mem_univ j), Finset.sdiff_singleton_eq_erase,
    Finset.sum_update_of_mem hi, Finset.sdiff_singleton_eq_erase,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ j), ← Finset.add_sum_erase _ _ hi,
    ← add_assoc (f j + a), add_assoc (f j) a, add_comm a (f i - a),
    sub_add_cancel, add_assoc]

end Fintype
