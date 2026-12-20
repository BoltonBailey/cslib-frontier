/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import CslibFrontier.Foundations.GroupTheory.Perm.InvariantSign
import Mathlib.Data.Finset.Sort

/-!
# Listing the columns of a determinant in two orders

A family `v` of `m` column vectors indexed by a finite type `O` gives a determinant once the columns
are listed, by an enumeration `e : Fin m ≃ O`. Listing them by `e₂` instead of `e₁` multiplies the
determinant by `-1` for every pair of columns that the two enumerations list in opposite orders
(`Cslib.ForMathlib.Matrix.det_of_cols_reorder`). This is `Matrix.det_permute'` with the sign of
the permutation counted by its inversions (`Cslib.ForMathlib.Equiv.Perm.sign_eq_prod_inversions`).

The elements of a finset are listed in increasing order of an injective key by
`Cslib.ForMathlib.Finset.enumBy`.

## Main definitions

* `Cslib.ForMathlib.Finset.enumBy`: the elements of a finset in increasing order of an injective
  key.
* `Cslib.ForMathlib.Matrix.inversionsBetween`: the pairs listed in opposite orders by two
  enumerations.

## Main results

* `Cslib.ForMathlib.Finset.enumBy_symm_lt_iff`,
  `Cslib.ForMathlib.Finset.enumBy_eq_of_strictMono`: `enumBy` is the increasing enumeration.
* `Cslib.ForMathlib.Matrix.det_of_cols_reorder`: the determinant in two orders of the columns.
-/

public section

namespace Cslib.ForMathlib.Finset

open _root_.Finset

variable {α β : Type*} [LinearOrder β] (key : α ↪ β) (s : Finset α) {m : ℕ} (hm : s.card = m)

/-- The elements of `s` listed in increasing order of an injective key. -/
noncomputable def enumBy : Fin m ≃ s :=
  letI : LinearOrder α := LinearOrder.lift' key key.injective
  (s.orderIsoOfFin hm).toEquiv

/-- The positions of two elements in the enumeration are in the order of their keys. -/
theorem enumBy_symm_lt_iff (a b : s) :
    (enumBy key s hm).symm a < (enumBy key s hm).symm b ↔ key a < key b :=
  letI : LinearOrder α := LinearOrder.lift' key key.injective
  (s.orderIsoOfFin hm).symm.lt_iff_lt

/-- An enumeration of `s` in increasing order of the keys is `enumBy`. -/
theorem enumBy_eq_of_strictMono (f : Fin m → α) (hf : ∀ i, f i ∈ s)
    (hmono : ∀ i j, i < j → key (f i) < key (f j)) (i : Fin m) :
    (enumBy key s hm i : α) = f i :=
  letI : LinearOrder α := LinearOrder.lift' key key.injective
  (congrFun (congrArg DFunLike.coe
    (orderEmbOfFin_unique' hm (f := OrderEmbedding.ofStrictMono f hmono) hf)) i).symm

end Cslib.ForMathlib.Finset

namespace Cslib.ForMathlib.Matrix

open _root_.Matrix _root_.Equiv _root_.Finset

variable {R : Type*} [CommRing R] {O : Type*} [Fintype O] {m : ℕ}

/-- The pairs of elements of `O` that the enumeration `e₂` lists in one order and `e₁` in the
other. -/
@[expose] def inversionsBetween (e₁ e₂ : Fin m ≃ O) : Finset (O × O) :=
  univ.filter fun p => e₂.symm p.1 < e₂.symm p.2 ∧ e₁.symm p.2 < e₁.symm p.1

/-- **Reordering columns.** Listing the columns `v` by `e₂` instead of `e₁` multiplies the
determinant by `-1` for every pair of columns listed in opposite orders. -/
theorem det_of_cols_reorder (v : O → Fin m → R) (e₁ e₂ : Fin m ≃ O) :
    (Matrix.of fun i j => v (e₂ j) i).det =
      (-1) ^ (inversionsBetween e₁ e₂).card * (Matrix.of fun i j => v (e₁ j) i).det := by
  set σ : Perm (Fin m) := e₂.trans e₁.symm
  have hsub : (Matrix.of fun i j => v (e₂ j) i) =
      (Matrix.of fun i j => v (e₁ j) i).submatrix id σ := by
    ext i j
    simp [σ]
  -- The inversions of `σ` are the pairs listed in opposite orders, read through `e₂`.
  have hcard : ((univ.filter fun p : Fin m × Fin m => p.1 < p.2).filter
      fun p => σ p.2 < σ p.1).card = (inversionsBetween e₁ e₂).card := by
    refine card_nbij' (fun p => (e₂ p.1, e₂ p.2)) (fun q => (e₂.symm q.1, e₂.symm q.2))
      ?_ ?_ (fun _ _ => by simp) (fun _ _ => by simp) <;>
      intro p hp <;> simp only [inversionsBetween, coe_filter, Set.mem_ofPred_eq] at hp ⊢ <;>
      simpa [σ] using hp
  have hs := Cslib.ForMathlib.Equiv.Perm.sign_eq_prod_inversions σ
  rw [prod_ite, prod_const_one, mul_one, prod_const, hcard] at hs
  rw [hsub, det_permute', hs]
  push_cast
  rfl

end Cslib.ForMathlib.Matrix
