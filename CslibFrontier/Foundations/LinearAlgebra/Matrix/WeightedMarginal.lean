/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Matrix rank under weighted marginalization

For a function on visible and hidden coordinates, group the coordinates into row
and column indices in any way. Sum out the hidden variables with one weight per
variable and value, retaining the same partition of the visible variables.

## Main results

* `Cslib.ForMathlib.Matrix.rank_weightedMarginal_le` bounds the resulting matrix rank by the
  original rank.
-/

public section

namespace Cslib.ForMathlib.Matrix

open _root_.Matrix Set

open Classical in
/-- Summing out input coordinates with a product of scalar weights cannot increase the
rank of a flattening. Both sides can contain hidden coordinates. The outer matrices sum over
extensions on their own side, leaving the visible coordinates fixed. -/
theorem rank_weightedMarginal_le {ι κ U K : Type*} [Finite ι] [Fintype κ] [DecidableEq κ]
    [Fintype U]
    [CommSemiring K] [StrongRankCondition K] (X : Set (ι ⊕ κ)) (F : (ι ⊕ κ → U) → K)
    (w : κ → U → K) :
    let Y := Sum.inl ⁻¹' X
    let e := Equiv.piEquivPiSubtypeProd (· ∈ X) fun _ => U
    let f := Equiv.piEquivPiSubtypeProd (· ∈ Y) fun _ => U
    (Matrix.of fun (p : Y → U) (q : ↥Yᶜ → U) =>
      ∑ y : κ → U, F (Sum.elim (f.symm (p, q)) y) * ∏ i, w i (y i)).rank ≤
    (Matrix.of fun (u : X → U) (v : ↥Xᶜ → U) => F (e.symm (u, v))).rank := by
  intro Y e f
  let := Fintype.ofFinite ι
  let vis (D : Set (ι ⊕ κ)) (u : D → U) (i : ↥(Sum.inl ⁻¹' D : Set ι)) :=
    u ⟨.inl i.val, i.prop⟩
  let wt (D : Set (ι ⊕ κ)) (u : D → U) :=
    ∏ i : ↥(Sum.inr ⁻¹' D : Set κ), w i.val (u ⟨.inr i.val, i.prop⟩)
  let A : Matrix (Y → U) (X → U) K :=
    Matrix.of fun p u => if vis X u = p then wt X u else 0
  let B : Matrix (↥Xᶜ → U) (↥Yᶜ → U) K :=
    Matrix.of fun v q => if vis Xᶜ v = q then wt Xᶜ v else 0
  let M := Matrix.of fun (u : X → U) (v : ↥Xᶜ → U) => F (e.symm (u, v))
  have h : (Matrix.of fun (p : Y → U) (q : ↥Yᶜ → U) =>
      ∑ y : κ → U, F (Sum.elim (f.symm (p, q)) y) * ∏ i, w i (y i)) = A * (M * B) := by
    ext p q
    rw [Matrix.of_apply, Matrix.mul_apply]
    simp_rw [Matrix.mul_apply, Finset.mul_sum]
    let t := (Equiv.sumArrowEquivProdArrow ι κ U).symm.trans e
    let g (x : ι → U) (y : κ → U) := F (Sum.elim x y) * ∏ i, w i (y i)
    have hh : (∑ y, g (f.symm (p, q)) y) =
        ∑ x, ∑ y, if x = f.symm (p, q) then g x y else 0 := by
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun x y =>
        if x = f.symm (p, q) then g x y else 0)]
      simp
    rw [hh, ← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
    refine Fintype.sum_equiv t _ _ ?_
    rintro ⟨x, y⟩
    let z := Sum.elim x y
    have hM : M (e z).1 (e z).2 = F z := congrArg F (e.symm_apply_apply z)
    have hw : wt X (e z).1 * wt Xᶜ (e z).2 = ∏ i, w i (y i) := by
      convert Fintype.prod_subtype_mul_prod_subtype (fun i => Sum.inr i ∈ X)
        (fun i => w i (y i)) using 2
      all_goals
        unfold wt
        congr 2
      exact Subsingleton.elim _ _
    change (if x = f.symm (p, q) then g x y else 0) =
      A p (e z).1 * (M (e z).1 (e z).2 * B (e z).2 q)
    simp only [hM, f.eq_symm_apply, Prod.ext_iff]
    have hl : vis X (e z).1 = (f x).1 := rfl
    have hr : vis Xᶜ (e z).2 = (f x).2 := rfl
    simp only [A, B, Matrix.of_apply, hl, hr, g, ← hw, ite_and, mul_ite, ite_mul, mul_zero,
      zero_mul, mul_left_comm]
    split_ifs <;> rfl
  rw [h]
  exact (rank_mul_le_right _ _).trans (rank_mul_le_left _ _)

end Cslib.ForMathlib.Matrix
