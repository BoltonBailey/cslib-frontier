/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkGridExpansion

/-!
# Local field widths of a physical shrinking term

Balancing one thick bundle over three times as many AB demands preserves an old
uniform width bound. CD keeps its old width. The fixed conversion grid then bounds
every repeated-copy field, selector-bearing supply wire, and physical slot by a
constant times the old width plus one, uniformly over choices of payload and layout.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking

open SixPartyLayout Geometry Finset

namespace Geometry.BundleOrder

variable {X T L : Type*} {d W : ℕ} [AddGroup T] {G : Geometry X T L d} (O : G.BundleOrder)
    (w : Dart X T L d → ℕ) (hw : ∀ e, w e ≤ W)
include hw

/-- A concatenated AB field at a bundle end has at most the number of thick arcs
times the largest original width, without requiring equal original widths. -/
theorem concatWidth_le (b : Bundle X T L d) : ∑ j, w (O.abArc b j) ≤ quarter d * W := by
  simpa using sum_le_sum (s := univ) (fun j _ => hw (O.abArc b j))

/-- Both demand widths are bounded by the largest original wire width. -/
theorem demandAt_le (m : G.Motif) (e : Demand) : O.demandAt w m e ≤ W := by
  let bi := O.motifOrder.symm m
  cases e with
  | ab =>
    apply Cslib.ForMathlib.Fin.balancedBlockSize_le_of_le_mul
    exact (O.concatWidth_le w hw bi.1).trans (Nat.mul_le_mul_right W (by omega))
  | cd => exact hw (O.cdArc bi.1 bi.2)

end Geometry.BundleOrder

namespace ShrinkGrid

variable {K : Type*} (S : ShrinkGrid K) {X T L : Type*} {d W : ℕ} [AddGroup T]
    {G : Geometry X T L d} (O : G.BundleOrder) (w : Dart X T L d → ℕ) (hw : ∀ e, w e ≤ W)
/-- Linear coefficient for surviving fields at the fixed grid. -/
@[expose] def fieldFactor := S.power + univ.sup (fun z => (S.shape z).bound)

include hw

/-- A repeated shrinking map uses at most the incoming maximum width plus one copies. -/
theorem copies_le (m : G.Motif) :
    gridCopies (O.demandAt w m) S.resolution S.power ≤ W + 1 :=
  Nat.add_le_add_right ((Nat.div_le_self _ _).trans
    (max_le (O.demandAt_le w hw m .ab) (O.demandAt_le w hw m .cd))) 1

/-- The target widths across all copies sum to at most
`(W + 1) * (S.power * S.resolution)`. -/
theorem targetField_le (m : G.Motif) (z : Demand → Fin (S.resolution + 1)) (p : Party) :
    let u := gridCopies (O.demandAt w m) S.resolution S.power
    (∑ _ : Fin u, targetWidth (fun e => S.power * (z e).val) p) ≤
      (W + 1) * (S.power * S.resolution) := by
  dsimp only
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  apply Nat.mul_le_mul (S.copies_le O w hw m)
  cases p <;> first
    | exact Nat.mul_le_mul_left _ (Nat.le_of_lt_succ (z _).isLt)
    | exact Nat.zero_le _

/-- Selector headers and payload together have width at most `(W + 1) * S.fieldFactor`. -/
theorem supplyField_le (m : G.Motif) (z : Demand → Fin (S.resolution + 1)) (e : Supply)
    (v : AdmittedPayload (O.demandAt w m) S.rate S.allowance
      (gridCopies (O.demandAt w m) S.resolution S.power) S.power (S.shape z).bound) :
    v.width e ≤ (W + 1) * S.fieldFactor := by
  let u := gridCopies (O.demandAt w m) S.resolution S.power
  have hcap : (v.val e).val ≤ u * (S.shape z).bound := Nat.le_of_lt_succ (v.val e).isLt
  calc
    _ ≤ u * S.power + u * (S.shape z).bound := Nat.add_le_add_left hcap _
    _ = u * (S.power + (S.shape z).bound) := (Nat.mul_add ..).symm
    _ ≤ (W + 1) * S.fieldFactor := Nat.mul_le_mul (S.copies_le O w hw m)
      (Nat.add_le_add_left (le_sup (f := fun z' => (S.shape z').bound) (mem_univ z)) _)

/-- The same linear bound holds after balanced subdivision and zero-width padding. -/
theorem paddedField_le (first : Bool) {out : ℕ} (z : G.Motif → Demand → Fin (S.resolution + 1))
    (k : (m : G.Motif) → AdmittedPayload (O.demandAt w m) S.rate S.allowance
      (gridCopies (O.demandAt w m) S.resolution S.power) S.power (S.shape (z m)).bound)
    (a : G.PaddedSlot first out) :
    G.paddedWidth (fun m => (k m).width) a ≤
      (W + 1) * S.fieldFactor := by
  obtain ⟨e, m, i⟩ | pad := a
  · have h := S.supplyField_le O w hw m (z m) e (k m)
    apply le_trans _ h
    exact (single_le_sum (fun j _ => Nat.zero_le _) (mem_univ i)).trans_eq
      (Cslib.ForMathlib.Fin.sum_balancedBlockSize ((k m).width e) i.pos)
  · exact Nat.zero_le _

end ShrinkGrid

end Cslib.Circuits.Frontier.ShrinkPacking
