/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.SemiUnbounded.BalancedCircuit
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpaceLib
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunPropFinite
import CslibFrontier.Foundations.Data.Fin.Prod

/-!
# Workspace bounds for the balanced circuit's indices

The exact number of gates and the output gate ID can be computed within the
same asymptotic workspace budget as the surface count and round count. The
layer query also fits this budget when the queried gate ID does.
-/

public section

namespace Cslib.Circuits.Boolean

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace

variable {α : Type} {enc : α ↪ List Bool} {budget S R : α → ℕ}

/-- The gate count is computed within the supplied workspace for the two binary dimensions. -/
theorem balancedGateCount_inSpace
    (hS : ComputableInSpace S enc encNat budget)
    (hR : ComputableInSpace R enc encNat budget) :
    ComputableInSpace (fun x => balancedGateCount (S x) (R x)) enc encNat budget := by
  simp only [balancedGateCount, balancedGateLayout]
  fun_prop

/-- The circuit's output gate occupies its final index. -/
theorem balancedOutputGate_val (S R : ℕ) :
    (balancedOutputGate S R).val = balancedGateCount S R - 1 := by
  rfl

/-- The output ID is computed within the same workspace as the gate count. -/
theorem balancedOutputGate_inSpace
    (hS : ComputableInSpace S enc encNat budget)
    (hR : ComputableInSpace R enc encNat budget) :
    ComputableInSpace (fun x => (balancedOutputGate (S x) (R x)).val) enc encNat budget := by
  simpa only [balancedOutputGate_val] using budget_natPred (balancedGateCount_inSpace hS hR)

private def withIndexBlock (leftSize : ℕ) (left right : ℕ → ℕ) (index : ℕ) : ℕ :=
  if index < leftSize then left index else right (index - leftSize)

private theorem withIndexBlock_castAdd {m n : ℕ} (left right : ℕ → ℕ) (index : Fin m) :
    withIndexBlock m left right (Fin.castAdd n index).val = left index.val := by
  simp only [withIndexBlock, Fin.val_castAdd, ite_eq_left index.isLt]

private theorem withIndexBlock_natAdd {m n : ℕ} (left right : ℕ → ℕ) (index : Fin n) :
    withIndexBlock m left right (Fin.natAdd m index).val = right index.val := by
  simp only [withIndexBlock, Fin.val_natAdd, ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right _ _)),
    Nat.add_sub_cancel_left]

private def balancedGateLayerAt (S R : ℕ) : ℕ → ℕ :=
  let layout := balancedGateLayout S R
  let evenLayer width index := 2 * (index / width) + 2
  let oddLayer width index := 2 * (index / width) + 3
  let low := withIndexBlock 1 (fun _ => 0) (fun _ => 1)
  let low := withIndexBlock layout.orPStart low (evenLayer layout.pairWidth)
  let low := withIndexBlock layout.orQStart low (evenLayer layout.quadWidth)
  let low := withIndexBlock layout.andPPlugStart low (oddLayer layout.quadWidth)
  let low := withIndexBlock layout.andQCompStart low (oddLayer layout.sextWidth)
  let low := withIndexBlock layout.andQLeftStart low (oddLayer layout.quintWidth)
  let low := withIndexBlock layout.andQRightStart low (oddLayer layout.quintWidth)
  let low := withIndexBlock layout.andAcceptStart low (fun _ => 2 * R + 3)
  withIndexBlock layout.outputStart low (fun _ => 2 * R + 4)

private theorem balancedGateLayerAt_eq (S R : ℕ) (g : BalancedGate (Fin S) R) :
    balancedGateLayerAt S R (balancedGateEquivFin S R g).val = g.layer := by
  cases g <;> simp +instances only [balancedGateCount, balancedGateLayout,
    balancedGateLayerAt, balancedGateEquivFin,
    BalancedGate.layer,
    Equiv.trans_apply, Equiv.coe_fn_mk, Equiv.sumCongr_apply, Equiv.prodCongr_apply,
    Equiv.refl_apply, Sum.map_inl, Sum.map_inr, Prod.map_apply,
    finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, withIndexBlock_castAdd,
    withIndexBlock_natAdd, finProdFinEquiv_val_div]

@[fun_prop]
private theorem withIndexBlock_inSpace {leftSize index : α → ℕ} {left right : α → ℕ → ℕ}
    (hm : ComputableInSpace leftSize enc encNat budget)
    (hi : ComputableInSpace index enc encNat budget)
    (hl : ComputableInSpace (fun x => left x (index x)) enc encNat budget)
    (hr : ComputableInSpace (fun x => right x (index x - leftSize x)) enc encNat budget) :
    ComputableInSpace (fun x => withIndexBlock (leftSize x) (left x) (right x) (index x))
      enc encNat budget := by
  unfold withIndexBlock
  exact budget_iteProp (budget_natLt hi hm) hl hr

/-- Query the layer of a valid gate ID within the supplied workspace budget. -/
theorem balancedCircuitFin_layer_inSpace {gate : ∀ x, Fin (balancedGateCount (S x) (R x))}
    {start : ∀ x, Fin (S x)} {accept : ∀ x, Fin (S x) → Prop}
    {stay : ∀ x, Fin (S x) → Fin (S x) → Prop}
    {pushPop : ∀ x, Fin (S x) → Fin (S x) → Fin (S x) → Fin (S x) → Prop}
    (hS : ComputableInSpace S enc encNat budget)
    (hR : ComputableInSpace R enc encNat budget)
    (hg : ComputableInSpace (fun x => (gate x).val) enc encNat budget) :
    ComputableInSpace
      (fun x => (balancedCircuitFin (start x) (accept x) (stay x) (pushPop x) (R x)).layer
        (gate x)) enc encNat budget := by
  change ComputableInSpace (fun x => ((balancedGateEquivFin (S x) (R x)).symm (gate x)).layer)
    enc encNat budget
  have h : ComputableInSpace (fun x => balancedGateLayerAt (S x) (R x) (gate x).val)
      enc encNat budget := by
    simp only [balancedGateLayerAt, balancedGateLayout]
    fun_prop
  refine h.of_enc_eq fun x => congrArg encNat ?_
  rw [← balancedGateLayerAt_eq (S x) (R x) ((balancedGateEquivFin (S x) (R x)).symm (gate x)),
    Equiv.apply_symm_apply]

end Cslib.Circuits.Boolean
