/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.SemiUnbounded.BalancedCircuit
public import CslibFrontier.Computability.Circuit.Boolean.SemiUnbounded.GateEncoding
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpaceLib
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunPropFinite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Sum
import CslibFrontier.Foundations.Data.Fin.Prod

/-!
# Workspace bounds for the balanced circuit's indices

The exact number of gates and the output gate ID can be computed within the
same asymptotic workspace budget as the surface count and round count. The
layer query also fits this budget when the queried gate ID does. With a
certificate for the start surface, the gate kind and ordered AND children
fit the same budget.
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

private def withIndexBlock {β : Type} (leftSize : ℕ) (left right : ℕ → β) (index : ℕ) : β :=
  if index < leftSize then left index else right (index - leftSize)

private theorem withIndexBlock_castAdd {β : Type} {m n : ℕ} (left right : ℕ → β) (index : Fin m) :
    withIndexBlock m left right (Fin.castAdd n index).val = left index.val := by
  simp only [withIndexBlock, Fin.val_castAdd, ite_eq_left index.isLt]

private theorem withIndexBlock_natAdd {β : Type} {m n : ℕ} (left right : ℕ → β) (index : Fin n) :
    withIndexBlock m left right (Fin.natAdd m index).val = right index.val := by
  simp only [withIndexBlock, Fin.val_natAdd, ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right _ _)),
    Nat.add_sub_cancel_left]

private inductive BalancedGateBlock
  | leafTrue | andTrue | orP | orQ | andPPlug | andQComp | andQLeft | andQRight | andAccept | output

private def balancedGateByIndex {β : Type} (S R : ℕ)
    (query : BalancedGateBlock → ℕ → β) : ℕ → β :=
  let layout := balancedGateLayout S R
  let low := withIndexBlock 1 (query .leafTrue) (query .andTrue)
  let low := withIndexBlock layout.orPStart low (query .orP)
  let low := withIndexBlock layout.orQStart low (query .orQ)
  let low := withIndexBlock layout.andPPlugStart low (query .andPPlug)
  let low := withIndexBlock layout.andQCompStart low (query .andQComp)
  let low := withIndexBlock layout.andQLeftStart low (query .andQLeft)
  let low := withIndexBlock layout.andQRightStart low (query .andQRight)
  let low := withIndexBlock layout.andAcceptStart low (query .andAccept)
  withIndexBlock layout.outputStart low (query .output)

private def packedGatePayload {S R : ℕ} : PackedBalancedGate S R → BalancedGateBlock × ℕ
  | .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl i)))))))) => (.leafTrue, i.val)
  | .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr i)))))))) => (.andTrue, i.val)
  | .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr i))))))) => (.orP, i.val)
  | .inl (.inl (.inl (.inl (.inl (.inl (.inr i)))))) => (.orQ, i.val)
  | .inl (.inl (.inl (.inl (.inl (.inr i))))) => (.andPPlug, i.val)
  | .inl (.inl (.inl (.inl (.inr i)))) => (.andQComp, i.val)
  | .inl (.inl (.inl (.inr i))) => (.andQLeft, i.val)
  | .inl (.inl (.inr i)) => (.andQRight, i.val)
  | .inl (.inr i) => (.andAccept, i.val)
  | .inr i => (.output, i.val)

private abbrev balancedGatePayload {S R : ℕ} (g : BalancedGate (Fin S) R) :
    BalancedGateBlock × ℕ :=
  packedGatePayload ((balancedGatePack S R) g)

private theorem balancedGateByIndex_eq {β : Type} (S R : ℕ) (query : BalancedGateBlock → ℕ → β)
    (g : BalancedGate (Fin S) R) :
    balancedGateByIndex S R query (balancedGateEquivFin S R g).val =
      query (balancedGatePayload g).1 (balancedGatePayload g).2 := by
  rw [balancedGateEquivFin, Equiv.trans_apply]
  dsimp only [balancedGatePayload]
  generalize balancedGatePack S R g = p
  rcases p with ((((((((i | i) | i) | i) | i) | i) | i) | i) | i) | i <;>
    dsimp (config := { failIfUnchanged := false }) only [balancedGateLayout] at i
  all_goals
    simp +instances only [PackedBalancedGate, balancedGateCount, balancedGateLayout,
      balancedGateByIndex, packedBalancedGateEquivFin, packedGatePayload, Equiv.trans_apply,
      Equiv.sumCongr_apply, Equiv.refl_apply, Sum.map_inl, Sum.map_inr, finSumFinEquiv_apply_left,
      finSumFinEquiv_apply_right, withIndexBlock_castAdd, withIndexBlock_natAdd]

private def balancedGateLayerAt (S R : ℕ) : ℕ → ℕ :=
  let layout := balancedGateLayout S R
  balancedGateByIndex S R fun
    | .leafTrue, _ => 0
    | .andTrue, _ => 1
    | .orP, index => 2 * (index / layout.pairWidth) + 2
    | .orQ, index => 2 * (index / layout.quadWidth) + 2
    | .andPPlug, index => 2 * (index / layout.quadWidth) + 3
    | .andQComp, index => 2 * (index / layout.sextWidth) + 3
    | .andQLeft, index | .andQRight, index => 2 * (index / layout.quintWidth) + 3
    | .andAccept, _ => 2 * R + 3
    | .output, _ => 2 * R + 4

private theorem balancedGateLayerAt_eq (S R : ℕ) (g : BalancedGate (Fin S) R) :
    balancedGateLayerAt S R (balancedGateEquivFin S R g).val = g.layer := by
  rw [balancedGateLayerAt, balancedGateByIndex_eq]
  cases g <;> simp +instances only [PackedBalancedGate, balancedGatePayload, packedGatePayload,
    balancedGatePack, Equiv.trans_apply, Equiv.coe_fn_mk, Equiv.sumCongr_apply,
    Equiv.prodCongr_apply, Equiv.refl_apply, Sum.map_inl, Sum.map_inr, Prod.map_apply,
    balancedGateLayout, BalancedGate.layer, finProdFinEquiv_val_div]

@[fun_prop]
private theorem withIndexBlock_inSpace {β : Type} {out : β ↪ List Bool}
    {leftSize index : α → ℕ} {left right : α → ℕ → β}
    (hm : ComputableInSpace leftSize enc encNat budget)
    (hi : ComputableInSpace index enc encNat budget)
    (hl : ComputableInSpace (fun x => left x (index x)) enc out budget)
    (hr : ComputableInSpace (fun x => right x (index x - leftSize x)) enc out budget) :
    ComputableInSpace (fun x => withIndexBlock (leftSize x) (left x) (right x) (index x))
      enc out budget := by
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
    simp only [balancedGateLayerAt, balancedGateByIndex, balancedGateLayout]
    fun_prop
  refine h.of_enc_eq fun x => congrArg encNat ?_
  rw [← balancedGateLayerAt_eq (S x) (R x) ((balancedGateEquivFin (S x) (R x)).symm (gate x)),
    Equiv.apply_symm_apply]

private def packIndex (radix major minor : ℕ) : ℕ := minor + radix * major

private theorem packIndex_fin {m n : ℕ} (major : Fin m) (minor : Fin n) :
    packIndex n major.val minor.val = (finProdFinEquiv (major, minor)).val := rfl

private def orPIndex (S R round pair : ℕ) : ℕ :=
  let layout := balancedGateLayout S R
  layout.orPStart + packIndex layout.pairWidth round pair

private def orQIndex (S R round quad : ℕ) : ℕ :=
  let layout := balancedGateLayout S R
  layout.orQStart + packIndex layout.quadWidth round quad

private theorem balancedGateEquivFin_orP_val (S R : ℕ) (r : Fin (R + 1)) (u v : Fin S) :
    (balancedGateEquivFin S R (.orP r u v)).val =
      orPIndex S R r.val (finProdFinEquiv (u, v)).val := rfl

private theorem balancedGateEquivFin_orQ_val (S R : ℕ) (r : Fin (R + 1)) (u v x y : Fin S) :
    (balancedGateEquivFin S R (.orQ r u v x y)).val =
      orQIndex S R r.val (finProdFinEquiv (finProdFinEquiv (u, v), finProdFinEquiv (x, y))).val :=
  rfl

private def andSideKindInBlock (S R index : ℕ) (isLeft : Bool) : GateKind ℕ :=
  let layout := balancedGateLayout S R
  let pairs := layout.pairWidth
  let width := layout.quintWidth
  let round := index / width
  let payload := index % width
  let uwvx := payload / S
  let uw := uwvx / pairs
  let vx := uwvx % pairs
  let wv := packIndex S (uw % S) (vx / S)
  let xy := packIndex S (vx % S) (payload % S)
  if isLeft then
    .and (.binary (orPIndex S R round uw) (orQIndex S R round (packIndex pairs wv xy)))
  else
    .and (.binary (orQIndex S R round (packIndex pairs uw xy)) (orPIndex S R round wv))

private def balancedGateKindInBlock (S R start : ℕ) : BalancedGateBlock → ℕ → GateKind ℕ :=
  let layout := balancedGateLayout S R
  let pairs := layout.pairWidth
  let quads := layout.quadWidth
  fun
    | .leafTrue, _ => .leaf true
    | .andTrue, _ => .and (.unary 0)
    | .orP, _ | .orQ, _ | .output, _ => .or
    | .andPPlug, index =>
      let round := index / quads
      let uvxy := index % quads
      .and (.binary (orQIndex S R round uvxy) (orPIndex S R round (uvxy % pairs)))
    | .andQComp, index =>
      let round := index / layout.sextWidth
      let payload := index % layout.sextWidth
      let uvab := payload / pairs
      let xy := payload % pairs
      .and (.binary (orQIndex S R round uvab)
        (orQIndex S R round (packIndex pairs (uvab % pairs) xy)))
    | .andQLeft, index => andSideKindInBlock S R index true
    | .andQRight, index => andSideKindInBlock S R index false
    | .andAccept, v => .and (.unary (orPIndex S R R (packIndex S start v)))

private theorem balancedGateKindAt_eq (S R : ℕ) (start : Fin S) (g : BalancedGate (Fin S) R) :
    balancedGateByIndex S R (balancedGateKindInBlock S R start.val)
      (balancedGateEquivFin S R g).val =
    (g.kind start).map (fun c => (balancedGateEquivFin S R c).val) := by
  rw [balancedGateByIndex_eq]
  cases g <;> simp +instances only [PackedBalancedGate, balancedGatePayload, packedGatePayload,
    balancedGatePack, Equiv.trans_apply, Equiv.coe_fn_mk, Equiv.sumCongr_apply,
    Equiv.prodCongr_apply, Equiv.refl_apply, Sum.map_inl, Sum.map_inr, Prod.map_apply,
    balancedGateLayout, balancedGateKindInBlock, BalancedGate.kind, GateKind.map, AndInputs.map,
    finProdFinEquiv_val_div, finProdFinEquiv_val_mod, packIndex_fin,
    andSideKindInBlock, ite_true, Bool.false_eq_true, ite_false, balancedGateEquivFin_orP_val,
    balancedGateEquivFin_orQ_val, Fin.val_castSucc, Fin.val_last]
  rfl

@[fun_prop]
private theorem budget_andUnary {child : α → ℕ}
    (hc : ComputableInSpace child enc encNat budget) :
    ComputableInSpace (fun x => GateKind.and (.unary (child x))) enc (encGateKind encNat) budget :=
  (budget_sumInr (encB := encBool) (budget_sumInl (encC := encUnit)
    (budget_sumInl (encC := encPair encNat encNat) hc))).of_enc_eq fun _ => rfl

@[fun_prop]
private theorem budget_andBinary {left right : α → ℕ}
    (hl : ComputableInSpace left enc encNat budget)
    (hr : ComputableInSpace right enc encNat budget) :
    ComputableInSpace (fun x => GateKind.and (.binary (left x) (right x)))
      enc (encGateKind encNat) budget :=
  (budget_sumInr (encB := encBool) (budget_sumInl (encC := encUnit)
    (budget_sumInr (encB := encNat) (budget_prod hl hr)))).of_enc_eq fun _ => rfl

/-- Query the kind of a valid gate ID, including its ordered AND children, within the supplied
workspace budget. -/
theorem balancedCircuitFin_kind_inSpace {gate : ∀ x, Fin (balancedGateCount (S x) (R x))}
    {start : ∀ x, Fin (S x)} {accept : ∀ x, Fin (S x) → Prop}
    {stay : ∀ x, Fin (S x) → Fin (S x) → Prop}
    {pushPop : ∀ x, Fin (S x) → Fin (S x) → Fin (S x) → Fin (S x) → Prop}
    (hS : ComputableInSpace S enc encNat budget)
    (hR : ComputableInSpace R enc encNat budget)
    (hs : ComputableInSpace (fun x => (start x).val) enc encNat budget)
    (hg : ComputableInSpace (fun x => (gate x).val) enc encNat budget) :
    ComputableInSpace
      (fun x => ((balancedCircuitFin (start x) (accept x) (stay x) (pushPop x) (R x)).kind
        (gate x)).map Fin.val) enc (encGateKind encNat) budget := by
  have h : ComputableInSpace
      (fun x => balancedGateByIndex (S x) (R x) (balancedGateKindInBlock (S x) (R x) (start x).val)
        (gate x).val) enc (encGateKind encNat) budget := by
    unfold balancedGateByIndex balancedGateKindInBlock andSideKindInBlock orPIndex orQIndex
      packIndex
    dsimp only [balancedGateLayout]
    fun_prop
  refine h.of_enc_eq fun x => congrArg (encGateKind encNat) ?_
  let g := (balancedGateEquivFin (S x) (R x)).symm (gate x)
  have hindex : balancedGateEquivFin (S x) (R x) g = gate x := Equiv.apply_symm_apply _ _
  rw [← hindex, balancedGateKindAt_eq]
  simp only [balancedCircuitFin, LayeredSemiUnboundedCircuit.reindex, balancedCircuit,
    Equiv.symm_apply_apply]
  cases g.kind (start x) with
  | leaf _ | or => rfl
  | and inputs => cases inputs <;> rfl

end Cslib.Circuits.Boolean
