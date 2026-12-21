/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryMotifOrder

/-!
# Enumerating every retained and padding arc of a numbered shrinking child

The retained prefix visits motifs in descriptor order, then the eight supply columns and the
subdivisions of each column. The padding suffix visits numbered positions and their padding
indices. This order gives a dense scratch array before the scatter to outgoing child arc number.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

open Geometry SixPartyLayout

variable {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
    {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (step : ShrinkVertexStep A B)

local notation "M" => bundleCount n j r * (3 * quarter (2 ^ j))
local notation "V" => (n * 2 ^ tagBits (2 ^ j)) * 2 ^ r

/-- Subdivision counts in the physical eight-column supply order. -/
@[expose] def cutCounts (d out : ℕ) (first : Bool) (c : Fin 8) : ℕ :=
  keptCount d out first (supplyOrder c)

local notation "cols" => cutCounts (2 ^ j) out step.layout
local notation "gap" => out - physicalDegree (2 ^ j) out step.layout

/-- Motif, supply column and subdivision index determine the actual retained slot. -/
private def retainedCoordinates :
    Fin M × (Σ c : Fin 8, Fin (cols c)) ≃ step.geometry.PhysicalSlot step.layout out :=
  let reorder : Fin M × (Σ c : Fin 8, Fin (cols c)) ≃
      Σ c : Fin 8, step.geometry.Motif × Fin (cols c) :=
    { toFun := fun ⟨i, c, s⟩ => ⟨c, step.motifAt i, s⟩
      invFun := fun ⟨c, m, s⟩ => ⟨step.motifAt.symm m, c, s⟩
      left_inv := by rintro ⟨i, c, s⟩; simp
      right_inv := by rintro ⟨c, m, s⟩; simp }
  reorder.trans (Equiv.sigmaCongrLeft (β := fun e => step.geometry.Motif ×
    Fin (keptCount (2 ^ j) out step.layout e)) supplyOrder)

/-- Scratch rows in motif-major order, followed by position-major padding. -/
def slotRow : Fin (M * (∑ c, cols c) + V * gap) ≃ step.geometry.PaddedSlot step.layout out :=
  let retained := finProdFinEquiv.symm.trans
    (((Equiv.refl (Fin M)).prodCongr finSigmaFinEquiv.symm).trans step.retainedCoordinates)
  let number := (compactPosition (n := n) (k := tagBits (2 ^ j)) (r := r)).trans
    (finCongr (Nat.mul_assoc _ _ _).symm)
  let padding := finProdFinEquiv.symm.trans
    (number.symm.prodCongr (Equiv.refl (Fin gap)))
  finSumFinEquiv.symm.trans (retained.sumCongr padding)

/-- The row for one retained subdivision is obtained by one public column prefix. -/
theorem slotRow_retained (i : Fin M) (c : Fin 8) (s : Fin (cols c)) :
    (step.slotRow.symm (.inl ⟨supplyOrder c, step.motifAt i, s⟩)).val =
      i.val * (∑ a, cols a) + Packing.offset cols id c + s.val := by
  let t : Fin (∑ a, cols a) := finSigmaFinEquiv ⟨c, s⟩
  let a := finProdFinEquiv (i, t)
  have row : step.slotRow (Fin.castAdd (V * gap) a) =
      .inl ⟨supplyOrder c, step.motifAt i, s⟩ := by
    unfold slotRow retainedCoordinates
    simp only [Equiv.trans_apply,
      finSumFinEquiv_symm_apply_castAdd, Equiv.sumCongr_apply, Equiv.coe_trans,
      Equiv.prodCongr_apply, Equiv.coe_refl, Sum.map_inl, Function.comp_apply,
      Equiv.symm_apply_apply, Prod.map_apply, id_eq, Sum.inl.injEq, a, t]
    rfl
  rw [← row, Equiv.symm_apply_apply]
  have ht : t.val = Packing.offset cols id c + s.val := by
    rw [Packing.offset_id_eq_sum]
    exact finSigmaFinEquiv_apply ⟨c, s⟩
  change t.val + (∑ a, cols a) * i.val = _
  rw [ht, Nat.mul_comm]
  omega

/-- Padding follows the retained prefix at a constant stride for each numbered position. -/
theorem slotRow_padding (v : Position (Fin n) (Fin (tagBits (2 ^ j)) → ZMod 2) (BitString r))
    (s : Fin gap) :
    (step.slotRow.symm (.inr (v, s))).val = M * (∑ a, cols a) +
      (compactPosition v).val * gap + s.val := by
  let a := finProdFinEquiv (Fin.cast (Nat.mul_assoc _ _ _).symm (compactPosition v), s)
  have row : step.slotRow (Fin.natAdd (M * (∑ c, cols c)) a) = .inr (v, s) := by
    unfold slotRow
    simp [a, finCongr]
  rw [← row, Equiv.symm_apply_apply]
  change _ + (s.val + gap * (compactPosition v).val) = _
  rw [Nat.mul_comm gap]
  omega

variable (n j r out) in
/-- The dense scratch tape has exactly one row per numbered child arc. -/
theorem slotRow_count (first : Bool) :
    M * (∑ c, cutCounts (2 ^ j) out first c) +
      V * (out - physicalDegree (2 ^ j) out first) = (n * 2 ^ tagBits (2 ^ j)) * out * 2 ^ r := by
  unfold cutCounts
  rw [Equiv.sum_comp supplyOrder (keptCount _ _ _)]
  have retained : M * (∑ e, keptCount (2 ^ j) out first e) =
      V * physicalDegree (2 ^ j) out first := by
    unfold bundleCount physicalDegree quarter
    ac_rfl
  rw [retained, ← Nat.mul_add, Nat.add_sub_of_le (show physicalDegree (2 ^ j) out first ≤ out from
    slotDegree_le first out)]
  exact Nat.mul_right_comm _ _ _

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep
