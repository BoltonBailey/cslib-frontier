/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Communication.Lifting.MaskLocal
public import CslibFrontier.Computability.Communication.Lifting.BalancedTable
public import Mathlib.Data.Fin.Tuple.Basic

/-!
# Balanced tables on four-bit addresses

A three-bit lookup ignores the free position, so every address of the smaller
table has two preimages. For a masked probe, flipping both side bits negates
the result and leaves the common mask unchanged. Each construction therefore
yields a balanced table on sixteen letters.
-/

public section

namespace Cslib.Communication.Lifting

open Finset

variable (e : (Fin 4 → Bool) ≃ Fin 16) (d : (Fin 3 → Bool) ≃ Fin 8)

/-- Translate the address by the offset and split off its free position. -/
private def splitWord (s : Fin 4) (w : Fin 4 → Bool) : (Fin 4 → Bool) ≃ Bool × Fin 8 :=
  let shift (x : Fin 4 → Bool) (i : Fin 4) := w i ^^ x i
  have h : Function.Involutive shift := by
    intro x
    funext i
    simp [shift]
  (h.toPerm shift).trans (((Fin.insertNthEquiv (fun _ => Bool) s).symm).trans
    ((Equiv.refl Bool).prodCongr d))

/-- Extend a table on eight letters to sixteen by duplicating each entry
across the two possible values at the free position `s`. -/
noncomputable def broadcastTable (s : Fin 4) (w : Fin 4 → Bool) (Y : BalancedTable (Fin 8)) :
    BalancedTable (Fin 16) :=
  ⟨(univ ×ˢ Y.val).map (((splitWord d s w).symm.trans e).toEmbedding), by
    rw [card_map, card_product, card_univ, Fintype.card_bool, Fintype.card_fin 16]
    have h := Y.property.trans (Fintype.card_fin 8)
    omega⟩

/-- A broadcast lookup reads exactly the three translated bits outside `s`. -/
theorem mem_broadcastTable (s : Fin 4) (w : Fin 4 → Bool) (Y : BalancedTable (Fin 8))
    (x : Fin 4 → Bool) :
    e x ∈ (broadcastTable e d s w Y).val ↔
      d (fun j => w (s.succAbove j) ^^ x (s.succAbove j)) ∈ Y.val := by
  simp only [broadcastTable, mem_map_equiv, Equiv.symm_trans_apply, Equiv.symm_apply_apply,
    Equiv.symm_symm, mem_product, mem_univ, true_and]
  rfl

private def maskOnes (p : Probe) : Finset (Fin 4 → Bool) :=
  {x | maskRead (p.group, p.tag.position) x ^^ p.tag.value = true}

private theorem card_maskOnes (p : Probe) : #(maskOnes p) * 2 = 16 := by
  have h : #(maskOnes p) = #(maskOnes p)ᶜ := by
    obtain ⟨e, he⟩ := exists_maskRead_flip
    refine card_equiv e fun x => ?_
    rcases p with ⟨side, ⟨j, bit⟩⟩
    cases bit <;> simp [maskOnes, he]
  rw [card_compl, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at h
  omega

/-- Encode a probe by the balanced table of addresses where its masked bit
differs from the bit carried by the probe. -/
noncomputable def maskTable (p : Probe) : BalancedTable (Fin 16) :=
  ⟨(maskOnes p).map e.toEmbedding, by rw [card_map, card_maskOnes, Fintype.card_fin]⟩

/-- A masked table reads the indicated side with its specified coefficient and offset. -/
theorem mem_maskTable (p : Probe) (x : Fin 4 → Bool) :
    e x ∈ (maskTable e p).val ↔
      (let ⟨side, ⟨j, b⟩⟩ := p
       (maskRead (side, j) x ^^ b) = true) := by
  rcases p with ⟨side, ⟨j, b⟩⟩
  simp [maskTable, maskOnes]

end Cslib.Communication.Lifting
