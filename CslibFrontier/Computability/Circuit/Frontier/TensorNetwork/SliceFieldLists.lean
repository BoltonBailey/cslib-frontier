/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.SixPartySelectors
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.SelectorFieldLists
import CslibFrontier.Foundations.Data.List.Flatten

/-!
# List views of variable-width fields

Splitting a bit string at prescribed widths preserves the order of the bits.
In the opposite direction a window inside a packed field can be read from that field alone.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.Recipe

open SixPartyLayout

/-- The exclusive prefix sum of a width vector, as `Packing.offset`. -/
private theorem offset_succ {u : ℕ} (w : Fin (u + 1) → ℕ) (i : Fin u) :
    Packing.offset w id i.succ = w 0 + Packing.offset (fun j => w j.succ) id i := by
  rw [Packing.offset_id_eq_sum, Packing.offset_id_eq_sum]
  change ∑ j : Fin (i.val + 1), w (Fin.castLE (by omega) j) = _
  rw [Fin.sum_univ_succ]
  rfl

/-- A list on a concatenation is the concatenation of its slices. -/
private theorem ofFn_eq_flatten_chunks {α : Type*} :
    ∀ {u : ℕ} (w : Fin u → ℕ) {n : ℕ} (h : ∑ i, w i = n) (g : Fin n → α),
      List.ofFn g = (List.ofFn fun i => List.ofFn fun j : Fin (w i) =>
        g ⟨Packing.offset w id i + j.val,
          (Nat.add_lt_add_left j.isLt _).trans_le
            ((Packing.offset_add_le_sum w id i).trans_eq h)⟩).flatten
  | 0, w, n, h, g => by
    subst h
    simp
  | u + 1, w, n, h, g => by
    have split : n = w 0 + ∑ i : Fin u, w i.succ := by rw [← h, Fin.sum_univ_succ]
    subst split
    rw [List.ofFn_add, ofFn_eq_flatten_chunks (fun i : Fin u => w i.succ) rfl, List.ofFn_succ,
      List.flatten_cons]
    congr 1
    · refine congrArg List.ofFn (funext fun j => congrArg g (Fin.ext ?_))
      simp [Packing.offset_id_eq_sum]
    · refine congrArg List.flatten (congrArg List.ofFn (funext fun i =>
        congrArg List.ofFn (funext fun j => congrArg g (Fin.ext ?_))))
      simp only [Fin.val_natAdd, offset_succ]
      omega

/-- A bit string is the concatenation of its `sliceFields` slices. -/
private theorem ofFn_eq_flatten_slices {u : ℕ} (w : Fin u → ℕ) (g : BitString (∑ i, w i)) :
    List.ofFn g = (List.ofFn fun i => List.ofFn (sliceFields w g i)).flatten := by
  rw [ofFn_eq_flatten_chunks w rfl g]
  refine congrArg List.flatten (congrArg List.ofFn (funext fun i =>
    congrArg List.ofFn (funext fun j => ?_)))
  exact (sliceFields_apply w g i j).symm

/-- The list of an inverse slicing is the concatenation of the slices. -/
theorem ofFn_sliceFields_symm {u : ℕ} (w : Fin u → ℕ) (x : (i : Fin u) → BitString (w i)) :
    List.ofFn ((sliceFields w).symm x) = (List.ofFn fun i => List.ofFn (x i)).flatten := by
  rw [ofFn_eq_flatten_slices, Equiv.apply_symm_apply]

/-- The list of a bit string sliced at declared widths is the concatenation of its slices. -/
theorem ofFn_eq_flatten_sliceAtWidth {u b : ℕ} (w : Fin u → ℕ) (h : ∑ i, w i = b)
    (g : BitString b) :
    List.ofFn g = (List.ofFn fun i => List.ofFn (sliceAtWidth w h g i)).flatten := by
  subst h
  exact ofFn_eq_flatten_slices w g

/-- A window inside one block of a concatenation reads that block. -/
private theorem drop_take_flatten_ofFn {α : Type*} {u : ℕ} (L : Fin u → List α) (i : Fin u)
    {a b : ℕ} (h : a + b ≤ (L i).length) :
    (((List.ofFn L).flatten).drop (Packing.offset (fun j => (L j).length) id i + a)).take b =
      ((L i).drop a).take b := by
  have hlen : ((List.ofFn L).take i).flatten.length =
      Packing.offset (fun j => (L j).length) id i := by
    rw [List.length_flatten, List.map_take, List.map_ofFn, List.sum_take_ofFn]
    rfl
  rw [← hlen, ← List.drop_drop, List.drop_flatten_take _ (by simp), List.getElem_ofFn,
    List.drop_append_of_le_length ((Nat.le_add_right _ _).trans h), List.take_append_of_le_length]
  rw [List.length_drop]
  exact Nat.le_sub_of_add_le' h

/-- A whole block of a concatenation. -/
theorem drop_take_flatten_ofFn_block {α : Type*} {u : ℕ} (L : Fin u → List α) (i : Fin u) :
    (((List.ofFn L).flatten).drop (Packing.offset (fun j => (L j).length) id i)).take
      (L i).length = L i := by
  have := drop_take_flatten_ofFn L i (a := 0) (b := (L i).length) (by simp)
  simpa using this

/-- A window inside one slice of an inverse slicing reads that slice. -/
theorem drop_take_ofFn_sliceFields_symm {u : ℕ} (w : Fin u → ℕ)
    (x : (i : Fin u) → BitString (w i)) (i : Fin u) {a b : ℕ} (h : a + b ≤ w i) :
    ((List.ofFn ((sliceFields w).symm x)).drop (Packing.offset w id i + a)).take b =
      ((List.ofFn (x i)).drop a).take b := by
  have hw : (fun j => (List.ofFn (x j)).length) = w := funext fun j => List.length_ofFn
  have := drop_take_flatten_ofFn (fun j => List.ofFn (x j)) i (a := a) (b := b)
    (by rw [List.length_ofFn]; exact h)
  rw [hw] at this
  rw [ofFn_sliceFields_symm]
  exact this

/-- One whole slice of an inverse slicing. -/
theorem drop_take_ofFn_sliceFields_symm_block {u : ℕ} (w : Fin u → ℕ)
    (x : (i : Fin u) → BitString (w i)) (i : Fin u) :
    ((List.ofFn ((sliceFields w).symm x)).drop (Packing.offset w id i)).take (w i) =
      List.ofFn (x i) := by
  simpa [sliceAtWidth] using (ofFn_sliceAtWidth w rfl ((sliceFields w).symm x) i).symm

end Cslib.Circuits.Frontier.ShrinkPacking.Recipe
