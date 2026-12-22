/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedRefresh
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalRecipePieces
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.SliceFieldLists

/-!
# Packing and reading the hidden bits of a refresh recipe

At one restored port the hidden word lists all old outgoing fields followed by
all old incoming fields. Each direct hidden piece reads its exact field, independently
of the received bits.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering

open Recipe PortRefresh RotationMap SixPartyLayout

variable {K D : Type} {n p r d₀ pad : ℕ}
  (L : Level n (2 ^ p) (p + r)) (N : L.Network K)
  (ports : RotationMap (Fin (2 ^ p)) D) (hn : 2 ≤ 2 ^ p)
  (nl : ∀ v i, ports.neighbor v i ≠ v) (slots : Slot D pad ≃ Fin d₀)
  (v : Fin (n * 2 ^ p) × BitString r)

local notation "P" => plan L N
local notation "here" => Equiv.symm (Numbering.nodes (output L ports hn nl slots)) v

/-- The width of the old outgoing half-field at slot `k`. -/
def outHalfWidth (k : Fin (2 ^ p)) : ℕ := (P).width ((here).1, k) (here).2

/-- The width of the old incoming half-field at slot `k`. -/
def inHalfWidth (k : Fin (2 ^ p)) : ℕ :=
  (P).width ((P).base.symm ((here).1, k))
    (((P).arrival ((P).base.symm ((here).1, k))).symm (here).2)

/-- The width of the hidden word: all old outgoing, then all old incoming half-fields. -/
def hiddenWidth : ℕ :=
  ∑ k, outHalfWidth L N ports hn nl slots v k + ∑ k, inHalfWidth L N ports hn nl slots v k

/-- The hidden word of a refresh stage: the old outgoing half-fields in slot order, then the old
incoming ones. -/
def hiddenWord : HiddenArguments (N := N) (hn := hn) (nl := nl) (slots := slots) v ≃
    BitString (hiddenWidth L N ports hn nl slots v) :=
  ((sliceFields (outHalfWidth L N ports hn nl slots v)).symm.prodCongr
    (sliceFields (inHalfWidth L N ports hn nl slots v)).symm).trans (Fin.appendEquiv _ _)

/-- The hidden bits of an old half-field: outgoing for side `0`, incoming otherwise. -/
def halfPiece (side : Fin 2) (k : Fin (2 ^ p)) : Piece :=
  if side = 0 then
    .hid (Packing.offset (outHalfWidth L N ports hn nl slots v) id k)
      (outHalfWidth L N ports hn nl slots v k)
  else
    .hid (∑ k, outHalfWidth L N ports hn nl slots v k +
        Packing.offset (inHalfWidth L N ports hn nl slots v) id k)
      (inHalfWidth L N ports hn nl slots v k)

variable (z : HiddenArguments (N := N) (hn := hn) (nl := nl) (slots := slots) v)

private theorem ofFn_hiddenWord :
    List.ofFn (hiddenWord L N ports hn nl slots v z) =
      List.ofFn ((sliceFields (outHalfWidth L N ports hn nl slots v)).symm z.1) ++
        List.ofFn ((sliceFields (inHalfWidth L N ports hn nl slots v)).symm z.2) :=
  List.ofFn_fin_append _ _

/-- The hidden word is the old outgoing half-fields, then the old incoming ones. -/
theorem ofFn_hiddenWord_flatten :
    List.ofFn (hiddenWord L N ports hn nl slots v z) =
      (List.ofFn fun k => List.ofFn (z.1 k)).flatten ++
        (List.ofFn fun k => List.ofFn (z.2 k)).flatten := by
  rw [ofFn_hiddenWord]
  congr 1 <;> exact ofFn_sliceFields_symm _ _

/-- The hidden bits of an old half-field. -/
theorem readAll_halfPiece (side : Fin 2) (k : Fin (2 ^ p)) (recv : List Bool) :
    Src.readAll (List.ofFn (hiddenWord L N ports hn nl slots v z), recv)
        (halfPiece L N ports hn nl slots v side k).direct =
      if side = 0 then List.ofFn (z.1 k) else List.ofFn (z.2 k) := by
  have hout := Packing.offset_add_le_sum (outHalfWidth L N ports hn nl slots v) id k
  have hin := Packing.offset_add_le_sum (inHalfWidth L N ports hn nl slots v) id k
  unfold halfPiece
  by_cases hs : side = 0
  · rw [ite_eq_left hs, ite_eq_left hs,
      Piece.readAll_hid _ (by rw [List.length_ofFn]; unfold hiddenWidth; omega), ofFn_hiddenWord,
      List.drop_append_of_le_length (by rw [List.length_ofFn]; omega),
      List.take_append_of_le_length (by rw [List.length_drop, List.length_ofFn]; omega)]
    exact drop_take_ofFn_sliceFields_symm_block _ _ k
  · rw [ite_eq_right hs, ite_eq_right hs,
      Piece.readAll_hid _ (by rw [List.length_ofFn]; unfold hiddenWidth; omega), ofFn_hiddenWord]
    rw [← List.drop_drop, List.drop_left' List.length_ofFn]
    exact drop_take_ofFn_sliceFields_symm_block _ _ k

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering
