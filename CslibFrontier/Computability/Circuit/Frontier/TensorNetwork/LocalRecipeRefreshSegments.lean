/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalRecipeRefreshWord
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalRecipeWireWords
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalRecipeReceived
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryRefreshSides
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.RefreshTieWords
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.SelectorFieldLists

/-!
# Reading a dense tie from a refresh recipe

At the source of a tie the recipe selects a hidden old half-wire.
At the destination it reads one segment of the external bundle.
The inverse arrival permutation locates a segment in the incoming bundle.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering

open Recipe PortRefresh RotationMap SixPartyLayout

variable {K D : Type} {n p r d₀ pad : ℕ}
  (L : Level n (2 ^ p) (p + r)) (N : L.Network K)
  (ports : RotationMap (Fin (2 ^ p)) D) (hn : 2 ≤ 2 ^ p)
  (nl : ∀ v i, ports.neighbor v i ≠ v) (slots : Slot D pad ≃ Fin d₀)
  (v : Fin (n * 2 ^ p) × BitString r)
  (term : (plan L N).PortTerm (G := ports) (K := K))

local notation "P" => plan L N
local notation "here" => Equiv.symm (Numbering.nodes (output L ports hn nl slots)) v
local notation "next" => L.refresh ports hn nl slots
local notation "args" => incidentArguments L N hn nl slots term v

local notation "outNum" => output L ports hn nl slots

/-- Source ends select hidden fields. Destination ends select received segments. -/
def tiePiece (e : RefreshTie (Fin (2 ^ p)))
    (l : {a : Fin 2 // ![tieSrc e, tieDst e] a = (finProdFinEquiv.symm v.1).2}) : Piece :=
  let wide := fun a => (P).slotWidth term.width ((outNum).edges.symm a)
  let part (s : Fin d₀ ⊕ Fin d₀) (w : Fin (2 ^ p) → ℕ) (i : Fin (2 ^ p)) : Piece :=
    .recv (Packing.offset (levelRecWidth (next) v (wide)) id (finSumFinEquiv s) +
      Packing.offset w id i) (w i)
  let (t, j, k) := e
  if l.val = 0 then halfPiece L N ports hn nl slots v t k
  else if t = 0 then
    part (.inl (slots (.inl ()))) ((P).width (here)) j
  else
    let src := (P).base.symm (here)
    part (.inr (slots (.inl ()))) ((P).width src)
      (((P).arrival src).symm j)

variable [CommSemiring K]
  (bits : (a : Arc (n * 2 ^ p) d₀ r) →
    BitString (WidthNetwork.width (termNetwork L N hn nl slots term) a))
  (z : HiddenArguments (N := N) (hn := hn) (nl := nl) (slots := slots) v)

local notation "env" =>
  (List.ofFn (hiddenWord L N ports hn nl slots v z), levelRec (next) v bits)

private theorem read_segment {a d u : ℕ} (M : Level a d r) (y : NumberedPosition a r)
    {W : Arc a d r → ℕ} (hidden : List Bool) (b : (e : Arc a d r) → BitString (W e))
    (s : Fin d ⊕ Fin d) (w : Fin u → ℕ) (x : BitString (∑ j, w j)) (i : Fin u)
    (word : (⟨∑ j, w j, x⟩ : PreparedWord) = ⟨W (M.halfArc y s), b (M.halfArc y s)⟩) :
    Src.readAll (hidden, levelRec M y b) (Piece.recv (Packing.offset (levelRecWidth M y W) id
      (finSumFinEquiv s) + Packing.offset w id i) (w i)).direct =
      List.ofFn (sliceFields w x i) := by
  have bound : Packing.offset w id i + w i ≤ W (M.halfArc y s) :=
    (Packing.offset_add_le_sum w id i).trans_eq (congrArg Sigma.fst word)
  have value : List.ofFn x = List.ofFn (b (M.halfArc y s)) :=
    congrArg (fun a : PreparedWord => List.ofFn a.2) word
  rw [readAll_recvSegment M y hidden b s bound, ← value]
  exact (ofFn_sliceAtWidth w rfl x i).symm

/-- The direct read is exactly the tie word passed to the local port tensor. -/
theorem readAll_tiePiece (e : RefreshTie (Fin (2 ^ p)))
    (l : {a : Fin 2 // ![tieSrc e, tieDst e] a = (finProdFinEquiv.symm v.1).2}) :
    Src.readAll env (tiePiece L N ports hn nl slots v term e l).direct =
      List.ofFn ((P).localEnds (here) z (args bits).out (args bits).inc e l) := by
  obtain ⟨t, j, k⟩ := e
  have eq := (P).localEnds_word (here) z (args bits).out (args bits).inc t j k l
  dsimp only [tiePiece]
  by_cases source : l.val = 0
  · rw [ite_eq_left source] at eq
    rw [ite_eq_left source, readAll_halfPiece]
    by_cases side : t = 0
    · rw [ite_eq_left side] at eq ⊢
      exact (congrArg (fun a : PreparedWord => List.ofFn a.2) eq).symm
    · rw [ite_eq_right side] at eq ⊢
      exact (congrArg (fun a : PreparedWord => List.ofFn a.2) eq).symm
  rw [ite_eq_right source] at eq ⊢
  let hid := List.ofFn (hiddenWord L N ports hn nl slots v z)
  by_cases side : t = 0
  · rw [ite_eq_left side] at eq ⊢
    have segment := read_segment (next) v hid bits (.inl (slots (.inl ()))) ((P).width (here))
      (args bits).out j (word_out L N ports hn nl slots v term bits)
    exact segment.trans (congrArg (fun a : PreparedWord => List.ofFn a.2) eq).symm
  · rw [ite_eq_right side] at eq ⊢
    let src := (P).base.symm (here)
    have segment := read_segment (next) v hid bits (.inr (slots (.inl ()))) ((P).width src)
      (args bits).inc (((P).arrival src).symm j) (word_inc L N ports hn nl slots v term bits)
    exact segment.trans (congrArg (fun a : PreparedWord => List.ofFn a.2) eq).symm

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering
