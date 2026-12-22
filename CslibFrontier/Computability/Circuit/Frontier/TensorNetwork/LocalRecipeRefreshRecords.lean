/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalRecipeRefreshSegments
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalRecipeReceived
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryRefreshSides
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.PreparedFieldBounds

/-!
# Prepared refresh records as local recipe pieces

A record selects a hidden half-wire, a received word, a segment of a
bundle, or no bits. These direct reads work for any surrounding table of
fields and give the exact source word of the prepared contraction.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering

open Recipe PortRefresh RotationMap SixPartyLayout

variable {K D : Type} {n p r d₀ pad : ℕ}
  (L : Level n (2 ^ p) (p + r)) (N : L.Network K)
  (ports : RotationMap (Fin (2 ^ p)) D) (hn : 2 ≤ 2 ^ p)
  (nl : ∀ v i, ports.neighbor v i ≠ v) (slots : Slot D pad ≃ Fin d₀)
  (v : Fin (n * 2 ^ p) × BitString r)
  (term : (plan L N).PortTerm (G := ports) (K := K))

local notation "next" => L.refresh ports hn nl slots
local notation "outNum" => output L ports hn nl slots
local notation "wide" => fun a => BundlePlan.slotWidth (plan L N)
  (BundlePlan.PortTerm.width term) (Equiv.symm (Numbering.edges (outNum)) a)

/-- Direct pieces for the prepared word of a refresh record. The local map has no word. -/
@[expose] def recordPieces : Records (ports := ports) (pad := pad) v → List Piece
  | .localMap => []
  | .bundle side =>
    [recvPiece (next) v (wide)
      (if side = 0 then .inl (slots (.inl ())) else .inr (slots (.inl ())))]
  | .half side k => [halfPiece L N ports hn nl slots v side k]
  | .restored side slot =>
    [recvPiece (next) v (wide) (if side = 0 then .inl (slots slot) else .inr (slots slot))]
  | .tie e l => [tiePiece L N ports hn nl slots v term e l]
  | .arc e => [recvPiece (next) v (wide) (arcSide ports slots e)]

variable [CommSemiring K]
  (bits : (a : Arc (n * 2 ^ p) d₀ r) →
    BitString (WidthNetwork.width (termNetwork L N hn nl slots term) a))
  (z : HiddenArguments (N := N) (hn := hn) (nl := nl) (slots := slots) v)

local notation "env" =>
  (List.ofFn (hiddenWord L N ports hn nl slots v z), levelRec (next) v bits)

local notation "eval" => preparedTerm (hn := hn) (nl := nl) (slots := slots) term

omit [CommSemiring K] in
private theorem resolve_half (F : List (List Piece)) (side : Fin 2) (k : Fin (2 ^ p)) :
    (halfPiece L N ports hn nl slots v side k).resolve F =
      (halfPiece L N ports hn nl slots v side k).direct := by
  unfold halfPiece
  split <;> rfl

omit [CommSemiring K] in
private theorem resolve_tie (F : List (List Piece)) (e : RefreshTie (Fin (2 ^ p)))
    (l : {a : Fin 2 // ![tieSrc e, tieDst e] a = (finProdFinEquiv.symm v.1).2}) :
    (tiePiece L N ports hn nl slots v term e l).resolve F =
      (tiePiece L N ports hn nl slots v term e l).direct := by
  obtain ⟨t, j, k⟩ := e
  dsimp only [tiePiece]
  split
  · exact resolve_half L N ports hn nl slots v F t k
  · split <;> rfl

/-- Each record reads the selected evaluator's source word for any ambient field list. -/
theorem read_recordPieces (F : List (List Piece)) (key : Records (ports := ports) (pad := pad) v) :
    Src.readAll env (fieldSrc F (recordPieces L N ports hn nl slots v term key)) =
      List.ofFn ((eval).sourceWord v z bits key).2 := by
  have single (piece : Piece) (h : piece.resolve F = piece.direct) :
      fieldSrc F [piece] = piece.direct := by
    simp [fieldSrc, h]
  cases key with
  | localMap => rfl
  | bundle side =>
    rw [recordPieces, single _ rfl]
    refine (readAll_recvPiece (next) v _ bits _).trans ?_
    fin_cases side
    · exact congrArg (fun w : PreparedWord => List.ofFn w.2)
        (word_out L N ports hn nl slots v term bits).symm
    · exact congrArg (fun w : PreparedWord => List.ofFn w.2)
        (word_inc L N ports hn nl slots v term bits).symm
  | half side k =>
    rw [recordPieces, single _ (resolve_half L N ports hn nl slots v F side k), readAll_halfPiece]
    fin_cases side <;> rfl
  | restored side slot =>
    rw [recordPieces, single _ rfl]
    refine (readAll_recvPiece (next) v _ bits _).trans ?_
    fin_cases side <;> rfl
  | tie e l =>
    rw [recordPieces, single _ (resolve_tie L N ports hn nl slots v term F e l), readAll_tiePiece]
    rfl
  | arc e =>
    rw [recordPieces, single _ rfl]
    refine (readAll_recvPiece (next) v _ bits _).trans ?_
    exact congrArg (fun w : PreparedWord => List.ofFn w.2)
      (word_internal L N ports hn nl slots v term bits e).symm

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering
