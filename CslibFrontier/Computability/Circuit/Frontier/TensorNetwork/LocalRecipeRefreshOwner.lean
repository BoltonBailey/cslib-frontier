/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalRecipeRefreshWord
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalRecipeWireWords
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryRefreshOriginalPorts

/-!
# Reading the previous input through a refresh

The single hidden interval supplied to the previous vertex contains all
its outgoing and incoming half-wires, in the order used by the recipe.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering

open Recipe PortRefresh RotationMap SixPartyLayout

variable {K D : Type} {n p r d₀ pad : ℕ}
  (L : Level n (2 ^ p) (p + r)) (N : L.Network K)
  (ports : RotationMap (Fin (2 ^ p)) D) (hn : 2 ≤ 2 ^ p)
  (nl : ∀ v i, ports.neighbor v i ≠ v) (slots : Slot D pad ≃ Fin d₀)
  (v : Fin (n * 2 ^ p) × BitString r)
  (z : HiddenArguments (N := N) (hn := hn) (nl := nl) (slots := slots) v)

/-- The old vertex receives the full hidden word in departure then arrival order.
The read is independent of both the ambient fields and the received bits. -/
theorem read_oldOut (u : {u // vertices n p r u = v}) (fields : List (List Piece))
    (recv : List Bool) :
    levelRec L u.val (originalArguments L N hn nl slots v z) =
      Src.readAll (List.ofFn (hiddenWord L N ports hn nl slots v z), recv)
        (fieldSrc fields [.hid 0 (hiddenWidth L N ports hn nl slots v)]) := by
  rw [readAll_fieldSrc, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  change _ = Src.readAll _ (Piece.hid 0 _).direct
  rw [Piece.readAll_hid _ (by simp), List.drop_zero, List.take_of_length_le (by simp),
    ofFn_hiddenWord_flatten]
  obtain ⟨u, rfl⟩ := u
  rw [levelRec, List.ofFn_add, List.flatten_append]
  congr 1
  · refine congrArg List.flatten (congrArg List.ofFn (funext fun k => ?_))
    rw [show finSumFinEquiv.symm (Fin.castLE (Nat.le_add_right _ (2 ^ p)) k) =
        Sum.inl k from finSumFinEquiv_symm_apply_castAdd k]
    exact congrArg (fun a : PreparedWord => List.ofFn a.2) (original_departure u k z)
  · refine congrArg List.flatten (congrArg List.ofFn (funext fun k => ?_))
    rw [finSumFinEquiv_symm_apply_natAdd]
    exact congrArg (fun a : PreparedWord => List.ofFn a.2) (original_arrival u k z)

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering
