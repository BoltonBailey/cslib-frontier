/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedABFields
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.SliceFieldLists
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.SelectorFieldLists

/-!
# A balanced piece of a list of bit strings

The AB demand reads an interval in the concatenation of the original
thick wires. The interval may cross wire boundaries or have length zero.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking

open Cslib.ForMathlib.Fin SixPartyLayout Geometry

/-- The exact AB demand in list form. Concatenate the thick half-wires in their
original order, skip the preceding balanced pieces and take the target width. -/
theorem Geometry.BundleOrder.ofFn_fieldsAt_ab {X T L : Type*} {d : ℕ} [AddGroup T]
    {G : Geometry X T L d} (O : G.BundleOrder) (w : Dart X T L d → ℕ)
    (x : (u : OldPosition X T L d) → G.OldArgs w u) (m : G.Motif) (outgoing : Bool) :
    let sizes := balancedBlockSize (∑ j, O.abWidths w m j) (3 * quarter d)
    let words := O.abWords w x m outgoing
    List.ofFn (O.fieldsAt w (srcField x) (dstField x) m (abParty outgoing)) =
      (((List.ofFn fun j => List.ofFn (words j)).flatten).drop
        (Packing.offset sizes id (O.motifOrder.symm m).snd)).take
          (targetWidth (O.demandAt w m) (abParty outgoing)) := by
  intro sizes words
  have eq := O.fieldsAt_ab w x m outgoing
  have values := congrArg (fun a : PreparedWord => List.ofFn a.2) eq
  refine values.trans ?_
  rw [show targetWidth (O.demandAt w m) (abParty outgoing) = sizes (O.motifOrder.symm m).snd
    from congrArg Sigma.fst eq]
  change List.ofFn (bundlePieces _ _ words _) = _
  rw [bundlePieces, Equiv.trans_apply, ofFn_sliceAtWidth, Recipe.ofFn_sliceFields_symm]

end Cslib.Circuits.Frontier.ShrinkPacking
