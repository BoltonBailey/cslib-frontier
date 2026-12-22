/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalRecipeRefreshWord
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LaneShiftNumbering

/-!
# Translating the hidden word of a refresh

`hiddenWidth_shift` and `halfPiece_shift` use agreement of the block widths
in one region. They need neither the selected terms nor their templates.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering

open Recipe PortRefresh RotationMap SixPartyLayout

variable {K D : Type} {n p r d₀ pad : ℕ}
  (L : Level n (2 ^ p) (p + r)) {N N' : L.Network K}
  (ports : RotationMap (Fin (2 ^ p)) D) (hn : 2 ≤ 2 ^ p)
  (nl : ∀ v i, ports.neighbor v i ≠ v) (slots : Slot D pad ≃ Fin d₀)
  (v : Fin (n * 2 ^ p) × BitString r) (t : BitString r)

local notation "here" => Equiv.symm (Numbering.nodes (output L ports hn nl slots)) v

local notation "here'" => Equiv.symm (Numbering.nodes (output L ports hn nl slots)) (shiftNum t v)

private theorem outHalfWidth_shift
    (hw : (plan L N').blockWidth (here').1 = (plan L N).blockWidth (here).1) :
    outHalfWidth L N' ports hn nl slots (shiftNum t v) = outHalfWidth L N ports hn nl slots v := by
  funext k
  exact congrFun hw (0, (here).2, k)

private theorem inHalfWidth_shift
    (hw : (plan L N').blockWidth (here').1 = (plan L N).blockWidth (here).1) :
    inHalfWidth L N' ports hn nl slots (shiftNum t v) = inHalfWidth L N ports hn nl slots v := by
  funext k
  exact congrFun hw (1, (here).2, k)

/-- The two sums of half-wire widths are unchanged under translation. -/
theorem hiddenWidth_shift
    (hw : (plan L N').blockWidth (here').1 = (plan L N).blockWidth (here).1) :
    hiddenWidth L N' ports hn nl slots (shiftNum t v) = hiddenWidth L N ports hn nl slots v := by
  rw [hiddenWidth, hiddenWidth, outHalfWidth_shift L ports hn nl slots v t hw,
    inHalfWidth_shift L ports hn nl slots v t hw]

/-- Translation preserves the offset and width of every hidden half-wire. -/
theorem halfPiece_shift
    (hw : (plan L N').blockWidth (here').1 = (plan L N).blockWidth (here).1) :
    halfPiece L N' ports hn nl slots (shiftNum t v) = halfPiece L N ports hn nl slots v := by
  funext side k
  simp only [halfPiece, outHalfWidth_shift L ports hn nl slots v t hw,
    inHalfWidth_shift L ports hn nl slots v t hw]

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering
