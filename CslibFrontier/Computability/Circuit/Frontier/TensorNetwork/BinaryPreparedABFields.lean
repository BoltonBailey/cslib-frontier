/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.PreparedContraction
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkPhysicalExpansion
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkVertexTensors
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkExteriorPlacement

/-!
# Ordered thick-wire arguments for parties A and B

A reads outgoing thick halves. B reads incoming thick halves. Both take the
same balanced slice of the old bundle's concatenation.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.Geometry

open SixPartyLayout

variable {X T L : Type*} {d : ℕ} [AddGroup T] {G : Geometry X T L d}

/-- The outgoing thick end is party A and the incoming thick end is party B. -/
def abParty (outgoing : Bool) : Party := if outgoing then .a else .b

variable (O : G.BundleOrder) (w : Dart X T L d → ℕ)

/-- The original thick widths in their concatenation order for this motif. -/
def BundleOrder.abWidths (m : G.Motif) (j : Fin (quarter d)) : ℕ :=
  w (O.abArc (O.motifOrder.symm m).fst j)

/-- The actual end of the thick half-wire used by A or B. -/
def BundleOrder.abDart (m : G.Motif) (outgoing : Bool) (j : Fin (quarter d)) :
    Dart X T L d :=
  let a := O.abArc (O.motifOrder.symm m).fst j
  if outgoing then a else G.move a

/-- The selected thick half is owned by exactly the party's packed tensor. -/
theorem BundleOrder.abDart_owner (m : G.Motif) (first outgoing : Bool) (j : Fin (quarter d)) :
    G.relocate first (oldPosition (O.abDart m outgoing j)) =
      G.roleSite first m (site first (abParty outgoing)) := by
  rw [relocate_oldPosition]
  let bi := O.motifOrder.symm m
  have h : (O.motif bi.fst bi.snd).val = m := O.motifOrder.apply_symm_apply m
  change G.place first (if outgoing then O.abArc bi.fst j else G.move (O.abArc bi.fst j)) = _
  rw [O.place_abArc_eq_roleSite first outgoing bi.fst bi.snd j, h]
  rfl

/-- A or B's old words, in the original thick widths and order. -/
def BundleOrder.abWords (x : (u : OldPosition X T L d) → G.OldArgs w u)
    (m : G.Motif) (outgoing : Bool) (j : Fin (quarter d)) : BitString (O.abWidths w m j) :=
  let a := O.abArc (O.motifOrder.symm m).fst j
  show BitString (w a) from
    if outgoing then srcField x a else G.move.symm_apply_apply a ▸ dstField x (G.move a)

/-- The true demand argument is the balanced slice of the true thick half-words. -/
theorem BundleOrder.fieldsAt_ab
    (x : (u : OldPosition X T L d) → G.OldArgs w u) (m : G.Motif) (outgoing : Bool) :
    (⟨targetWidth (O.demandAt w m) (abParty outgoing),
      O.fieldsAt w (srcField x) (dstField x) m (abParty outgoing)⟩ : PreparedWord) =
      ⟨_, bundlePieces (O.abWidths w m) (Fin.pos (O.motifOrder.symm m).snd)
        (O.abWords w x m outgoing) (O.motifOrder.symm m).snd⟩ := by
  cases outgoing <;> rfl

end Cslib.Circuits.Frontier.ShrinkPacking.Geometry
