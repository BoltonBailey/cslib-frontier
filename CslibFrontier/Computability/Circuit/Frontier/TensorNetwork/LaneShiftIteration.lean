/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryVertexIteration
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LaneShiftHistory

/-!
# Translating owners through a block iteration

`iterationLaneEmbed` extends a terminal lane through any number of blocks.
`VertexIteration.place_shiftNum` identifies the new terminal position
and `VertexIteration.fiberShift` gives the induced bijection on owners.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane

namespace BlockTables

variable {K D : Type} [Fintype D] (B : BlockTables K D)

/-- A terminal lane as an input lane of an iteration of `depth` blocks. -/
@[expose] def iterationLaneEmbed (r : ℕ) :
    (depth : ℕ) → BitString r → BitString (B.inputLanes r depth)
  | 0, s => s
  | depth + 1, s => BlockVertexHistory.blockLaneEmbed B.port (B.inputLanes r depth) B.degrees
    (iterationLaneEmbed r depth s)

namespace VertexIteration

variable {B} {r : ℕ} (s : BitString r)

/-- The iteration placement commutes with translation. -/
theorem place_shiftNum : {depth n : ℕ} →
    {L : Level n (2 ^ B.degrees.headD B.port) (B.inputLanes r depth)} →
    {F : Level (B.outputBases depth n) (2 ^ B.degrees.headD B.port) r} →
    (history : VertexIteration B r depth L F) →
    (u : NumberedPosition n (B.inputLanes r depth)) →
    history.place (shiftNum (B.iterationLaneEmbed r depth s) u) = shiftNum s (history.place u)
  | 0, _, _, _, .nil _, _ => rfl
  | _ + 1, _, _, _, .cons block rest, u =>
    (congrArg rest.place (block.place_shiftNum (B.iterationLaneEmbed r _ s) u)).trans
      (place_shiftNum rest (block.place u))

variable {depth n : ℕ} {L : Level n (2 ^ B.degrees.headD B.port) (B.inputLanes r depth)}
  {F : Level (B.outputBases depth n) (2 ^ B.degrees.headD B.port) r}

/-- Translate the owners of a terminal position by the induced input lane. -/
@[expose] def fiberShift (history : VertexIteration B r depth L F)
    (v : NumberedPosition (B.outputBases depth n) r) :
    {u // history.place u = v} ≃ {u // history.place u = shiftNum s v} :=
  Equiv.subtypeEquiv (shiftNum (B.iterationLaneEmbed r depth s)) fun u => by
    rw [place_shiftNum s history]
    exact (shiftNum s).injective.eq_iff.symm

end VertexIteration

end BlockTables

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
