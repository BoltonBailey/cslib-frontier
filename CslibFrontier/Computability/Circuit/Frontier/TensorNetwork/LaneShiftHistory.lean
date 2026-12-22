/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LaneShiftPlacement
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LaneShiftRefresh
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryVertexHistory

/-!
# Placement under translation of the remaining lanes

`historyLaneEmbed` extends a terminal lane through the shrinking steps.
`BlockVertexHistory.blockLaneEmbed` also reserves the refresh ports.
For each history, `place_shiftNum` commutes with this translation and
`fiberShift` gives the corresponding bijection of owners.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane

open PortRefresh RotationMap RefreshNumbering

/-- A remaining lane of the terminal level as an input lane of a shrinking history: zero mask,
slot and tag bits at every stage. -/
@[expose] def historyLaneEmbed (port suffix : ℕ) :
    (js : List ℕ) → BitString (port + suffix) → BitString (laneBits port suffix js)
  | [], s => s
  | j :: js, s => shrinkLaneEmbed j (laneBits port suffix js) (historyLaneEmbed port suffix js s)

namespace ShrinkVertexHistory

variable {port suffix : ℕ} (s : BitString (port + suffix))

/-- The history placement commutes with translation. -/
theorem place_shiftNum : {js : List ℕ} → {n : ℕ} →
    {A : Level n (2 ^ js.headD port) (laneBits port suffix js)} →
    {C : Level (beforeRefresh js n) (2 ^ port) (port + suffix)} →
    (hist : ShrinkVertexHistory port suffix js A C) → (u : NumberedPosition n _) →
    hist.place (shiftNum (historyLaneEmbed port suffix js s) u) = shiftNum s (hist.place u)
  | [], _, _, _, .nil _, _ => rfl
  | _ :: _, _, _, _, .cons step rest, u =>
    (congrArg rest.place (step.place_shiftNum (historyLaneEmbed port suffix _ s) u)).trans
      (place_shiftNum rest (step.place u))

variable {js : List ℕ} {n : ℕ} {A : Level n (2 ^ js.headD port) (laneBits port suffix js)}
  {C : Level (beforeRefresh js n) (2 ^ port) (port + suffix)}

/-- The fiber of a terminal position and the fiber of its translate. -/
@[expose] def fiberShift (hist : ShrinkVertexHistory port suffix js A C)
    (v : NumberedPosition (beforeRefresh js n) (port + suffix)) :
    {u // hist.place u = v} ≃ {u // hist.place u = shiftNum s v} :=
  Equiv.subtypeEquiv (shiftNum (historyLaneEmbed port suffix js s)) fun u => by
    rw [hist.place_shiftNum]
    exact (shiftNum s).injective.eq_iff.symm

end ShrinkVertexHistory

namespace BlockVertexHistory

variable {D : Type} {port d₀ pad suffix n : ℕ}
  {ports : RotationMap (Fin (2 ^ port)) D} {hn : 2 ≤ 2 ^ port}
  {nl : ∀ v i, ports.neighbor v i ≠ v} {slots : Slot D pad ≃ Fin d₀} {js : List ℕ}
  {A : Level n (2 ^ js.headD port) (laneBits port suffix js)}
  {F : Level (beforeRefresh js n * 2 ^ port) d₀ suffix}
  (history : BlockVertexHistory ports hn nl slots js A F) (t : BitString suffix)

/-- A remaining lane of the restored level as an input lane of a block. -/
abbrev blockLaneEmbed (port suffix : ℕ) (js : List ℕ) (t : BitString suffix) :
    BitString (laneBits port suffix js) :=
  historyLaneEmbed port suffix js (refreshLaneEmbed port suffix t)

/-- The block placement commutes with translation. -/
theorem place_shiftNum (u : NumberedPosition n (laneBits port suffix js)) :
    history.place (shiftNum (blockLaneEmbed port suffix js t) u) =
      shiftNum t (history.place u) :=
  (congrArg (vertices (beforeRefresh js n) port suffix)
    (history.shrinking.place_shiftNum (refreshLaneEmbed port suffix t) u)).trans
    (vertices_shiftNum t _)

/-- The fiber of a restored position and the fiber of its translate. -/
@[expose] def fiberShift (v : NumberedPosition (beforeRefresh js n * 2 ^ port) suffix) :
    {u // history.place u = v} ≃ {u // history.place u = shiftNum t v} :=
  Equiv.subtypeEquiv (shiftNum (blockLaneEmbed port suffix js t)) fun u => by
    rw [history.place_shiftNum]
    exact (shiftNum t).injective.eq_iff.symm

end BlockVertexHistory

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
