/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/

module

import CslibFrontier.Computability.Machines.Turing.MultiTape.HennieStearns.Correct
import CslibFrontier.Computability.Machines.Turing.MultiTape.HennieStearns.Cost
import CslibFrontier.Computability.Machines.Turing.MultiTape.HennieStearns.Simulate
import CslibFrontier.Computability.Machines.Turing.MultiTape.HennieStearns.Track
import CslibFrontier.Computability.Machines.Turing.MultiTape.HennieStearns.Zones

/-!
# Tests for the Hennie–Stearns simulation

Zoned tracks at their boundaries (the first move of a blank track, which creates a level; a
written symbol followed across a move and back), the cost of a short run of moves, finiteness of
the simulator's states and alphabet, and the simulation theorem applied to a concrete machine
whose work head moves.
-/

-- This regression module checks ordinary imports and exports no test fixtures.
set_option linter.privateModule false

namespace CslibFrontierTests.HennieStearns

open Turing Turing.MultiTapeTM Turing.MultiTapeTM.HennieStearns

/-! ### Zoned tracks -/

/-- Two moves to the right reach levels `0` and `1`, and a move back to the left level `0`. -/
example : (blankTrack (Symbol := Bool)).cost 0 [.R, .R, .L] = 4 := by decide

/-- The first move of a blank track, with no level created yet, is at level `0`, which the move
creates. -/
example : (blankTrack (Symbol := Bool)).trig 0 .R = 0 := by decide

/-- A symbol written under the head is the nearest symbol on the left after a move to the
right, and the blank on the right comes under the head. -/
example :
    (((blankTrack (Symbol := Bool)).withCenter (some true)).move 0 .R).decode 1 .L 0 = some true ∧
      (((blankTrack (Symbol := Bool)).withCenter (some true)).move 0 .R).center = none := by
  decide

/-- Moving right and back left brings the written symbol back under the head. -/
example :
    ((((blankTrack (Symbol := Bool)).withCenter (some true)).move 0 .R).move 1 .L).center =
      some true := by
  decide

/-- After one move to the right, a second move to the right reaches level `1`, while a move back
to the left is at level `0`. -/
example : ((blankTrack (Symbol := Bool)).move 0 .R).trig 1 .R = 1 ∧
    ((blankTrack (Symbol := Bool)).move 0 .R).trig 1 .L = 0 := by
  decide

/-! ### The machine -/

/-- The simulator of a machine with finitely many states over a finite alphabet has finitely many
states and a finite alphabet. -/
example : Finite (HState 3 (Fin 5)) ∧ Finite (HSym 3 Bool) := ⟨inferInstance, inferInstance⟩

/-- A machine with one work tape that writes `true`, moves right, moves left back to cell `0`, and
emits the symbol it reads there before halting (3 steps). -/
private noncomputable def roundTripMover : MultiTapeTM 1 Bool (Fin 3) :=
  ofTr 0 fun q _ w =>
    match q with
    | 0 => ⟨0, fun _ => (some (some true), 1), none, some 1⟩
    | 1 => ⟨0, fun _ => (none, -1), none, some 2⟩
    | 2 => ⟨0, fun _ => (none, 0), w 0, none⟩

private lemma roundTripMover_run (x : List Bool) :
    (roundTripMover.runFrom (roundTripMover.initCfg x) 3).Halted ∧
      (roundTripMover.runFrom (roundTripMover.initCfg x) 3).output = [true] := by
  have h1 : roundTripMover.runFrom (roundTripMover.initCfg x) 1 =
      ⟨some 1, 1, fun _ => Function.update (fun _ => none) 0 (some true), fun _ => 1, []⟩ := by
    rw [runFrom_one, step_of_state (q := 0) rfl]
    refine Cfg.ext ?_ ?_ (funext fun i => ?_) (funext fun i => ?_) ?_ <;>
      simp [roundTripMover, Action.apply, Cfg.init, MultiTapeNTM.initCfg]
  have h2 : roundTripMover.runFrom (roundTripMover.initCfg x) 2 =
      ⟨some 2, 1, fun _ => Function.update (fun _ => none) 0 (some true), fun _ => 0, []⟩ := by
    rw [runFrom_succ _ 1, h1, step_of_state (q := 1) rfl]
    refine Cfg.ext ?_ ?_ (funext fun i => ?_) (funext fun i => ?_) ?_ <;>
      simp [roundTripMover, Action.apply]
  rw [runFrom_succ _ 2, h2, step_of_state (q := 2) rfl]
  simp [roundTripMover, Action.apply, Cfg.Halted, Cfg.workTapeSymbols]

/-- The simulation theorem applies to `roundTripMover`, which writes to its work tape, moves right
and back left, and emits what it reads: its two-tape simulator halts within
`(80 · 1 + 2) · 4 · (log₂ 4 + 1) = 984` steps with output `[Sum.inl true]`. -/
example (x : List Bool) :
    ∃ T ≤ 984,
      ((hennieStearns roundTripMover).runFrom
        ((hennieStearns roundTripMover).initCfg (x.map Sum.inl)) T).Halted ∧
      ((hennieStearns roundTripMover).runFrom
        ((hennieStearns roundTripMover).initCfg (x.map Sum.inl)) T).output =
        [Sum.inl true] := by
  have ⟨hh, ho⟩ := roundTripMover_run x
  obtain ⟨T, hT, hhalt, hout⟩ := hennieStearns_spec roundTripMover hh
  exact ⟨T, hT.trans (by decide), hhalt, by rw [hout, ho]; rfl⟩

end CslibFrontierTests.HennieStearns
