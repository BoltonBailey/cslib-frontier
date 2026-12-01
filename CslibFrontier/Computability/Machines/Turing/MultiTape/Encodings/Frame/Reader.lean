/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.ReadInput

/-!
# Reading a framed word from the input

## Main definitions

* `Turing.MultiTapeTM.frameValueReader`: the input reader that emits the contents of one frame and
  stops after its closing marker.

## Main results

* `Turing.MultiTapeTM.read_frameValueReader`: on `frame w ++ rest` it emits `w` and reads
  `(frame w).length` symbols.
-/

public section

namespace Turing.MultiTapeTM

/-- Read one standard framed value, emitting its contents and stopping after its closing marker. -/
@[expose] def frameValueReader : InputReader Bool Bool where
  q₀ := false
  step
    | false, true => (some true, none)
    | false, false => (none, none)
    | true, bit => (some false, some bit)

/-- `frameValueReader` removes exactly one layer of standard framing. -/
theorem read_frameValueReader (word rest : List Bool) :
    frameValueReader.read false (frame word ++ rest) = (word, (frame word).length) := by
  induction word with
  | nil => rfl
  | cons bit word ih =>
    rw [frame_cons, List.cons_append, List.cons_append,
      frameValueReader.read_cons_of_some (q' := true) _ rfl,
      frameValueReader.read_cons_of_some (q' := false) _ rfl, ih]
    simp [frameValueReader, Nat.add_assoc]

end Turing.MultiTapeTM
