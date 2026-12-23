/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.CheckedPublicClock
public import CslibFrontier.Computability.WordRAM.Trace.GeneratedEvents

/-!
# Physical job paths read from checked register and event rows

The function `exteriorPath` checks all comparison wires and the memory verdict on the
outputs of the checked public clock before reading the terminal row and command list, and
`observed` applies it to the clock's evaluation on one witness. The bound
`observed_commands_le` counts at most one job command per tick.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.PublicCount
open Circuits Circuits.Boolean BinaryChoice Jobs PublicControl RowAdjacency
open PublicWiring PublicBuses OutputBuses PublicClock EventOutput

/-- Read the terminal result and chronological job commands from the outputs of the checked
public clock, when all its comparison wires and its memory verdict are set. The terminal row is
computed from the starting registers and the witnessed rows. -/
@[expose] def exteriorPath {r : ℕ} (w t : ℕ) (s : Registers r)
    (y : BitString (t * rowWidth r (busWidth r w s.pc t)))
    (exterior : BitString (t * ((r + 2) * 1) + t * outputWidth w + 1)) : Option (JobPath r) :=
  let k := busWidth r w s.pc t
  let retained := exterior ∘ Fin.castSucc
  let checks := retained ∘ Fin.castAdd (t * outputWidth w)
  let events := BitString.block (retained ∘ Fin.natAdd (t * ((r + 2) * 1)))
  if ∀ j i, BitString.block (BitString.block checks j) i 0 = true then
    if exterior (Fin.last _) then
      (readRow (terminalRow (initialRow k s) (rowBits r k t y))).map
        fun result => ⟨result, commands events⟩
    else none
  else none

/-- Read the terminal result and chronological job commands of a witness accepted by the
physical state and memory outputs. The starting row and advice are fixed by the public input. -/
@[expose] def observed (emit : EventOutput.Family) (addr : AddressFamily) (sel : SelectFamily)
    (cmp : RowAdjacency.Family) (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {r : ℕ} (w : ℕ) (p : List (Instruction .exact r)) (t : ℕ) (s : Registers r)
    (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w))) (xs : Fin t → Slot w)
    (y : BitString (t * rowWidth r (busWidth r w s.pc t))) : Option (JobPath r) :=
  exteriorPath w t s y
    ((graphCircuit emit addr sel cmp family alu w p t s advice).eval interpretation
      (graphInput s xs y))

/-- An accepted witness issues at most one command per physical public clock tick. -/
theorem observed_commands_le (emit : EventOutput.Family) (addr : AddressFamily) (sel : SelectFamily)
    (cmp : RowAdjacency.Family) (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {r : ℕ} (w : ℕ) (p : List (Instruction .exact r)) (t : ℕ) (s : Registers r)
    (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w))) (xs : Fin t → Slot w)
    (y : BitString (t * rowWidth r (busWidth r w s.pc t))) (z : JobPath r)
    (hz : observed emit addr sel cmp family alu w p t s advice xs y = some z) :
    z.commands.length ≤ t := by
  unfold observed exteriorPath at hz
  dsimp only at hz
  split_ifs at hz
  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hz
  exact commands_length _

end Cslib.WordRAM.RegisterTrace.Compiler.PublicCount
