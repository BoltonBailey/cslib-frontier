/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.EventClock
public import CslibFrontier.Computability.WordRAM.Trace.GeneratedEvents

/-!
# Terminal state and events of an accepted clock witness

`checked_events` reads the last physical row even when the compiled trace fails.
On success it also recovers the access log and the commands in clock order.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.EventOutput

open Circuits Circuits.Boolean BinaryChoice Jobs PublicControl RowAdjacency
open PublicWiring PublicBuses OutputBuses PublicClock

/-- The comparison wires determine the terminal state and the event stream.
Only the initial registers must fit. The comparison is with the compiled actions,
before any memory check or comparison with native instructions. -/
theorem checked_events (emit : Family) (addr : AddressFamily) (sel : SelectFamily)
    (cmp : RowAdjacency.Family) (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {r w t : ℕ} (p : List (Instruction .exact r)) (s : Registers r) (xs : Fin t → Slot w)
    (y : BitString (t * rowWidth r (busWidth r w s.pc t))) (hs : ∀ i, Fits w (s.regs i))
    (ok : Accepts addr sel cmp family alu w p t s xs y) :
    let k := busWidth r w s.pc t
    let start := initialRow k s
    let input := Fin.append (Fin.append (packedRow start) y) (slotBits xs)
    let run := circuitry emit addr sel cmp family alu w k t (word_le_busWidth _ _ _ _) p
    let events := BitString.block (run.eval interpretation input ∘ Fin.natAdd (t * ((r + 2) * 1)))
    let path := generateWith w (compiledEvent family alu w p) t xs (.next s)
    path.map (fun z => z.result) = readRow (terminalRow start (rowBits r k t y)) ∧
      ∀ z, path = some z → accesses events = z.log ∧ commands events = z.commands ∧
        ∀ j, (readProbe w (events j)).address = 2 ^ w → readProbe w (events j) = idleProbe w := by
  intro k start input run events path
  let ys := rowBits r k t y
  have first : readRow start = some (.next s) := read_initialRow w t s hs
  have fit := clock_fits family alu w p t s xs hs
  have checked := (checksPath_iff cmp _ t xs _ ys fit).mpr
    ((accepts_iff addr sel cmp family alu w p t s xs hs y).mp ok)
  have same := generateRows_eq cmp family alu w p t xs (.next s) ys fit checked
  constructor
  · simpa only [first, Option.bind_some, same] using
      generateRows_terminal cmp family alu w p t xs start ys (first.symm ▸ fit)
        (first.symm ▸ checked)
  · intro z hz
    refine decode_generated family alu p xs start ys _ z events first ?_ (same.trans hz)
    intro j
    have h := eval_circuitry_event_state emit addr sel cmp family alu
      (word_le_busWidth r w s.pc t) p start ys xs j
    dsimp only at h
    rwa [show (rowBits r k t).symm ys = y from (rowBits r k t).symm_apply_apply y] at h

end Cslib.WordRAM.RegisterTrace.Compiler.EventOutput
