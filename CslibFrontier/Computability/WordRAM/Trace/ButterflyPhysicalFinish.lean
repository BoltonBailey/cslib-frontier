/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.ButterflyClock
public import CslibFrontier.Computability.WordRAM.Trace.ButterflyFreeInput
public import CslibFrontier.Computability.WordRAM.Trace.ButterflyStationary

/-!
# Evaluating a physical clock bucket on its occupied ports

The chronological prefix and the sorted suffix use the same outgoing words
and the same predecessor carry. The local factor sums over possible inputs.
When layer zero determines the input, one can evaluate this sum by reading
the candidate, checking the ports and testing both parts of the final row.

## Main results

* `physicalFinish_eq` splits the last row and the incoming carry at the tick boundary.
* `localFactor_eq_checks` gives the exact weight after a single readback.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Clock

open Layers RowAdjacency PublicWiring Jobs

variable {h low t r k w n : ℕ} {R : Type*} [CommSemiring R]

local notation "suffix" => ((w + 1 + (h + low)) + Memory.fields (w + 1) w)
local notation "width" => (tickWidth r k w + suffix)

open Classical in
/-- The terminal schedule row checks the chronological transition and sorted memory fields. -/
@[expose] noncomputable def physicalFinish (pre : ℕ)
    (cmp : RowAdjacency.Family) (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    (p : List (Instruction .exact r)) (start : Row r k) :
    Neighbors.Weight h low width R :=
  let first := pack start ((false, 0) : BinaryChoice.Slot w) (fun _ => false)
  let d := h + low
  let sorted := fun (_ : Lane h) v e => if Memory.bucket d (w + 1) w v e then (1 : R) else 0
  let chron := fun l v e =>
    if checks pre first (fun (_ : Fin t) => native cmp family alu p) l v e then (1 : R)
    else 0
  Stationary.finish chron sorted

/-- The terminal row must satisfy the chronological transition checks and
the adjacent-memory checks, each with its own part of the predecessor. -/
@[expose] def TerminalChecks (pre t : ℕ)
    (cmp : RowAdjacency.Family) (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    (p : List (Instruction .exact r)) (start : Row r k) (l : Lane h)
    (exit : Offset low → BitString width) (edge : Option (BitString width)) : Prop :=
  let first := pack start ((false, 0) : BinaryChoice.Slot w) (fun _ => false)
  checks pre first (fun (_ : Fin t) => native cmp family alu p) l
    (fun o => exit o ∘ Fin.castAdd suffix) (edge.map fun u => u ∘ Fin.castAdd suffix) ∧
  Memory.bucket (h + low) (w + 1) w (fun o => exit o ∘ Fin.natAdd (tickWidth r k w))
    (edge.map fun u => u ∘ Fin.natAdd (tickWidth r k w))

open Classical in
/-- Both fields must pass for the terminal factor to contribute a unit. -/
theorem physicalFinish_eq (pre t : ℕ)
    (cmp : RowAdjacency.Family) (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    (p : List (Instruction .exact r)) (start : Row r k) (l : Lane h)
    (exit : Offset low → BitString width) (edge : Option (BitString width)) :
    physicalFinish (t := t) pre cmp family alu p start l exit edge =
      if TerminalChecks pre t cmp family alu p start l exit edge then (1 : R) else 0 := by
  simp only [physicalFinish, Stationary.finish, TerminalChecks]
  split_ifs <;> simp_all

open Classical in
/-- Read the input from layer zero, check all routed layers and carries, then test
both parts of the physical exit. The local weight is charged exactly once. -/
theorem localFactor_eq_checks {A : Lane h → Type*} [∀ l, Fintype (A l)]
    (pre t : ℕ) (cmp : RowAdjacency.Family) (family : PublicControl.Family)
    (alu : ExactArithmetic.Family) (p : List (Instruction .exact r)) (start : Row r k)
    (sched : Schedule h low width n) (encode : ∀ l, A l → Offset low → BitString width)
    (weight : ∀ l, A l → R) (l : Lane h) (out inc : Neighbors.Slot h low width n → Bool)
    (read : (Offset low → BitString width) → A l) (read_encode : ∀ a, read (encode l a) = a) :
    let emitted := FreeInput.input out
    let a := read emitted
    let exit := fun o b => out (.inl (Fin.last n, o, b))
    FreeInput.localFactor sched encode weight (physicalFinish (t := t) pre cmp family alu p start)
        l out inc =
      if encode l a = emitted ∧ Neighbors.checks sched (fun _ => emitted) l out inc ∧
          TerminalChecks pre t cmp family alu p start l exit (Neighbors.predecessor l inc)
      then weight l a else 0 := by
  intro emitted a exit
  rw [FreeInput.localFactor_readback _ _ _ _ _ _ _ read read_encode]
  simp only [Neighbors.factor, physicalFinish_eq, emitted, a, exit, ite_and, mul_ite, mul_one,
    mul_zero]

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Clock
