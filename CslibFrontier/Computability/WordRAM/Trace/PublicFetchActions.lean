/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.PublicWiring
public import CslibFrontier.Computability.WordRAM.Trace.RowSignals

/-!
# Shared instruction fetch for the public trace

One batched fetch feeds a copy of the public control and arithmetic circuit at each tick.
On a running row the tapped outputs agree with those of a single instruction, even when the
guessed rows do not yet form a valid trace.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, Section 14,
  encoding a random access trace][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.PublicWiring

open Circuits Circuits.Boolean BinaryChoice Jobs RowAdjacency
open Turing.MultiTapeTM ComputableInPolyTime

/-- Address selection, one shared instruction table, and the complete running datapath. -/
@[expose] def fetchActions (addr : AddressFamily) (family : PublicControl.Family)
    (alu : ExactArithmetic.Family) {r : ℕ} (w k t : ℕ) (p : List (Instruction .exact r)) :
    Circuit signature (t * (2 * k) + t * (r * w + (w + 1)))
      (t * ((4 + ((w + 1) + ((w + 1) + (w + 1)))) + (r * w + 1))) :=
  Circuit.mapBatch t (fetchRows addr w k t p) (PublicControl.joint family alu r w)

/-- The shared frontend pays once for instruction fetch, plus one address and one running
datapath circuit for each clock slot. -/
theorem size_fetchActions (addr : AddressFamily) (family : PublicControl.Family)
    (alu : ExactArithmetic.Family) {r : ℕ} (w k t : ℕ) (p : List (Instruction .exact r)) :
    (fetchActions addr family alu w k t p).size ≤ (fetch w t p).size +
      t * (addr.bound.eval (2 * (encNat p.length).length + 1 + k) +
        (family.bound.eval (2 * r + 1 + w) + alu.bound.eval (2 * r + 1 + w))) := by
  rw [fetchActions, Circuit.size_mapBatch]
  have h : (PublicControl.joint family alu r w).size ≤
      family.bound.eval (2 * r + 1 + w) + alu.bound.eval (2 * r + 1 + w) := by
    simpa [PublicControl.size_joint, length_encProd, encUnary_apply] using
      Nat.add_le_add (family.size_le r w) (alu.size_le r w)
  exact (Nat.add_le_add (size_fetchRows addr w k t p) (Nat.mul_le_mul_left t h)).trans_eq
    (by ring)

/-- Full physical action outputs across the submitted row headers and input slots. -/
@[expose] def actionSignals (addr : AddressFamily) (family : PublicControl.Family)
    (alu : ExactArithmetic.Family) {r k w t : ℕ} (p : List (Instruction .exact r))
    (ys : Fin t → Row r k) (xs : Fin t → Slot w) (j : Fin t) : Signals r :=
  let headers := BitString.blocksEquiv.symm (fun i => header (ys i))
  let aux := PublicControl.slotsBus (fun i => PublicControl.stateBus w (candidate (ys i))) xs
  let out := (fetchActions addr family alu w k t p).eval interpretation (Fin.append headers aux)
  tap (candidate (ys j)) (BitString.block out j)

/-- A running row's physical outputs are exactly the semantic signals of that instruction. -/
theorem actionSignals_running (addr : AddressFamily) (family : PublicControl.Family)
    (alu : ExactArithmetic.Family) {r k w t : ℕ} (p : List (Instruction .exact r))
    (ys : Fin t → Row r k) (xs : Fin t → Slot w) (j : Fin t) (h : ((ys j) .status).val = 0) :
    actionSignals addr family alu p ys xs j = signals family alu w p (candidate (ys j)) (xs j) := by
  simp only [actionSignals, fetchActions, Circuit.block_mapBatch, fetchRows_correct, h, ite_true,
    PublicControl.block_slotsBus, signals, PublicControl.encodeInputs, candidate]

end Cslib.WordRAM.RegisterTrace.Compiler.PublicWiring
