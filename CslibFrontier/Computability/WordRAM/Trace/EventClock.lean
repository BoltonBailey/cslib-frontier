/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.EventOutput
public import CslibFrontier.Computability.WordRAM.Trace.PublicClock

/-!
# Event rows from the public clock action stream

The state comparisons and event emitters share the same actions and predecessor rows.
The augmented `circuitry` retains the comparison prefix by `eval_circuitry_checks`.
For each later block, `eval_circuitry_event_state` identifies the formatted event
from the predecessor state, including inactive ticks.
The sum in `sum_emitted` counts these event words with multiplicity one.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.EventOutput

open Circuits Circuits.Boolean BinaryChoice Jobs PublicControl RowAdjacency
open PublicWiring PublicBuses OutputBuses PublicClock

/-- Read the status and packet from a comparison row. -/
def emitterPins (r w k : ℕ) :
    Fin (k + packetWidth w) → Fin (actionWidth r w + auxWidth r w k) :=
  Fin.addCases
    (fun j => Fin.natAdd (actionWidth r w)
      (Fin.castAdd (rowWidth r k + (w + 1)) (finProdFinEquiv ((0 : Fin (r + 2)), j))))
    (fun j => Fin.castAdd (auxWidth r w k) (Fin.castAdd (r * w + 1) j))

/-- The pin arithmetic for uniform generation of the emitter wiring. -/
theorem emitterPins_val (r w k : ℕ) (i : Fin (k + packetWidth w)) :
    (emitterPins r w k i).val = if i.val < k then actionWidth r w + i.val else i.val - k := by
  refine Fin.addCases (fun lo => ?_) (fun hi => ?_) i <;>
    simp [emitterPins, finProdFinEquiv_apply_val, -Fin.natAdd_eq_addNat]

/-- Emit the probe and command for a single comparison row. -/
@[expose] def emitRow (emit : Family) (r w k : ℕ) :
    Circuit signature (actionWidth r w + auxWidth r w k) (outputWidth w) :=
  (emit.circuitry w k).comp (Circuit.wiring signature (emitterPins r w k))

private theorem eval_emitRow (emit : Family) {r w k : ℕ} (out : BitString (actionWidth r w))
    (prior next : Row r k) (slot : Slot w) :
    List.ofFn ((emitRow emit r w k).eval interpretation (comparisonRow out prior next slot)) =
      format w (prior .status).val (tap (candidate prior) out).action := by
  have h : comparisonRow out prior next slot ∘ emitterPins r w k =
      Fin.append ((BitString.equivFin k).symm (prior .status)) (out ∘ Fin.castAdd (r * w + 1)) := by
    funext i
    refine Fin.addCases (fun lo => ?_) (fun hi => ?_) i
    · simp only [Function.comp_apply, emitterPins, Fin.addCases_left, comparisonRow,
        Fin.append_right, Fin.append_left]
      exact congrFun (block_packedRow prior (0 : Fin (r + 2))) lo
    · simp only [Function.comp_apply, emitterPins, Fin.addCases_right, comparisonRow,
        Fin.append_left, Fin.append_right]
  rw [emitRow, Circuit.eval_comp, Circuit.eval_wiring, h, eval_family, Equiv.apply_symm_apply]
  rfl

/-- Append the chronological probe and job outputs after the original state-check outputs.
Both consumers share one action stream and one copy of the auxiliary input wiring. -/
@[expose] def bindEvents (emit : Family) (sel : SelectFamily) (cmp : RowAdjacency.Family)
    (r w k t : ℕ)
    (actions : Circuit signature (clockWidth (rowWidth r k) (w + 1) t) (t * actionWidth r w)) :
    Circuit signature (clockWidth (rowWidth r k) (w + 1) t)
      (t * ((r + 2) * 1) + t * outputWidth w) :=
  (((comparisonBank sel cmp r w k).replicate t).append ((emitRow emit r w k).replicate t)).comp
    (join actions (rowAux (rowWidth r k) (w + 1) t))

/-- The complete clock exposes the original state-check outputs followed by all event rows. -/
@[expose] def circuitry (emit : Family) (addr : AddressFamily) (sel : SelectFamily)
    (cmp : RowAdjacency.Family)
    (family : PublicControl.Family) (alu : ExactArithmetic.Family) {r : ℕ}
    (w k t : ℕ) (h : w ≤ k) (p : List (Instruction .exact r)) :
    Circuit signature (clockWidth (rowWidth r k) (w + 1) t)
      (t * ((r + 2) * 1) + t * outputWidth w) :=
  bindEvents emit sel cmp r w k t (actionClock addr family alu w k t h p)

/-- The comparison-output prefix is precisely the original public state check. -/
theorem eval_circuitry_checks (emit : Family) (addr : AddressFamily) (sel : SelectFamily)
    (cmp : RowAdjacency.Family) (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {r w k t : ℕ} (h : w ≤ k) (p : List (Instruction .exact r))
    (x : BitString (clockWidth (rowWidth r k) (w + 1) t)) :
    (circuitry emit addr sel cmp family alu w k t h p).eval interpretation x ∘ Fin.castAdd _ =
      (PublicClock.circuitry addr sel cmp family alu w k t h p).eval interpretation x := by
  funext j
  simp only [circuitry, bindEvents, PublicClock.circuitry, PublicClock.bindActions,
    Circuit.eval_comp, Circuit.eval_append, Function.comp_apply, Fin.append_left]

/-- Every physical event row comes from the actual shared packet and its guessed predecessor. -/
private theorem eval_circuitry_event (emit : Family) (addr : AddressFamily) (sel : SelectFamily)
    (cmp : RowAdjacency.Family) (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {r w k t : ℕ} (h : w ≤ k) (p : List (Instruction .exact r))
    (start : Row r k) (ys : Fin t → Row r k) (xs : Fin t → Slot w) (j : Fin t) :
    let bits := Fin.append (Fin.append (packedRow start) ((rowBits r k t).symm ys)) (slotBits xs)
    let result := (circuitry emit addr sel cmp family alu w k t h p).eval interpretation bits
    let y := previous start ys j
    List.ofFn (BitString.block (result ∘ Fin.natAdd (t * ((r + 2) * 1))) j) =
      format w (y .status).val
        (actionSignals addr family alu p (previous start ys) xs j).action := by
  intro bits result y
  have hs : result ∘ Fin.natAdd (t * ((r + 2) * 1)) =
      ((emitRow emit r w k).replicate t).eval interpretation
        ((join (actionClock addr family alu w k t h p) (rowAux (rowWidth r k) (w + 1) t)).eval
          interpretation bits) :=
    funext fun _ => by
      simp only [result, circuitry, bindEvents, Circuit.eval_comp, Circuit.eval_append,
        Function.comp_apply, Fin.append_right]
  simp only [hs, Circuit.eval_replicate, block_blockMap, block_join, bits,
    block_rowAux start ys xs j]
  exact (eval_emitRow emit _ y (ys j) (xs j)).trans
    (congrArg (fun z => format w (y .status).val z.action)
      (actionClock_signals addr family alu h p xs start ys j))

/-- The event format depends only on the predecessor status and the active semantic packet.
Inactive rows mask the packet, regardless of the value fetched at the reserved ROM address. -/
theorem eval_circuitry_event_state (emit : Family) (addr : AddressFamily) (sel : SelectFamily)
    (cmp : RowAdjacency.Family) (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {r w k t : ℕ} (h : w ≤ k) (p : List (Instruction .exact r))
    (start : Row r k) (ys : Fin t → Row r k) (xs : Fin t → Slot w) (j : Fin t) :
    let bits := Fin.append (Fin.append (packedRow start) ((rowBits r k t).symm ys)) (slotBits xs)
    let result := (circuitry emit addr sel cmp family alu w k t h p).eval interpretation bits
    let y := previous start ys j
    List.ofFn (BitString.block (result ∘ Fin.natAdd (t * ((r + 2) * 1))) j) =
      format w (y .status).val (clockSignals family alu w p (readRow y) (xs j)).action := by
  have he := eval_circuitry_event emit addr sel cmp family alu h p start ys xs j
  dsimp only at he ⊢
  rw [he]
  by_cases hz : ((previous start ys j) .status).val = 0
  · rw [actionSignals_running addr family alu p (previous start ys) xs j hz]
    simp [readRow, hz, clockSignals, candidate]
  · simp [format, hz]

/-- Guessing a full probe and command word per active tick has multiplicity one.
The unique event sequence is exactly the output of the shared circuit on the same
register and slot guesses, even for a rejected transition or an empty clock. -/
theorem sum_emitted {R : Type*} [AddCommMonoid R] {r k w t : ℕ}
    (emit : Family) (addr : AddressFamily) (sel : SelectFamily)
    (cmp : RowAdjacency.Family) (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    (hw : w ≤ k) (p : List (Instruction .exact r)) (start : Row r k)
    (ys : Fin t → Row r k) (xs : Fin t → Slot w)
    (f : (Fin t → BitString (outputWidth w)) → R) :
    let x := Fin.append (Fin.append (packedRow start) ((rowBits r k t).symm ys)) (slotBits xs)
    let out := circuitry emit addr sel cmp family alu w k t hw p
    let canonical := BitString.block (out.eval interpretation x ∘ Fin.natAdd (t * ((r + 2) * 1)))
    (∑ es : Fin t → BitString (outputWidth w),
      @ite R (∀ j, let y := PublicBuses.previous start ys j
        List.ofFn (es j) = format w (y .status).val
          (clockSignals family alu w p (readRow y) (xs j)).action)
        (Classical.propDecidable _) (f es) 0) = f canonical := by
  classical
  intro x out canonical
  have spec (j : Fin t) := eval_circuitry_event_state emit addr sel cmp family alu
    hw p start ys xs j
  rw [Finset.sum_eq_single canonical]
  · exact ite_eq_left (fun j => spec j)
  · intro es _ hne
    apply ite_eq_right
    intro h
    exact hne (funext fun j => List.ofFn_injective ((h j).trans (spec j).symm))
  · simp

end Cslib.WordRAM.RegisterTrace.Compiler.EventOutput
