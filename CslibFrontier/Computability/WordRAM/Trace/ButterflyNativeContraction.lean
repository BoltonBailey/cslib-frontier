/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.ButterflyEventRows
public import CslibFrontier.Computability.WordRAM.Trace.ButterflyClock
public import CslibFrontier.Computability.WordRAM.Trace.ButterflyClockWitnesses

/-!
# Native clock contraction with sorted replay

Each lane supplies one local history. Its packed ticks travel in chronological
order while their raw memory probes travel through the sorting network. The
full physical row supplies the timestamp on the memory side.

## Main results

* `contraction_native` sums the weights of exactly those histories whose probes
  replay from blank memory and whose active ticks satisfy the public clock’s successor
  and event checks.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Clock

open Probe Layers PublicWiring RowAdjacency BinaryChoice Jobs Circuits Circuits.Boolean

variable {h low t r k w : ℕ}

private theorem atRow_row {A : Lane h → Type*} {B : Type*} (field : ∀ l, A l → Offset low → B)
    (z : ∀ l, A l) (l : Lane h) (o : Offset low) :
    atRow field z (Batcher.row l o) = field l (z l) o :=
  congrArg (fun q : Lane h × Offset low => field q.1 (z q.1) q.2)
    (Batcher.coordinates_row l o)

open Classical in
/-- One closed butterfly checks the public successor registers, emitted
probe and command and sorted-memory replay for each assignment of the local witnesses.
Literal advice and padding events can be supplied by the same local encoders. -/
theorem contraction_native {A : Lane h → Type*} [∀ l, Fintype (A l)]
    {R : Type*} [CommSemiring R] (hh : 0 < h) (pre : ℕ) (cap : pre + t ≤ 2 ^ (h + low))
    (cmp : RowAdjacency.Family) (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    (p : List (Instruction .exact r)) (start : Row r k)
    (rows : ∀ l, A l → Offset low → Row r k) (slots : ∀ l, A l → Offset low → BinaryChoice.Slot w)
    (events : ∀ l, A l → Offset low → BitString (EventOutput.outputWidth w))
    (weight : ∀ l, A l → R) :
    let first := pack start ((false, 0) : BinaryChoice.Slot w) (fun _ => false)
    let state := fun l z o => pack (rows l z o) (slots l z o) (events l z o)
    let raw := fun l z o => events l z o ∘ Fin.castAdd 3
    let d := h + low
    let sched := Batcher.schedule (Memory.sortKey d (w + 1) w) h low
    let sorted := fun (_ : Lane h) v e => if Memory.bucket d (w + 1) w v e then (1 : R) else 0
    let chron := fun l v e =>
      if checks pre first (fun (_ : Fin t) => native cmp family alu p) l v e then (1 : R) else 0
    let joined := Stationary.schedule (tickWidth r k w) sched
    let encode := fun l z o => Fin.append (state l z o)
      (Probe.routedProbe d (w + 1) w (Batcher.row l o) (raw l z o))
    (Butterfly.network (Neighbors.mask joined) (fun _ _ => true)
      (FreeInput.localFactor joined encode weight (Stationary.finish chron sorted))).contraction =
      ∑ z : ∀ l, A l,
        let ys := atRow rows z ∘ position pre cap
        let xs := atRow slots z ∘ position pre cap
        let es := atRow events z ∘ position pre cap
        if (replayMemory (List.ofFn (Memory.guessedEvents raw z)) (fun _ => 0)).isSome ∧
          BankAccepts cmp (clockSignals family alu w p) t xs (readRow start) ys ∧
          ∀ j, let y := PublicBuses.previous start ys j
            List.ofFn (es j) = EventOutput.format w (y .status).val
              (clockSignals family alu w p (readRow y) (xs j)).action
        then ∏ l, weight l (z l) else 0 := by
  intro first state raw d sched sorted chron joined encode
  rw [Memory.contraction_chronological_events hh state raw weight chron]
  apply Finset.sum_congr rfl
  intro z _
  dsimp only
  by_cases hm : (replayMemory (List.ofFn (Memory.guessedEvents raw z)) (fun _ => 0)).isSome
  · simp only [hm, ↓reduceIte, true_and]
    let localOk (l : Lane h) := checks pre first (fun (_ : Fin t) => native cmp family alu p) l
      (state l (z l)) (if 0 < l.val then some
        (state (Neighbors.previous l) (z (Neighbors.previous l)) (Neighbors.last low)) else none)
    have ht := native_iff pre cap cmp family alu p start
      (atRow rows z ∘ position pre cap) (atRow slots z ∘ position pre cap)
      (atRow events z ∘ position pre cap) (atRow state z) (fun _ => rfl)
    simp only [atRow_row] at ht
    change (∀ l, localOk l) ↔ _ at ht
    simp only [← ht]
    change (∏ l, weight l (z l)) * (∏ l, if localOk l then (1 : R) else 0) = _
    simp only [Fintype.prod_boole, mul_ite, mul_one, mul_zero]
  · simp [hm]

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Clock
