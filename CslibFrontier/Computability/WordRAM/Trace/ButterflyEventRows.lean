/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.ButterflyFreeInput
public import CslibFrontier.Computability.WordRAM.Trace.ButterflyStationary
public import CslibFrontier.Computability.WordRAM.Trace.ButterflyMemory
public import CslibFrontier.Computability.WordRAM.Trace.RecordGeneration

/-!
# Physical event rows and literal initialization on the memory butterfly

The same lane guesses supply stationary chronological rows and the raw events
sorted by address and time. The replay starts from zero, so any initialization
writes must be present in those events.

## Main results

* `contraction_chronological_events` sums the chronological weights over precisely
  the guesses whose decoded memory events replay successfully.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14][OpenAI2026HamiltonianPermanent]
-/

@[expose] public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Memory

open Probe Circuits Circuits.Boolean

variable {h low : ℕ}

open Layers

/-- The raw event of a guessed bucket history at its actual full chronological index. -/
def guessedEvents {A : Lane h → Type*} {a w : ℕ}
    (raw : ∀ l, A l → Offset low → BitString ((a + w) + 1)) (z : ∀ l, A l)
    (i : Fin (2 ^ (h + low))) : Probe :=
  let (l, o) := Batcher.coordinates h low i
  Probe.readProbe a w (raw l (z l) o)

open Classical in
private theorem contraction_routedProbe {A : Lane h → Type*} {R : Type*} [CommSemiring R]
    {a w : ℕ} (hh : 0 < h) (raw : ∀ l, A l → Offset low → BitString ((a + w) + 1))
    (z : ∀ l, A l) :
    let d := h + low
    let p := Batcher.schedule (sortKey d a w) h low
    let finish := fun (_ : Lane h) v e => if bucket d a w v e then (1 : R) else 0
    (Butterfly.network (Neighbors.mask p) (fun _ _ => true)
      (Neighbors.factor p
        (fun l o => Probe.routedProbe d a w (Batcher.row l o) (raw l (z l) o))
        finish)).contraction =
      if (replayMemory (List.ofFn (guessedEvents raw z)) (fun _ => 0)).isSome then 1 else 0 := by
  intro d p finish
  let probes := guessedEvents raw z
  have agree (l : Lane h) (o : Offset low) :
      probes (Batcher.row l o) = Probe.readProbe a w (raw l (z l) o) := by
    exact congrArg (fun q : Lane h × Offset low => Probe.readProbe a w (raw q.1 (z q.1) q.2))
      (Batcher.coordinates_row l o)
  have hin : (fun l o => Probe.routedProbe d a w (Batcher.row l o) (raw l (z l) o)) = fun l o =>
      keyedRow a probes (memoryRow a w (fun _ => 0) ∘ probes) (Batcher.row l o) := by
    funext l o
    rw [← Probe.keyedRow_readProbe]
    simp only [d, keyedRow, timeKey, Function.comp_apply, agree]
  have bounded (i) : Fits a (probes i).address ∧ Fits w (probes i).value := by
    dsimp only [probes, guessedEvents]
    unfold Probe.readProbe
    split <;> exact ⟨Fin.isLt _, Fin.isLt _⟩
  rw [hin]
  change (network R h low a w probes (fun _ => 0)).contraction = _
  rw [contraction_replay R hh a w probes _ (fun i => (bounded i).1) (fun i => (bounded i).2)
    (fun _ => Nat.two_pow_pos _)]

open Classical in
/-- One fixed butterfly simultaneously checks chronological rows and sorted memory
events emitted by the same local guesses. Each chronological boundary sees the last
row of the preceding bucket, even while the event bits cross comparator links. -/
theorem contraction_chronological_events {A : Lane h → Type*} [∀ l, Fintype (A l)]
    {R : Type*} [CommSemiring R] {a w side : ℕ} (hh : 0 < h)
    (state : ∀ l, A l → Offset low → BitString side)
    (raw : ∀ l, A l → Offset low → BitString ((a + w) + 1)) (weight : ∀ l, A l → R)
    (chron : Neighbors.Weight h low side R) :
    let d := h + low
    let p := Batcher.schedule (sortKey d a w) h low
    let finish := fun (_ : Lane h) v e => if bucket d a w v e then (1 : R) else 0
    let joined := Stationary.schedule side p
    let encode := fun l z o =>
      Fin.append (state l z o) (Probe.routedProbe d a w (Batcher.row l o) (raw l z o))
    (Butterfly.network (Neighbors.mask joined) (fun _ _ => true)
      (FreeInput.localFactor joined encode weight (Stationary.finish chron finish))).contraction =
      ∑ z : ∀ l, A l, if (replayMemory (List.ofFn (guessedEvents raw z)) (fun _ => 0)).isSome
        then (∏ l, weight l (z l)) *
          ∏ l, chron l (state l (z l)) (if 0 < l.val then
            some (state (Neighbors.previous l) (z (Neighbors.previous l)) (Neighbors.last low))
            else none) else 0 := by
  intro d p finish joined encode
  rw [FreeInput.contraction_local hh]
  apply Finset.sum_congr rfl
  intro z _
  rw [Stationary.contraction p hh (fun l => state l (z l))
      (fun l o => Probe.routedProbe d a w (Batcher.row l o) (raw l (z l) o)),
    contraction_routedProbe hh]
  split <;> simp

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Memory
