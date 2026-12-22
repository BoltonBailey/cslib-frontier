/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinarySelectedShrinks
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeAdmittedChildSlots
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeChildTapes
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeTerminalArena

/-!
# Retained rows and child tapes of a selected shrinking history

The selected terms fix the supply widths, the input networks and the numbered
child networks. The arena bases depend only on the public dimensions. Memory
agreement through the last route tape preserves the arrays at every earlier level.

## Main definitions

* `StoredShrinks` records the admitted rows and three child arrays at each step.

## Main results

* `StoredShrinks.of_frame` transports these records through later memory writes.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock

open Geometry NativeOwnerSchedule TerminalArena

variable {K : Type} [CommSemiring K] {S : ShrinkGrid K} {port suffix : ℕ}

/-- Physical records of a given selection, beginning at the first arena base. -/
@[expose] def StoredShrinks : {js : List ℕ} → {n : ℕ} →
    {A : Level n (2 ^ js.headD port) (laneBits port suffix js)} →
    {C : Level (beforeRefresh js n) (2 ^ port) (port + suffix)} →
    {hist : ShrinkVertexHistory port suffix js A C} → {N : A.Network K} → {M : C.Network K} →
    {words : PayloadTape (guessRows port suffix js n)} →
    SelectedShrinks S port suffix hist N M words → ℕ → (ℕ → ℕ) → Prop
  | [], _, _, _, _, _, _, _, .nil .., _, _ => True
  | j :: js, n, _, _, _, N, _, _, .cons (step := step) term _ _ _ _ later, base, mem =>
    let a := arena n j (laneBits port suffix js) (2 ^ js.headD port) base
    Rows step a term.width N mem ∧
    ChildTapes step a.rankBase (step.outputNumbering.network term.network).width mem ∧
    StoredShrinks later (advanceBase n j (js.headD port) (laneBits port suffix js.tail) base) mem

private theorem rank_before_end (n j r out base : ℕ) :
    let a := arena n j r out base
    a.rankBase ≤ a.routes + a.count :=
  (rankBase_before_widths ..).trans ((Nat.le_add_right ..).trans (Nat.le_add_right ..))

/-- A nonempty selection remains stored after writes past the last route array. -/
theorem StoredShrinks.of_frame {js : List ℕ} {n j : ℕ}
    {A : Level n (2 ^ j) (shrinkBits j (laneBits port suffix js))}
    {C : Level (beforeRefresh (j :: js) n) (2 ^ port) (port + suffix)}
    {hist : ShrinkVertexHistory port suffix (j :: js) A C} {N : A.Network K} {M : C.Network K}
    {words : PayloadTape (guessRows port suffix (j :: js) n)}
    {sel : SelectedShrinks S port suffix hist N M words} {base : ℕ} {old mem : ℕ → ℕ}
    (stored : StoredShrinks sel base old)
    (frame : let a := finalArena port suffix js n j base
             ∀ k < a.routes + a.count, mem k = old k) :
    StoredShrinks sel base mem := by
  induction js generalizing n j base with
  | nil =>
    cases sel with
    | cons term order layout grid head later =>
      cases later
      obtain ⟨rows, tapes, _⟩ := stored
      have low := rank_before_end n j (port + suffix) (2 ^ port) base
      exact ⟨rows.of_frame (fun k hk => frame k (hk.trans_le low)),
        tapes.of_frame frame, trivial⟩
  | cons next js ih =>
    cases sel with
    | cons term order layout grid head later =>
      obtain ⟨rows, tapes, tail⟩ := stored
      have stop := tapes_before_final port suffix next js n j base
      have endWidth := (final_layout port suffix (next :: js) n j base).2.1
      have keep (k) (hk : k < _) := frame k (hk.trans_le (stop.trans
        (((Nat.le_add_right ..).trans endWidth.le).trans
          (Nat.le_add_right ..))))
      have low := rank_before_end n j (shrinkBits next (laneBits port suffix js))
        (2 ^ next) base
      exact ⟨rows.of_frame (fun k hk => keep k (hk.trans_le low)),
        tapes.of_frame keep, ih tail frame⟩

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock
