/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.ButterflyClockWindow
import Mathlib.Logic.Equiv.Basic

/-!
# Independent native clock witnesses in their actual physical buckets

Only active clock ticks are guessed. Prefix and padding rows are literal and
contribute no extra multiplicity, including when the clock has zero ticks.

## Main results

* `field_at_local` recovers a witness using just one lane.
* `atRow_field_inactive` fixes every prefix and padding field.
* `sum_active` counts chronological assignments from the physical rows.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Clock

open Layers

variable {h low t : ℕ} (pre : ℕ) (cap : pre + t ≤ 2 ^ (h + low))

/-- Physical bucket containing a public clock tick. -/
@[expose] def lane (j : Fin t) : Lane h := (Batcher.coordinates h low (position pre cap j)).1

/-- Local guesses contain one value for every active tick of this bucket. -/
abbrev Local (C : Type*) (l : Lane h) := {j : Fin t // lane pre cap j = l} → C

/-- Independent bucket guesses are in bijection with one chronological assignment. -/
@[expose] def histories (C : Type*) : (∀ l, Local pre cap C l) ≃ (Fin t → C) :=
  (Equiv.piCongrFiberwise (f := lane pre cap) (γ₁ := fun _ => C)
    (γ₂ := Local pre cap C) (fun _ => Equiv.refl _)).symm

/-- Locate one field of an independently chosen bucket assignment by physical row. -/
@[expose] def atRow {A : Lane h → Type*} {B : Type*} (field : ∀ l, A l → Offset low → B)
    (z : ∀ l, A l) (i : Fin (2 ^ (h + low))) : B :=
  let (l, o) := Batcher.coordinates h low i
  field l (z l) o

/-- Read an active local witness or the literal field at an inactive public row. -/
@[expose] def field {C B : Type*} (read : C → B) (literal : Fin (2 ^ (h + low)) → B)
    (l : Lane h) (z : Local pre cap C l) (o : Offset low) : B :=
  let i := Batcher.row l o
  if hi : pre ≤ i.val ∧ i.val < pre + t then
    let j : Fin t := ⟨i.val - pre, by omega⟩
    have he : position pre cap j = i := Fin.ext (by change pre + (i.val - pre) = _; omega)
    have hl : lane pre cap j = l := by simp [lane, he, i]
    read (z ⟨j, hl⟩)
  else literal i

/-- The active local index reads the supplied witness at its exact physical offset. -/
theorem field_at_local {C B : Type*} (read : C → B)
    (literal : Fin (2 ^ (h + low)) → B) (l : Lane h) (z : Local pre cap C l)
    (j : {i : Fin t // lane pre cap i = l}) :
    field pre cap read literal l z (Batcher.coordinates h low (position pre cap j.val)).2 =
      read (z j) := by
  obtain ⟨j, hj⟩ := j
  subst l
  let i := position pre cap j
  let q := Batcher.coordinates h low i
  have hrow : Batcher.row q.1 q.2 = i := (Batcher.coordinates h low).symm_apply_apply i
  have hi : pre ≤ (Batcher.row q.1 q.2).val ∧ (Batcher.row q.1 q.2).val < pre + t := by
    rw [hrow]
    dsimp [i, position]
    omega
  change field pre cap read literal q.1 z q.2 = _
  unfold field
  rw [dite_eq_left hi]
  exact congrArg (fun x => read (z x)) (Subtype.ext (Fin.ext (by simp [hrow, i, position])))

/-- At an active address the physical source returns exactly its chronological witness. -/
theorem atRow_field {C B : Type*} (read : C → B) (literal : Fin (2 ^ (h + low)) → B)
    (z : ∀ l, Local pre cap C l) (j : Fin t) :
    atRow (field pre cap read literal) z (position pre cap j) =
      read (histories pre cap C z j) :=
  field_at_local pre cap read literal _ (z _) ⟨j, rfl⟩

/-- Inactive addresses have no guessed witness or free emitted fields. -/
theorem atRow_field_inactive {C B : Type*} (read : C → B)
    (literal : Fin (2 ^ (h + low)) → B) (z : ∀ l, Local pre cap C l)
    (i : Fin (2 ^ (h + low))) (hi : ¬(pre ≤ i.val ∧ i.val < pre + t)) :
    atRow (field pre cap read literal) z i = literal i := by
  let q := Batcher.coordinates h low i
  have he : Batcher.row q.1 q.2 = i := (Batcher.coordinates h low).symm_apply_apply i
  change field pre cap read literal q.1 (z q.1) q.2 = _
  dsimp only [field]
  exact (dite_eq_right fun hpos => hi (he ▸ hpos)).trans (congrArg literal he)

/-- Reading the active physical rows counts each chronological assignment once.
The literal fields outside the clock window have no effect on this sum. -/
theorem sum_active {C B R : Type*} [Fintype C] [AddCommMonoid R]
    (read : C → B) (literal : Fin (2 ^ (h + low)) → B) (f : (Fin t → B) → R) :
    (∑ z : ∀ l, Local pre cap C l,
      f (fun j => atRow (field pre cap read literal) z (position pre cap j))) =
      ∑ u : Fin t → C, f (fun j => read (u j)) := by
  simp only [atRow_field]
  exact (histories pre cap C).sum_comp (fun u => f (fun j => read (u j)))

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Clock
