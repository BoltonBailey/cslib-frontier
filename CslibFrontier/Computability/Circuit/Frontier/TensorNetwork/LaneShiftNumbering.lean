/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalRecipeWireWords

/-!
# Translations of numbered lanes

Translating a binary lane preserves the base and slot coordinates.
The same translation works on both ends of every routed wire. Equality
of widths on the incident wires suffices to identify the received layout.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane

/-- Add a fixed lane to a numbered position or arc, leaving its first coordinate intact. -/
def shiftNum {α : Type*} {r : ℕ} (t : BitString r) : Equiv.Perm (α × BitString r) :=
  (Equiv.refl α).prodCongr (Equiv.addRight t)

/-- Each binary lane translation is its own inverse. -/
theorem shiftNum_involutive {α : Type*} {r : ℕ} (t : BitString r) :
    Function.Involutive (shiftNum (α := α) t) := by
  intro v
  exact Prod.ext rfl (by simp [shiftNum, add_assoc])

/-- The routing of a level commutes with translation. -/
theorem Level.route_shiftNum {n d r : ℕ} (L : Level n d r) (t : BitString r) (a : Arc n d r) :
    L.route (shiftNum t a) = shiftNum t (L.route a) :=
  Prod.ext rfl (add_right_comm ..)

/-- The half-wires of a translated position are the translated half-wires. -/
theorem Level.halfArc_shiftNum {n d r : ℕ} (L : Level n d r) (t : BitString r)
    (v : NumberedPosition n r) (s : Fin d ⊕ Fin d) :
    L.halfArc (shiftNum t v) s = shiftNum t (L.halfArc v s) := by
  rcases s with _ | _
  · rfl
  · exact L.route.injective (by
      change L.route (L.route.symm _) = L.route (shiftNum t (L.route.symm _))
      rw [L.route_shiftNum, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      rfl)

/-- The received widths of a translated position, from the translated widths. -/
theorem levelRecWidth_shiftNum {n d r : ℕ} (L : Level n d r) (t : BitString r)
    (v : NumberedPosition n r) (w w' : Arc n d r → ℕ)
    (h : ∀ s, w' (shiftNum t (L.halfArc v s)) = w (L.halfArc v s)) :
    levelRecWidth L (shiftNum t v) w' = levelRecWidth L v w :=
  funext fun _ => (congrArg w' (L.halfArc_shiftNum t v _)).trans (h _)

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
