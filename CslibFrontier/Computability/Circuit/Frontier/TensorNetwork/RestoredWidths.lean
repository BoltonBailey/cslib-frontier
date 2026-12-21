/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryNetworkRefresh
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryRefreshGraphWords

/-!
# Slot widths of a numbered refresh

An external slot collects the old bundle, an internal slot carries the selected
header copies and payload, and a padding slot contributes no bits.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering

open PortRefresh RotationMap

variable {n p r restored pad : ℕ} {D : Type}

variable (L : Level n (2 ^ p) (p + r))
  (ports : RotationMap (Fin (2 ^ p)) D) (hn : 2 ≤ 2 ^ p)
  (nl : ∀ v i, ports.neighbor v i ≠ v) (slots : Slot D pad ≃ Fin restored)

variable {K : Type} [CommSemiring K]
  (N : L.Network K) (t : (plan L N).PortTerm (G := ports) (K := K))

/-- The refreshed external width is the sum of the exact old physical source widths. -/
theorem restoredWidth_external (a : Fin n × Fin (2 ^ p)) (g : BitString r) :
    (termNetwork L N hn nl slots t).width (restoredDart slots a g (.inl ())) =
      ∑ port : Fin (2 ^ p), N.width (oldDart a g port) := by
  obtain ⟨x, j⟩ := a
  let e := (((x, g), j), (.inl () : Slot D pad))
  change ((plan L N).slotWidth t.width) ((output L ports hn nl slots).edges.symm
    ((output L ports hn nl slots).edges e)) = _
  rw [Equiv.symm_apply_apply]
  rfl

/-- The selected internal width uses the actual admitted header dimensions and raw payload. -/
theorem restoredWidth_internal (x : Fin n) (port : Fin (2 ^ p)) (g : BitString r) (edge : D) :
    (termNetwork L N hn nl slots t).width
      (restoredDart slots (x, port) g (.inr (.inl edge))) =
      (t.template (x, g)).copies * (t.template (x, g)).headerWidth +
        (t.template (x, g)).payload (port, edge) := by
  let e := (((x, g), port), (.inr (.inl edge) : Slot D pad))
  change ((plan L N).slotWidth t.width) ((output L ports hn nl slots).edges.symm
    ((output L ports hn nl slots).edges e)) = _
  rw [Equiv.symm_apply_apply]
  exact (t.template (x, g)).width_eq (port, edge)

/-- All physical dummy arcs still have zero width. -/
theorem restoredWidth_padding (x : Fin n) (port : Fin (2 ^ p)) (g : BitString r)
    (padding : Fin pad) :
    (termNetwork L N hn nl slots t).width
      (restoredDart slots (x, port) g (.inr (.inr padding))) = 0 := by
  let e := (((x, g), port), (.inr (.inr padding) : Slot D pad))
  change ((plan L N).slotWidth t.width) ((output L ports hn nl slots).edges.symm
    ((output L ports hn nl slots).edges e)) = _
  rw [Equiv.symm_apply_apply]
  rfl

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering
