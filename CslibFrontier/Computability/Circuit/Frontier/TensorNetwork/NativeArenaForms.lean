/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeShrinkingArena
public import Mathlib.Algebra.Ring.Subsemiring.Defs
public import Mathlib.Algebra.Ring.Pi

/-!
# Arithmetic closure of the shrinking arena

`arenaData` puts every count and address in a given subsemiring of
natural-valued functions once it contains the volume and starting address.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock.RegisterForms

variable {α : Type*} {A : Subsemiring (α → ℕ)}

/-- Counts and addresses available in the chosen arithmetic model. -/
structure ArenaData (a : α → Arena) : Prop where
  /-- Motif count. -/
  motifs : (fun x => (a x).motifs) ∈ A
  /-- Descriptor base. -/
  desc : (fun x => (a x).desc) ∈ A
  /-- Cut table base. -/
  slots : (fun x => (a x).slots) ∈ A
  /-- Child arc count. -/
  count : (fun x => (a x).count) ∈ A
  /-- First ranking workspace. -/
  ranks : (fun x => (a x).rankBase) ∈ A
  /-- Width tape base. -/
  widths : (fun x => (a x).widths) ∈ A
  /-- Route tape base. -/
  routes : (fun x => (a x).routes) ∈ A

/-- All seven quantities are affine in the volume and starting address. -/
theorem arenaData (j out : ℕ) {n r base : α → ℕ}
    (volume : (fun x => n x * 2 ^ r x) ∈ A) (hb : base ∈ A) :
    ArenaData (A := A) (fun x => arena (n x) j (r x) out (base x)) := by
  have literal (k : ℕ) : (fun _ : α => k) ∈ A := natCast_mem A k
  have scaled (k : ℕ) := A.mul_mem volume (literal k)
  have offset (k : ℕ) := A.add_mem hb (scaled k)
  have eq : (fun x => arena (n x) j (r x) out (base x)) =
      (fun x => ArenaSetup.layout (ArenaSetup.scales j out) (n x * 2 ^ r x) (base x)) :=
    funext fun _ => (ArenaSetup.layout_eq ..).symm
  rw [eq]
  let a := ArenaSetup.scales j out
  have widths := A.add_mem (offset a.widths) (literal 18)
  exact ⟨scaled a.motifs, offset a.desc, A.add_mem (offset a.slots) (literal 16),
    scaled a.count, A.add_mem (offset a.rankBase) (literal 16), widths,
    A.add_mem widths (scaled a.count)⟩

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock.RegisterForms
