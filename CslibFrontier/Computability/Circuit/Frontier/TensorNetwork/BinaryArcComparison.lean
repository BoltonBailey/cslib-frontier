/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryArcGrouping

/-!
# Replacing the residual-lane field in a flat arc ordinal

A comparison reads the residual field of the source ordinal, removes just that
field, and installs its XOR with the bundle lane. This arithmetic keeps the
base, mask, consumed slot and tag intact.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

open BitString Geometry

/-- First bit of the residual lane in a flat source ordinal. -/
abbrev residualStart (j : ℕ) := 2 * 2 ^ j + 1 + j + tagBits (2 ^ j)

/-- Replace just the residual field by its displacement from the bundle's lane. -/
def replaceResidual (j r u bundle : ℕ) :=
  let high := residualStart j
  let rest := window (u % 2 ^ shrinkBits j r) high r
  u - 2 ^ high * rest + 2 ^ high * (rest ^^^ (bundle % 2 ^ r))

private theorem replace_word (j r arc mask slot tag rest lane : ℕ) :
    relativeWord j r arc mask slot tag rest lane =
      relativeWord j r arc mask slot tag rest 0 - 2 ^ residualStart j * rest +
        2 ^ residualStart j * (rest ^^^ lane) := by
  let common := mask + 2 ^ (2 * 2 ^ j + 1) * (slot + 2 ^ j * tag) + 2 ^ shrinkBits j r * arc
  have separate (l : ℕ) : relativeWord j r arc mask slot tag rest l =
      common + 2 ^ residualStart j * (rest ^^^ l) := by
    simp only [relativeWord, common, residualStart, pow_add]
    ring
  rw [separate lane, separate 0, Nat.xor_zero, Nat.add_sub_cancel]

private theorem ticket_zero {n j r : ℕ} (u : Fin (arcCount n j r)) :
    relativeTicket j r u 0 = u.val := by
  obtain ⟨⟨a,x⟩, rfl⟩ := (arcNumber n _ _).surjective u
  let b : Bundle (Fin n) (Fin (tagBits (2 ^ j)) → ZMod 2) (BitString r) (2 ^ j) := (a, 0, 0)
  have z : (equivFin r 0).val = 0 := val_equivFin_false r
  have low : (bundleNumber n j r b).val % 2 ^ r = 0 := by
    change ((equivFin _ 0).val + 2 ^ r * _) % 2 ^ r = 0
    simp [z]
  have hs := relativeTicket_eq b a x
  rw [relativeTicket, low] at hs
  change relativeWord _ _ _ _ _ _ _ _ = _
  rw [Nat.zero_mod, hs]
  rw [show bundleLane b = 0 from rfl, relativeArcNumber_zero, Equiv.symm_apply_apply]

/-- Replacing the residual bits computes the relative comparison ticket for any flat index. -/
theorem replaceResidual_eq (j r u b : ℕ) :
    replaceResidual j r u b = relativeTicket j r u b := by
  have bound : u < arcCount (u + 1) j r := Nat.lt_of_succ_le
    ((Nat.le_mul_of_pos_right _ (Nat.two_pow_pos j)).trans
      (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)))
  have z : relativeTicket j r u 0 = u := ticket_zero (n := u + 1) (j := j) (r := r) ⟨u, bound⟩
  unfold relativeTicket at z ⊢
  rw [Nat.zero_mod] at z
  rw [replace_word, z]
  rfl

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep
