/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Polyhedra.Hirsch.Tags

/-!
# From palette emissions to numerical layers

Defines the emission-palette interface `Cslib.Polyhedra.Hirsch.Layer.PaletteTheorem` and reduces
`NumericalLayers` to it via polynomial tag codes
(`Cslib.Polyhedra.Hirsch.Layer.numerical_of_palette`). For any target `rate`, instantiating
`PaletteTheorem` with exponent `3 * rate + 1` and palette size exceeding
`2 * |Player (2 ^ (3 * rate))| * factor` ensures `(2 * V) ^ rate ≤ b ^ (3 * rate + 1)` and produces
the required `StateSequence` from `Bundles.sequence`.

## Main definitions

* `Cslib.Polyhedra.Hirsch.Layer.PaletteTheorem`: existence of arbitrarily large palettes `Fin b`
  and bounded-turn emissions on `World.free (b ^ m * (k + 2))` for every `m > 0` and `k > 0`.

## Main results

* `Cslib.Polyhedra.Hirsch.Layer.numerical_of_palette`: `PaletteTheorem` implies `NumericalLayers`.

## Implementation notes

Ported from `OAI.Geometry.Hirsch.Palette` of [OpenAI2026Hirsch] (source revision `3344da5`).

## References

* [OpenAI2026Hirsch]
-/

@[expose] public section

noncomputable section

namespace Cslib.Polyhedra.Hirsch.Layer

/-- Palette emission interface: for every `m > 0` and lower bound `threshold`, there exist a
palette size `b ≥ max 2 threshold` and turn bound `D` such that `World.free (b ^ m * (k + 2))`
admits `Fin b`-valued `D`-turn emissions for every `k > 0`. -/
def PaletteTheorem : Prop :=
  ∀ m : ℕ, 0 < m → ∀ threshold : ℕ, ∃ b D : ℕ, 2 ≤ b ∧ threshold ≤ b ∧
    ∀ k, 0 < k → Nonempty ((World.free (b ^ m * (k + 2))).Emissions (Fin b) D)

/-- Conditional reduction from `PaletteTheorem` to `NumericalLayers` via `tagCode` and
`Bundles.sequence`. -/
theorem numerical_of_palette (input : PaletteTheorem) : NumericalLayers := by
  intro rate
  let r := 3 * rate
  let X := Player (2 ^ r)
  obtain ⟨b, D, hb, ht, hs⟩ := input (r + 1) (by omega) (2 * Fintype.card X * factor X r)
  let V := Fintype.card (Labels (Fin b) X r b)
  have he : V = b * (Fintype.card X * (factor X r * b)) := by simp [V]
  have hv : 0 < V := by
    have hi : 0 < Fintype.card X := Fintype.card_pos
    rw [he]
    unfold factor
    positivity
  have hh : 2 * V ≤ b ^ 3 := by
    calc
      _ = (2 * Fintype.card X * factor X r) * b ^ 2 := by rw [he]; ring
      _ ≤ b * b ^ 2 := Nat.mul_le_mul_right _ ht
      _ = _ := by ring
  have hr : (2 * V) ^ rate ≤ b ^ (r + 1) := by
    apply (Nat.pow_le_pow_left hh rate).trans
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by omega) (Nat.le_succ _)
  let code := tagCode (Fin b) (arena (2 ^ r)) (show b ^ (r + 1) ≤ b ^ (r + 1) from le_rfl)
  refine ⟨b ^ (r + 1), V, (2 * (D + 1) + 1) ^ V, hb.trans (Nat.le_self_pow (by omega) _), hv, hr,
    code, fun k hk => ?_⟩
  obtain ⟨p⟩ := hs k hk
  exact Bundles.sequence (tag_separates _ _) p (World.full_free _)

end Cslib.Polyhedra.Hirsch.Layer
