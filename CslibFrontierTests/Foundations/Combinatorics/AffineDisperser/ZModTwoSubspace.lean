/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

import CslibFrontier.Foundations.Combinatorics.AffineDisperser.ZModTwoSubspace

/-!
# Ordinary-Import Tests for the `ZMod 2` Affine-Subspace Characterization

Exercises `Cslib.BitString.isAffineDisperser_iff_forall_affineSubspace_zmod2` on the affine line
`Fin 1 → ZMod 2` (`n = 1, d = 1`), where the coordinate projection separates the two points and
a constant function does not.
-/

open Cslib Cslib.BitString

namespace CslibFrontierTests.Foundations.Combinatorics.AffineDisperser.ZModTwoSubspace

/-- On the affine line `Fin 1 → ZMod 2`, the identity bit `x ↦ x 0` is a `1`-dimensional affine
disperser via `isAffineDisperser_iff_forall_affineSubspace_zmod2`. -/
example : IsAffineDisperser (fun x : BitString 1 ↦ x 0) 1 := by
  rw [isAffineDisperser_iff_forall_affineSubspace_zmod2]
  intro A _ hdim
  have htop : A.direction = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [hdim, Module.finrank_fin_fun])
  have hmem : ∀ v : Fin 1 → ZMod 2, v ∈ A := by
    intro v
    obtain ⟨c, hc⟩ := ‹(A : Set (Fin 1 → ZMod 2)).Nonempty›
    have hv : v - c ∈ A.direction := by rw [htop]; trivial
    simpa [vsub_eq_sub, sub_add_cancel] using AffineSubspace.vadd_mem_of_mem_direction hv hc
  refine ⟨fun _ ↦ 0, hmem _, fun _ ↦ 1, hmem _, ?_⟩
  decide

/-- A constant Boolean function is not a `1`-dimensional affine disperser on `BitString 1`,
witnessed via `isAffineDisperser_iff_forall_affineSubspace_zmod2`. -/
example : ¬ IsAffineDisperser (fun _ : BitString 1 ↦ false) 1 := by
  rw [isAffineDisperser_iff_forall_affineSubspace_zmod2]
  push Not
  refine ⟨⊤, ⟨0, trivial⟩, ?_, fun u _ v _ ↦ rfl⟩
  rw [AffineSubspace.direction_top, finrank_top, Module.finrank_fin_fun]

end CslibFrontierTests.Foundations.Combinatorics.AffineDisperser.ZModTwoSubspace
