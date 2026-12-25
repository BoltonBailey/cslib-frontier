/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.ReedSolomon

/-!
# Generalized Reed–Solomon codes in evaluation form

A generalized Reed–Solomon (GRS) code has code locators `α₁, …, αₙ` and column multipliers
`v₁, …, vₙ`. In evaluation form it is the set of words `i ↦ v i · p (α i)` with `deg p < k`, the
image of the Reed–Solomon code `Cslib.Code.reedSolomon α k` under coordinatewise scaling by `v`
[Roth2006], §5.1. With nonzero multipliers the scaling preserves dimension and minimum distance.
Roth's parity-check form and Propositions 5.1–5.2 are in
`CslibFrontier.Foundations.Data.Code.GeneralizedReedSolomonMDS`.

## Main definitions

* `Cslib.Code.generalizedReedSolomon`: the GRS code in evaluation form.

## Main results

* `Cslib.Code.mem_generalizedReedSolomon`: membership is `v` times a Reed–Solomon codeword.
* `Cslib.Code.finrank_generalizedReedSolomon`, `Cslib.Code.minDist_generalizedReedSolomon`:
  nonzero multipliers preserve dimension and minimum distance.

## References

* [R. M. Roth, *Introduction to Coding Theory*, §5.1][Roth2006]
-/

public section

namespace Cslib.Code

variable {F ι : Type*} [Field F]

/-- The *generalized Reed–Solomon code* with code locators `α`, column multipliers `v` and
degree bound `k`: the words `i ↦ v i · p (α i)` for the polynomials `p` of degree less than `k`.
This is the evaluation form. Roth's canonical parity-check form (5.1) is identified with it by
`Cslib.Code.parityCheckCode_grsParityCheck`. Roth requires distinct locators and nonzero
multipliers; the definition does not, and the theorems that need them assume them. -/
@[expose] noncomputable def generalizedReedSolomon (α v : ι → F) (k : ℕ) :
    Submodule F (ι → F) :=
  (reedSolomon α k).map (LinearMap.pi fun i => v i • LinearMap.proj i)

variable {α v : ι → F} {k : ℕ} {c : ι → F}

/-- A word is in `generalizedReedSolomon α v k` exactly when it is `v` times a Reed–Solomon
codeword. -/
theorem mem_generalizedReedSolomon :
    c ∈ generalizedReedSolomon α v k ↔ ∃ x ∈ reedSolomon α k, (fun i => v i * x i) = c := by
  simp only [generalizedReedSolomon, Submodule.mem_map]
  exact exists_congr fun x => and_congr_right fun _ => by
    rw [funext_iff, funext_iff]; simp [smul_eq_mul]

/-- With nonzero column multipliers, `c ∈ generalizedReedSolomon α v k` exactly when `c / v` is a
Reed–Solomon codeword. -/
theorem mem_generalizedReedSolomon_iff_div_mem_reedSolomon (hv : ∀ i, v i ≠ 0) :
    c ∈ generalizedReedSolomon α v k ↔ (fun i => c i / v i) ∈ reedSolomon α k := by
  rw [mem_generalizedReedSolomon]
  constructor
  · rintro ⟨x, hx, rfl⟩
    convert hx using 1
    funext i
    field_simp [hv i]
  · intro h
    exact ⟨_, h, funext fun i => mul_div_cancel₀ _ (hv i)⟩

/-- Scaling by nonzero column multipliers preserves the dimension. -/
theorem finrank_generalizedReedSolomon (hv : ∀ i, v i ≠ 0) :
    Module.finrank F (generalizedReedSolomon α v k) = Module.finrank F (reedSolomon α k) := by
  have hinj : Function.Injective (LinearMap.pi fun i => v i • LinearMap.proj i :
      (ι → F) →ₗ[F] ι → F) := fun x y h => funext fun i => by
    have := congrFun h i
    simp only [LinearMap.pi_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul] at this
    exact mul_left_cancel₀ (hv i) this
  exact (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hinj _)).symm

/-- Scaling by nonzero column multipliers preserves the minimum distance. -/
theorem minDist_generalizedReedSolomon [Fintype ι] [DecidableEq F] (hv : ∀ i, v i ≠ 0) :
    minDist (generalizedReedSolomon α v k : Set (ι → F)) =
      minDist (reedSolomon α k : Set (ι → F)) := by
  have hset : (generalizedReedSolomon α v k : Set (ι → F)) =
      Pi.map (fun i a => v i * a) '' (reedSolomon α k : Set (ι → F)) := by
    ext c
    simp only [SetLike.mem_coe, mem_generalizedReedSolomon, Set.mem_image]
    rfl
  rw [hset]
  exact minDist_image_piMap (fun i => mul_right_injective₀ (hv i)) _

end Cslib.Code
