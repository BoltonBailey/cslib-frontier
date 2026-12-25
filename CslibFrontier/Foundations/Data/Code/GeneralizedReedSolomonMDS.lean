/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.GeneralizedReedSolomonCode
public import CslibFrontier.Foundations.Data.Code.ParityCheck
public import CslibFrontier.Foundations.Data.Code.WeightedChecks
public import CslibFrontier.Foundations.Data.BitString.ZModSpace
import CslibFrontier.Foundations.Data.Code.LinearCodeIOPP.ReedSolomonDual

/-!
# Generalized Reed–Solomon codes are MDS, and their duals are GRS codes

Roth defines a generalized Reed–Solomon (GRS) code over a field `F` by its canonical
parity-check matrix (5.1), rows `(v_i α_i ^ j)_i` for `j < n - k`, with distinct code locators
`α_i` and nonzero column multipliers `v_i` [Roth2006], §5.1.1. In the library this matrix is
`Cslib.Code.grsParityCheck α v (n - k)`. Here Roth's parity-check code is identified with the
evaluation code `generalizedReedSolomon α (w / v) k`, where `w` are the barycentric weights. From
this follow Propositions 5.1 (GRS codes are MDS) and 5.2 (the dual of a GRS code is a GRS code
on the same locators).

## Main results

* `Cslib.Code.parityCheckCode_grsParityCheck`: Roth's parity-check form (5.1) is an evaluation
  GRS code, with explicit multipliers.
* `Cslib.Code.range_transpose_grsParityCheck`: the rows of `grsParityCheck α u r` span
  `generalizedReedSolomon α u r`, [Roth2006], (5.3).
* `Cslib.Code.finrank_minDist_parityCheckCode_grsParityCheck`: GRS codes are MDS, [Roth2006],
  Proposition 5.1.
* `Cslib.Code.orthogonal_generalizedReedSolomon`: the dual of a GRS code, [Roth2006],
  Proposition 5.2.

## References

* [R. M. Roth, *Introduction to Coding Theory*, §5.1][Roth2006]
-/

public section

namespace Cslib.Code

open Finset Polynomial

variable {F ι : Type*} [Field F] {k : ℕ}

/-- The row space of `grsParityCheck α u r`, the matrix with rows `(u i α_i ^ j)_i` for `j < r`,
is `generalizedReedSolomon α u r`: Roth's generator matrix `G_GRS` encodes as in (5.3)
([Roth2006], §5.1.2, p. 150). -/
theorem range_transpose_grsParityCheck (α u : ι → F) (r : ℕ) :
    LinearMap.range (grsParityCheck α u r).transpose.mulVecLin = generalizedReedSolomon α u r := by
  have h : (grsParityCheck α u r).transpose.mulVecLin =
      (LinearMap.pi fun i => u i • LinearMap.proj i).comp (reedSolomonEncode α r) := by
    ext a i
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      grsParityCheck, Matrix.of_apply, LinearMap.comp_apply, LinearMap.pi_apply,
      LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul, reedSolomonEncode_eval_eq_sum,
      mul_sum]
    exact sum_congr rfl fun j _ => by ring
  rw [h, LinearMap.range_comp, range_reedSolomonEncode, generalizedReedSolomon]

section Locators

variable {N : ℕ} {α v : Fin N → F}

/-- **The parity-check form of a GRS code.** Let the code locators `α` be distinct and the column
multipliers `v` nonzero. The code with Roth's canonical parity-check matrix (5.1) ([Roth2006],
p. 148), rows `(v i α_i ^ j)_i` for `j < n - k`, is the evaluation code
`generalizedReedSolomon α (w / v) k`, where `w i = ∏_{j ≠ i} (α i - α j)⁻¹` are the barycentric
weights (`Lagrange.nodalWeight`). Roth shows in the proof of Proposition 5.2 (p. 149) that some
multipliers work, and (5.3) (p. 150) describes the evaluation form; the explicit multipliers
are derived here. Roth also takes the locators nonzero; that is not needed. The hypothesis
`k ≤ n` is Roth's and guards the truncated subtraction `n - k`. -/
theorem parityCheckCode_grsParityCheck (hk : k ≤ N) (hα : Function.Injective α)
    (hv : ∀ i, v i ≠ 0) :
    parityCheckCode (grsParityCheck α v (N - k)) =
      generalizedReedSolomon α (fun i => Lagrange.nodalWeight univ α i / v i) k := by
  have hw (i : Fin N) : Lagrange.nodalWeight univ α i ≠ 0 :=
    Lagrange.nodalWeight_ne_zero hα.injOn (mem_univ i)
  have hu (i : Fin N) : Lagrange.nodalWeight univ α i / v i ≠ 0 := div_ne_zero (hw i) (hv i)
  ext c
  have horth := LinearCodeIOPP.mem_reedSolomon_iff_orthog hk hα
    (fun i => c i / (Lagrange.nodalWeight univ α i / v i))
  simp only at horth
  rw [mem_parityCheckCode_grsParityCheck, mem_generalizedReedSolomon_iff_div_mem_reedSolomon hu,
    horth]
  simp only [Fin.forall_iff]
  refine forall_congr' fun m => forall_congr' fun _ => Eq.congr_left (sum_congr rfl fun i _ => ?_)
  rw [show (∏ j ∈ univ.erase i, (α i - α j))⁻¹ = Lagrange.nodalWeight univ α i by
    rw [Lagrange.nodalWeight, prod_inv_distrib]]
  simp only [Pi.mul_apply]
  field_simp [hw i, hv i]

/-- **GRS codes are MDS** [Roth2006], Proposition 5.1 (p. 148). With distinct code locators,
nonzero column multipliers and `1 ≤ k ≤ n`, the code with Roth's canonical parity-check matrix
(5.1) has dimension `k` and minimum distance `n - k + 1`. -/
theorem finrank_minDist_parityCheckCode_grsParityCheck [DecidableEq F] (hk1 : 1 ≤ k)
    (hk : k ≤ N) (hα : Function.Injective α) (hv : ∀ i, v i ≠ 0) :
    Module.finrank F (parityCheckCode (grsParityCheck α v (N - k))) = k ∧
      minDist (parityCheckCode (grsParityCheck α v (N - k)) : Set (Fin N → F)) =
        (N - k + 1 : ℕ) := by
  have hu (i : Fin N) : Lagrange.nodalWeight univ α i / v i ≠ 0 :=
    div_ne_zero (Lagrange.nodalWeight_ne_zero hα.injOn (mem_univ i)) (hv i)
  rw [parityCheckCode_grsParityCheck hk hα hv, finrank_generalizedReedSolomon hu,
    minDist_generalizedReedSolomon hu, finrank_reedSolomon hα (by simpa using hk),
    minDist_reedSolomon hα hk1 (by simpa using hk), Fintype.card_fin]
  exact ⟨rfl, rfl⟩

/-- **The dual of a GRS code** [Roth2006], Proposition 5.2 (p. 148, proof p. 149). With distinct
code locators `α`, nonzero column multipliers `v` and `k ≤ n`, the dual of
`generalizedReedSolomon α v k` is the GRS code `generalizedReedSolomon α (w / v) (n - k)` with
the same locators, where `w` are the barycentric weights. Roth states that the dual is a GRS
code on the same locators; here its multipliers are explicit. Roth's GRS code is the
parity-check code (5.1); `Cslib.Code.parityCheckCode_grsParityCheck` converts. -/
theorem orthogonal_generalizedReedSolomon (hk : k ≤ N) (hα : Function.Injective α)
    (hv : ∀ i, v i ≠ 0) :
    Cslib.BitString.orthogonal (generalizedReedSolomon α v k) =
      generalizedReedSolomon α (fun i => Lagrange.nodalWeight univ α i / v i) (N - k) := by
  have hw (i : Fin N) : Lagrange.nodalWeight univ α i ≠ 0 :=
    Lagrange.nodalWeight_ne_zero hα.injOn (mem_univ i)
  have hgrs : generalizedReedSolomon α v k = parityCheckCode
      (grsParityCheck α (fun i => Lagrange.nodalWeight univ α i / v i) (N - k)) := by
    rw [parityCheckCode_grsParityCheck hk hα fun i => div_ne_zero (hw i) (hv i)]
    congr 1
    funext i
    field_simp [hw i, hv i]
  rw [hgrs, orthogonal_parityCheckCode, range_transpose_grsParityCheck]

end Locators

end Cslib.Code
