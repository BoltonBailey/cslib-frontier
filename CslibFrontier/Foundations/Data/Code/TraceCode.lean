/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.AlternantCode
public import CslibFrontier.Foundations.Data.Code.GeneralizedReedSolomonCode
public import Mathlib.RingTheory.Trace.Defs
import CslibFrontier.Foundations.Data.Code.GeneralizedReedSolomonMDS
import Mathlib.RingTheory.Trace.Basic

/-!
# Trace codes and Delsarte's theorem

For a field extension `E / F` and a code `C` over `E`, the trace code `T(C)` consists of the words
`(Tr z_1, …, Tr z_N)` for `z ∈ C` [Roth2006], Problem 5.27. Delsarte's theorem identifies the dual
of the subfield subcode `C ∩ F^N` with `T(C^⊥)` (Problem 5.27(3)); applied to alternant codes, the
dual of an alternant code is the trace code of a GRS code (Problem 5.27(4)).

## Main definitions

* `Cslib.Code.traceCode`: the trace code `T(C)`.

## Main results

* `Cslib.Code.orthogonal_subfieldSubcode`: Delsarte's theorem, `(C ∩ F^N)^⊥ = T(C^⊥)`.
* `Cslib.Code.orthogonal_alternantCode`: the dual of an alternant code is a trace code of a GRS
  code.

## References

* [R. M. Roth, *Introduction to Coding Theory*][Roth2006]
-/

public section

namespace Cslib.Code

open Finset

variable {F E ι : Type*} [Field F] [Field E] [Algebra F E] [Fintype ι]

variable (F) in
/-- The **trace code** `T(C) = {(Tr z_i)_i : z ∈ C}` over `F` of a code `C` over `E`
[Roth2006], Problem 5.27, pp. 174–175. It is linear over `F` (Problem 5.27(2)) by construction.
For an infinite or inseparable extension the trace is `0` and the trace code is `⊥`. -/
noncomputable def traceCode (C : Submodule E (ι → E)) : Submodule F (ι → F) :=
  (C.restrictScalars F).map (LinearMap.compLeft (Algebra.trace F E) ι)

omit [Fintype ι] in
/-- Membership in the trace code. -/
theorem mem_traceCode {C : Submodule E (ι → E)} {x : ι → F} :
    x ∈ traceCode F C ↔ ∃ z ∈ C, (fun i => Algebra.trace F E (z i)) = x := by
  simp only [traceCode, Submodule.mem_map, Submodule.restrictScalars_mem]
  rfl

/-- The dot product of a trace word with a word over `F` is the trace of the dot product over
`E`. -/
private theorem dotProduct_trace (x : ι → F) (z : ι → E) :
    (fun i => Algebra.trace F E (z i)) ⬝ᵥ x =
      Algebra.trace F E (z ⬝ᵥ fun i => algebraMap F E (x i)) := by
  simp only [dotProduct, map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_comm (z i), ← Algebra.smul_def, LinearMap.map_smul, smul_eq_mul, mul_comm]

/-- **Delsarte's theorem** [Roth2006], Problem 5.27(3). For a finite separable extension `E / F`,
the dual of the subfield subcode `C ∩ F^N` is the trace code of the dual of `C`. One inclusion is
`c · T(z) = T(c · z) = 0`. For the other, if `y` is orthogonal to `T(C^⊥)` and `z ∈ C^⊥`, then
`Tr(l (y · z)) = T(l z) · y = 0` for every `l ∈ E`, so `y · z = 0` because the trace form is
nondegenerate; hence `y ∈ (C^⊥)^⊥ = C`. -/
theorem orthogonal_subfieldSubcode [FiniteDimensional F E] [Algebra.IsSeparable F E]
    (C : Submodule E (ι → E)) :
    Cslib.BitString.orthogonal (subfieldSubcode F C) =
      traceCode F (Cslib.BitString.orthogonal C) := by
  refine le_antisymm ?_ ?_
  · rw [← Cslib.BitString.orthogonal_orthogonal (traceCode F _)]
    refine fun y hy => Cslib.BitString.mem_orthogonal.2 fun t ht =>
      Cslib.BitString.mem_orthogonal.1 hy t ?_
    rw [mem_subfieldSubcode, ← Cslib.BitString.orthogonal_orthogonal C]
    refine Cslib.BitString.mem_orthogonal.2 fun z hz => ?_
    refine (traceForm_nondegenerate F E).1 _ fun l => ?_
    have hlz : l • z ∈ Cslib.BitString.orthogonal C := Submodule.smul_mem _ l hz
    have h := Cslib.BitString.mem_orthogonal.1 ht _ (mem_traceCode.2 ⟨l • z, hlz, rfl⟩)
    rw [dotProduct_trace, smul_dotProduct, smul_eq_mul] at h
    rw [Algebra.traceForm_apply, mul_comm]
    exact h
  · rintro _ hy
    obtain ⟨z, hz, rfl⟩ := mem_traceCode.1 hy
    refine Cslib.BitString.mem_orthogonal.2 fun x hx => ?_
    rw [dotProduct_comm, dotProduct_trace, dotProduct_comm,
      Cslib.BitString.mem_orthogonal.1 hz _ (mem_subfieldSubcode.1 hx), map_zero]

/-- **Dual of an alternant code** [Roth2006], Problem 5.27(4). The dual of the alternant code with
locators `α`, multipliers `v` and designed distance `D` is the trace code of the GRS code
`{(v_j u(α_j))_j : deg u < D - 1}`. -/
theorem orthogonal_alternantCode [FiniteDimensional F E] [Algebra.IsSeparable F E]
    (α v : ι → E) (D : ℕ) :
    Cslib.BitString.orthogonal (alternantCode F α v D) =
      traceCode F (generalizedReedSolomon α v (D - 1)) := by
  rw [alternantCode, orthogonal_subfieldSubcode, orthogonal_parityCheckCode,
    range_transpose_grsParityCheck]

end Cslib.Code
