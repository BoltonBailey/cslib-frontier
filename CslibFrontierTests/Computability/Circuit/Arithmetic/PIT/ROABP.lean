/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
import CslibFrontier.Computability.Circuit.Arithmetic.PIT.ROABP
import CslibFrontierTests.Computability.Circuit.Arithmetic.SumROABPPit.Model

/-!
# Tests for white-box rational ROABP PIT in `P`

Concrete interface and boundary tests for `CslibFrontier.Computability.Circuit.Arithmetic.PIT.ROABP`
(`encUnknownOrderROABP`, `params_add_le_length_encUnknownOrderROABP`, `UnknownOrderROABPPIT`,
`mem_unknownOrderROABPPIT`, and `unknownOrderROABPPIT_mem_P`), reusing the
`CslibFrontierTests.SumROABPPit.Model.sumVarsROABP` fixture (`sumVarsROABP_evalPoly`) alongside
zero-variable, zero-width, identically-zero, and fractional-rational witnesses.
-/

namespace CslibFrontierTests.Computability.Circuit.Arithmetic.PIT.ROABP

open Cslib.Circuits.Arithmetic Cslib.Circuits.Arithmetic.SumROABPPit MvPolynomial
open CslibFrontierTests.SumROABPPit.Model

example : UnknownOrderROABPPIT ∈ Cslib.Complexity.P encUnknownOrderROABP :=
  unknownOrderROABPPIT_mem_P

example :
    2 + 1 + 2 ≤ (encUnknownOrderROABP ⟨2, 1, 2, sumVarsROABP⟩).length ∧
      (⟨2, 1, 2, sumVarsROABP⟩ : Σ n d w, UnknownOrderROABP ℚ n d w) ∉
        UnknownOrderROABPPIT := by
  refine ⟨params_add_le_length_encUnknownOrderROABP sumVarsROABP, ?_⟩
  rw [mem_unknownOrderROABPPIT, sumVarsROABP_evalPoly]
  intro h
  have hv := congrArg (MvPolynomial.eval ![1, 0]) h
  simp at hv

example :
    let P : UnknownOrderROABP ℚ 2 1 2 :=
      { order := Equiv.swap 0 1
        leftVec := ![1, 0]
        rightVec := ![1, 0]
        layer := fun t =>
          if t = 0 then Matrix.of ![![Polynomial.X, -Polynomial.X], ![0, 0]]
          else Matrix.of ![![1, 0], ![1, 0]]
        layer_natDegree_le := fun t i j => by
          fin_cases t <;> fin_cases i <;> fin_cases j <;> simp }
    (⟨2, 1, 2, P⟩ : Σ n d w, UnknownOrderROABP ℚ n d w) ∈ UnknownOrderROABPPIT := by
  intro P
  rw [mem_unknownOrderROABPPIT, UnknownOrderROABP.evalPoly]
  have hprod : P.intervalProd 0 2 = P.intervalProd 0 1 * P.intervalProd 1 2 :=
    (P.intervalProd_mul (a := 0) (b := 1) (c := 2) (by omega) (by omega)).symm
  have h0 := P.intervalProd_singleton 0
  have h1 := P.intervalProd_singleton 1
  dsimp at h0 h1
  rw [hprod, h0, h1]
  simp [P, Fin.sum_univ_two, Matrix.mul_apply]

example :
    let P0c : UnknownOrderROABP ℚ 0 0 1 :=
      { order := Equiv.refl (Fin 0)
        leftVec := ![2]
        rightVec := ![1]
        layer := fun t => t.elim0
        layer_natDegree_le := fun t => t.elim0 }
    (⟨0, 0, 1, P0c⟩ : Σ n d w, UnknownOrderROABP ℚ n d w) ∉ UnknownOrderROABPPIT := by
  intro P0c
  rw [mem_unknownOrderROABPPIT, UnknownOrderROABP.evalPoly, P0c.intervalProd_empty le_rfl]
  intro h
  have hv := congrArg (MvPolynomial.eval Fin.elim0) h
  simp [P0c] at hv

example :
    let P00 : UnknownOrderROABP ℚ 0 0 0 :=
      { order := Equiv.refl (Fin 0)
        leftVec := Fin.elim0
        rightVec := Fin.elim0
        layer := fun t => t.elim0
        layer_natDegree_le := fun t => t.elim0 }
    (⟨0, 0, 0, P00⟩ : Σ n d w, UnknownOrderROABP ℚ n d w) ∈ UnknownOrderROABPPIT := by
  intro P00
  rw [mem_unknownOrderROABPPIT, UnknownOrderROABP.evalPoly]
  simp

example :
    let P1 : UnknownOrderROABP ℚ 1 1 1 :=
      { order := Equiv.refl (Fin 1)
        leftVec := ![1 / 3]
        rightVec := ![3 / 5]
        layer := fun _ => Matrix.of ![![Polynomial.C (1 / 2) * Polynomial.X]]
        layer_natDegree_le := fun _ i j => by
          fin_cases i
          fin_cases j
          simp }
    (⟨1, 1, 1, P1⟩ : Σ n d w, UnknownOrderROABP ℚ n d w) ∉ UnknownOrderROABPPIT := by
  intro P1
  have h0 := P1.intervalProd_singleton 0
  dsimp at h0
  rw [mem_unknownOrderROABPPIT, UnknownOrderROABP.evalPoly, h0]
  intro h
  have hv := congrArg (MvPolynomial.eval ![1]) h
  simp [P1] at hv

end CslibFrontierTests.Computability.Circuit.Arithmetic.PIT.ROABP
