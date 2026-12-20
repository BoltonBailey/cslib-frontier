/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Boolean.IncidenceCNF.SingleCycle
import CslibFrontier.Computability.Circuit.Boolean.IncidenceCNF.Unconditional
import CslibFrontier.Computability.Circuit.Boolean.IncidenceCNF.Vandermonde
import CslibFrontier.Foundations.Data.Matrix.HamiltonianCycle

/-! Concrete boundary and evaluation tests for the incidence-graph 2-CNF development:
Boolean and non-Boolean evaluations of `H` and `P`, cycle-cover solutions, permutation matrices and
asymmetric `Matrix.splitVertex`, and Vandermonde minor tables on and off the middle layer. -/

set_option linter.privateModule false

namespace CslibFrontierTests.IncidenceCNF

open Cslib Cslib.Circuits Cslib.Circuits.IncidenceCNF BitString MvPolynomial
open Cslib.ForMathlib.Equiv.Perm (sign_eq_prod_inversions matrixBits)

/-! ### `H` and `P` on small graphs -/

example : H (Fin 3) (fun _ => true) = true := (H_eq_true_iff _).mpr fun _ => .inl rfl

example : H (Fin 2) (fun _ => false) = false := by
  refine Bool.eq_false_iff.mpr fun h => ?_
  rcases (H_eq_true_iff _).mp h ⟨s(0, 1), by simp⟩ with h | h
  · exact Bool.false_ne_true h
  · exact Bool.false_ne_true (h 0 (Sym2.mem_mk_left _ _))

-- Non-Boolean edge value `5` on an uncovered edge.
example : MvPolynomial.eval (Sum.elim ![(1 : ℚ), 0] fun _ => 5) (P (Fin 2) ℚ) = 5 := by
  have he : ∀ e : Edge (Fin 2), e = ⟨s(0, 1), by simp⟩ := by decide
  rw [eval_P, Fintype.sum_eq_single ![true, false]]
  · rw [Fintype.prod_eq_single ⟨s(0, 1), by simp⟩ fun e h => absurd (he e) h]
    simp [Fin.prod_univ_two, Inside, Sym2.mem_iff]
  · intro x hx
    refine mul_eq_zero_of_left ?_ _
    rw [Fin.prod_univ_two]
    have hx' : ¬(x 0 = true ∧ x 1 = false) := fun ⟨h0, h1⟩ =>
      hx (funext fun i => by fin_cases i <;> simp [h0, h1])
    cases h0 : x 0 <;> cases h1 : x 1 <;> simp_all

/-! ### Hamiltonian cycle covers and vertex splitting -/

example : (Equiv.Perm.sign (Equiv.swap (0 : Fin 2) 1) : ℤ) = -1 := by
  rw [sign_eq_prod_inversions]
  decide

example : CycleCover.IsSolution (0 : Fin 3) (CycleCover.enc (finRotate 3) ∅) :=
  (CycleCover.isSolution_iff 0 _).mpr ⟨finRotate 3, ∅, by decide, by simp, by simp, rfl⟩

example :
    matrixBits (finRotate 3) = ![false, true, false, false, false, true, true, false, false] := by
  decide

example :
    Matrix.splitVertex !![(1 : ℚ), 2; 3, 4] 0 (some 0) none = 1 ∧
    Matrix.splitVertex !![(1 : ℚ), 2; 3, 4] 0 (some 0) (some 1) = 0 ∧
    Matrix.splitVertex !![(1 : ℚ), 2; 3, 4] 0 none (some 1) = 2 := by
  simp [Matrix.splitVertex]

/-! ### Vandermonde minor tables on and off the middle layer -/

private theorem minorTable_one :
    (Matrix.rectVandermonde ![(0 : ℚ), 1] 1 1).transpose.minorTable ![true, false] = 1 := by
  rw [Matrix.minorTable_rectVandermonde _ _ (by decide)]
  refine Finset.prod_eq_one fun q _ => ?_
  rcases q with ⟨⟨a, b⟩, hab⟩
  fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | simp

private theorem injective_v : Function.Injective (![0, 1] : Fin 2 → ℚ) := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp_all

-- Nonzero on the middle layer `|x| = 1`, zero off the middle layer `|x| = 2`.
example :
    MvPolynomial.eval (vdmPoint ℚ (![0, 1] : Fin 2 → ℚ) 2 2 (BitString.bitPoint ![true, false]))
      (P (VdmV 2) ℚ) ≠ 0 := by
  rw [eval_P_vdmPoint injective_v (by norm_num) (by norm_num)]
  refine mul_ne_zero (vdmConst_ne_zero injective_v (by norm_num) (by norm_num)
    fun i j _ _ h => Nat.pow_right_injective le_rfl (by exact_mod_cast h)) ?_
  rw [show Nat.succ 1 / 2 = 1 from rfl, minorTable_one]
  exact one_ne_zero

example :
    MvPolynomial.eval (vdmPoint ℚ (![0, 1] : Fin 2 → ℚ) 2 2 (BitString.bitPoint ![true, true]))
      (P (VdmV 2) ℚ) = 0 := by
  rw [eval_P_vdmPoint injective_v (by norm_num) (by norm_num),
    Matrix.minorTable_of_card_ne _ (by decide), mul_zero]

end CslibFrontierTests.IncidenceCNF
