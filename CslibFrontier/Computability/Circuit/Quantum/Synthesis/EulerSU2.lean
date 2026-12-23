/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Computability.Circuit.Quantum.PhaseGates
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import CslibFrontier.Computability.Circuit.Quantum.GateMatrix
import CslibFrontier.Foundations.Quantum.Clifford
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Single-qubit `SU(2)` rotations, Euler decompositions, and exact commutator factorization

This module establishes the single-qubit `SU(2)` algebra needed for quantum gate synthesis
(Euler decompositions and the Dawson–Nielsen Solovay–Kitaev group-commutator step) directly on the
register gate type `Cslib.Quantum.Gate 1 = Matrix.unitaryGroup (Fin 1 → Bool) ℂ`:

1. **Single-qubit Pauli and axis-angle rotation gates (`pauliYGate`, `rotAxis`, `rotX`, `rotY`,
   `rotZ`):**
   Combining `Gate.not`, `Gate.pauliZ`, and `pauliYGate` (reindexing `Cslib.Quantum.pauliY` to
   `Fin 1 → Bool`) yields `rotAxis n hn θ = cos(θ/2) I - i sin(θ/2)(n·σ)` with `det = 1`, group
   laws (`rotAxis_zero`, `rotAxis_add`, `rotAxis_neg`, `star_rotAxis`), and explicit matrix
   entries.
2. **Exact Clifford+T rotation bridges (`phaseT_eq_globalPhase_rotZ`,
   `phaseS_eq_globalPhase_rotZ`, `hadamard_conj_rotZ`, `phaseS_conj_rotX`,
   `phaseS_conj_rotAxis`, `star_phaseS_eq`):**
   Identifies `Gate.phaseT` and `Gate.phaseS` with `rotZ` up to global phase, and proves the
   exact Clifford conjugations `H R_z(θ) H = R_x(θ)`, `S R_x(θ) S† = R_y(θ)`, and 90-degree axis
   rotation by `S`.
3. **Euler decompositions and axis conjugation (`su2_factor_globalPhase`, `su2_euler_zyz`,
   `su2_eq_rotAxis_Icc`, `su2_exists_conj_axes`, `su2_euler_orthAxes`):**
   Every `U : Gate 1` factors as a global phase times an `SU(2)` matrix (`det = 1`), admits a
   `Z–Y–Z` Euler decomposition ([Nielsen & Chuang][NielsenChuang2010], Section 4.2, Theorem 4.1)
   and an axis-angle representation with `θ ∈ [0, 2π]`, and any orthonormal pair of axes `(n, m)`
   in `ℝ³` is `SU(2)`-conjugate to `(e_z, e_y)`, giving Euler decompositions along arbitrary
   orthogonal axes.
4. **Operator norm and Dawson–Nielsen commutator factorization (`norm_rotAxis_sub_one`,
   `su2_commutator_factor`):**
   Under `Matrix.Norms.L2Operator`, `‖rotAxis n hn θ - 1‖ = 2 |sin(θ / 4)|`, and every `U ∈ SU(2)`
   factors as a balanced group commutator `U = V W V† W†` with `V, W ∈ SU(2)` and
   `‖V - 1‖, ‖W - 1‖ ≤ √‖U - 1‖` ([Dawson & Nielsen][DawsonNielsen2006], Section 4.1).

## Main definitions

* `Cslib.Quantum.Synthesis.pauliYGate`: single-qubit Pauli-`Y` register gate on `Fin 1 → Bool`.
* `Cslib.Quantum.Synthesis.rotAxis`, `Cslib.Quantum.Synthesis.rotX`,
  `Cslib.Quantum.Synthesis.rotY`, `Cslib.Quantum.Synthesis.rotZ`: axis-angle and coordinate-axis
  `SU(2)` rotations in `Gate 1`.

## Main results

* `Cslib.Quantum.Synthesis.rotAxis_add`, `Cslib.Quantum.Synthesis.det_rotAxis`: group law and unit
  determinant for axis-angle rotations.
* `Cslib.Quantum.Synthesis.phaseT_eq_globalPhase_rotZ`,
  `Cslib.Quantum.Synthesis.phaseS_eq_globalPhase_rotZ`,
  `Cslib.Quantum.Synthesis.hadamard_conj_rotZ`, `Cslib.Quantum.Synthesis.phaseS_conj_rotX`,
  `Cslib.Quantum.Synthesis.phaseS_conj_rotAxis`, `Cslib.Quantum.Synthesis.star_phaseS_eq`:
  exact Clifford+T rotation bridges.
* `Cslib.Quantum.Synthesis.su2_factor_globalPhase`,
  `Cslib.Quantum.Synthesis.su2_euler_zyz_of_det_one`, `Cslib.Quantum.Synthesis.su2_euler_zyz`,
  `Cslib.Quantum.Synthesis.su2_eq_rotAxis_Icc`, `Cslib.Quantum.Synthesis.rotZ_conj_rotAxis`,
  `Cslib.Quantum.Synthesis.su2_exists_conj_axes`, `Cslib.Quantum.Synthesis.su2_euler_orthAxes`,
  `Cslib.Quantum.Synthesis.su2_five_factor_axes`: `SU(2)` Euler decompositions and axis
  conjugation.
* `Cslib.Quantum.Synthesis.norm_rotAxis_sub_one`,
  `Cslib.Quantum.Synthesis.su2_commutator_factor`: operator-norm formula and exact `SU(2)`
  group-commutator factorization.

## References

* [C. M. Dawson, M. A. Nielsen, *The Solovay–Kitaev algorithm*][DawsonNielsen2006], Section 4.1
  ("Balanced commutators in `SU(2)`", `arXiv:quant-ph/0505030v2`).
* [M. A. Nielsen, I. L. Chuang, *Quantum Computation and Quantum Information*][NielsenChuang2010],
  Section 4.2, Theorem 4.1.
-/

public section

namespace Cslib.Quantum.Synthesis

open Matrix Cslib.Quantum
open scoped Matrix.Norms.L2Operator

/-! ### `2 × 2` matrix helpers on `Fin 1 → Bool` -/

/-- Shorthand for single-qubit `2 × 2` complex matrices. -/
private abbrev M1 := Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ

/-- Constant `Fin 1 → Bool` basis vector with bit `b`. -/
private abbrev bit1 (b : Bool) : Fin 1 → Bool := fun _ => b

private lemma bit1_eq_self (x : Fin 1 → Bool) : bit1 (x 0) = x :=
  funext fun i => by rw [Fin.eq_zero i]

private lemma fin1_eq_iff (y x : Fin 1 → Bool) : y = x ↔ y 0 = x 0 :=
  ⟨fun h => congrFun h 0, fun h => funext fun i => by rw [Fin.eq_zero i, h]⟩

private lemma gate_star_eq_inv (U : Gate 1) : star U = U⁻¹ :=
  (eq_inv_of_mul_eq_one_left (Unitary.star_mul_self U)).symm

private lemma conj_mul_gate (S A B : Gate 1) :
    S * (A * B) * star S = (S * A * star S) * (S * B * star S) := by
  simp [gate_star_eq_inv, mul_assoc]

private lemma conj_star_gate (S A : Gate 1) :
    star (S * A * star S) = S * star A * star S := by
  simp only [star_mul, star_star, mul_assoc]

private lemma conj_star_conj (S U : Gate 1) : S * (star S * U * S) * star S = U := by
  simp [gate_star_eq_inv, mul_assoc]

private lemma conj_pauli_mul (A B : Gate 1) (P : M1) :
    ((A * B : Gate 1) : M1) * P * star ((A * B : Gate 1) : M1) =
      (A : M1) * ((B : M1) * P * star (B : M1)) * star (A : M1) := by
  simp only [Submonoid.coe_mul, star_mul, Matrix.mul_assoc]

private lemma conj_pauli_of_star {A : Gate 1} {P Q : M1}
    (h : ((star A : Gate 1) : M1) * P * star ((star A : Gate 1) : M1) = Q) :
    (A : M1) * Q * star (A : M1) = P := by
  rw [← h, Unitary.coe_star, star_star]
  simp only [← Matrix.mul_assoc, Matrix.mem_unitaryGroup_iff.mp A.property, Matrix.one_mul]
  rw [Matrix.mul_assoc, Matrix.mem_unitaryGroup_iff.mp A.property, Matrix.mul_one]

private lemma matrix_mul_apply_fin1 (A B : M1) (y x : Fin 1 → Bool) :
    (A * B) y x = A y (bit1 true) * B (bit1 true) x + A y (bit1 false) * B (bit1 false) x := by
  rw [Matrix.mul_apply, ← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp, Fintype.sum_bool]
  rfl

private lemma ext_fin1_bool {A B : M1}
    (hff : A (bit1 false) (bit1 false) = B (bit1 false) (bit1 false))
    (hft : A (bit1 false) (bit1 true) = B (bit1 false) (bit1 true))
    (htf : A (bit1 true) (bit1 false) = B (bit1 true) (bit1 false))
    (htt : A (bit1 true) (bit1 true) = B (bit1 true) (bit1 true)) : A = B := by
  ext y x
  rw [← bit1_eq_self y, ← bit1_eq_self x]
  cases y 0 <;> cases x 0 <;> assumption

private def fin2ToFin1Bool : Fin 2 ≃ (Fin 1 → Bool) where
  toFun i := bit1 (decide (i = 1))
  invFun x := if x 0 then 1 else 0
  left_inv i := by fin_cases i <;> rfl
  right_inv x := by
    funext i
    rw [Fin.eq_zero i]
    cases hx : x 0 <;> simp [bit1, hx]

private lemma det_fin1_bool (A : M1) :
    A.det = A (bit1 false) (bit1 false) * A (bit1 true) (bit1 true) -
      A (bit1 false) (bit1 true) * A (bit1 true) (bit1 false) := by
  rw [← Matrix.det_submatrix_equiv_self fin2ToFin1Bool A, Matrix.det_fin_two]
  rfl

@[local simp] private lemma det_gate_mul (U V : Gate 1) :
    Matrix.det ((U * V : Gate 1) : M1) = Matrix.det (U : M1) * Matrix.det (V : M1) := by
  rw [Submonoid.coe_mul, Matrix.det_mul]

@[local simp] private lemma det_gate_star (M : M1) :
    Matrix.det (star M) = star (Matrix.det M) := by
  rw [Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose]

private lemma norm_det_gate (U : Gate 1) : ‖Matrix.det (U : M1)‖ = 1 := by
  have hsq : ‖Matrix.det (U : M1)‖ ^ 2 = 1 := by
    have h : ((‖Matrix.det (U : M1)‖ ^ 2 : ℝ) : ℂ) = 1 := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← Complex.star_def, ← det_gate_star,
        ← Unitary.coe_star, ← det_gate_mul, Unitary.mul_star_self]
      exact Matrix.det_one
    exact_mod_cast h
  nlinarith [norm_nonneg (Matrix.det (U : M1))]

private lemma su2_entries {U : Gate 1} (hU : Matrix.det (U : M1) = 1) :
    (U : M1) (bit1 true) (bit1 true) = star ((U : M1) (bit1 false) (bit1 false)) ∧
      (U : M1) (bit1 true) (bit1 false) = -star ((U : M1) (bit1 false) (bit1 true)) ∧
      ((U : M1) (bit1 false) (bit1 false)).re ^ 2 +
        ((U : M1) (bit1 false) (bit1 false)).im ^ 2 +
        ((U : M1) (bit1 false) (bit1 true)).re ^ 2 +
        ((U : M1) (bit1 false) (bit1 true)).im ^ 2 = 1 := by
  set M : M1 := (U : M1)
  let adj : M1 := Matrix.of fun y x =>
    if y 0 then (if x 0 then M (bit1 false) (bit1 false) else -M (bit1 true) (bit1 false))
    else (if x 0 then -M (bit1 false) (bit1 true) else M (bit1 true) (bit1 true))
  have hdet := (det_fin1_bool M).symm.trans hU
  have hMadj : M * adj = 1 := by
    apply ext_fin1_bool <;>
      simp only [matrix_mul_apply_fin1, adj, Matrix.of_apply, Matrix.one_apply, fin1_eq_iff,
        bit1, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte]
    · linear_combination hdet
    · ring
    · ring
    · linear_combination hdet
  have hstar : star M = adj := by
    rw [← Matrix.one_mul adj, ← Matrix.mem_unitaryGroup_iff'.mp U.property, Matrix.mul_assoc,
      hMadj, Matrix.mul_one]
  have hd : M (bit1 true) (bit1 true) = star (M (bit1 false) (bit1 false)) := by
    simpa only [Matrix.star_apply, adj, Matrix.of_apply, bit1, Bool.false_eq_true, ↓reduceIte]
      using (congrFun (congrFun hstar (bit1 false)) (bit1 false)).symm
  have hc : M (bit1 true) (bit1 false) = -star (M (bit1 false) (bit1 true)) := by
    have h := congrFun (congrFun hstar (bit1 true)) (bit1 false)
    simp only [Matrix.star_apply, adj, Matrix.of_apply, bit1, Bool.false_eq_true, ↓reduceIte] at h
    linear_combination h
  refine ⟨hd, hc, ?_⟩
  rw [hd, hc] at hdet
  have hre := congrArg Complex.re hdet
  simp only [Complex.sub_re, Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.star_def,
    Complex.conj_re, Complex.conj_im, Complex.one_re] at hre
  linarith

private lemma exp_I_mul_real (x : ℝ) :
    Complex.exp (Complex.I * (x : ℂ)) = (Real.cos x : ℂ) + Complex.I * (Real.sin x : ℂ) := by
  rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  ring

private lemma exp_neg_I_mul_real (x : ℝ) :
    Complex.exp (-(Complex.I * (x : ℂ))) = (Real.cos x : ℂ) - Complex.I * (Real.sin x : ℂ) := by
  have h : -(Complex.I * (x : ℂ)) = Complex.I * ((-x : ℝ) : ℂ) := by
    push_cast
    ring
  rw [h, exp_I_mul_real, Real.cos_neg, Real.sin_neg]
  push_cast
  ring

private lemma exp_I_mul_div_two (x : ℝ) :
    Complex.exp (Complex.I * ((x : ℂ) / 2)) =
      (Real.cos (x / 2) : ℂ) + Complex.I * (Real.sin (x / 2) : ℂ) := by
  simpa [Complex.ofReal_div] using exp_I_mul_real (x / 2)

private lemma exp_neg_I_mul_div_two (x : ℝ) :
    Complex.exp (-(Complex.I * ((x : ℂ) / 2))) =
      (Real.cos (x / 2) : ℂ) - Complex.I * (Real.sin (x / 2) : ℂ) := by
  simpa [Complex.ofReal_div] using exp_neg_I_mul_real (x / 2)

private lemma norm_mul_exp_I_arg (z : ℂ) :
    (‖z‖ : ℂ) * Complex.exp (Complex.I * (z.arg : ℂ)) = z := by
  rw [mul_comm Complex.I]
  exact Complex.norm_mul_exp_arg_mul_I z

private lemma norm_mul_exp_neg_I_arg (z : ℂ) :
    (‖z‖ : ℂ) * Complex.exp (-(Complex.I * (z.arg : ℂ))) = star z := by
  have hstar : star (Complex.exp (Complex.I * (z.arg : ℂ))) =
      Complex.exp (-(Complex.I * (z.arg : ℂ))) := by
    rw [Complex.star_def, ← Complex.exp_conj]
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul]
  rw [← hstar, ← Complex.conj_ofReal, ← Complex.star_def, ← star_mul, mul_comm,
    norm_mul_exp_I_arg]

private lemma cos_eq_cos_sq_sub_sin_sq_half (φ : ℝ) :
    Real.cos φ = Real.cos (φ / 2) ^ 2 - Real.sin (φ / 2) ^ 2 := by
  have h := Real.cos_two_mul (φ / 2)
  rw [mul_div_cancel₀ φ two_ne_zero] at h
  linarith [Real.cos_sq_add_sin_sq (φ / 2)]

private lemma cos_half_eq_one_sub_two_sin_sq (θ : ℝ) :
    Real.cos (θ / 2) = 1 - 2 * Real.sin (θ / 4) ^ 2 := by
  have h := cos_eq_cos_sq_sub_sin_sq_half (θ / 2)
  rw [show θ / 2 / 2 = θ / 4 by ring] at h
  linarith [Real.cos_sq_add_sin_sq (θ / 4)]

private lemma sin_eq_two_sin_cos_half (φ : ℝ) :
    Real.sin φ = 2 * Real.sin (φ / 2) * Real.cos (φ / 2) := by
  simpa [mul_div_cancel₀ φ two_ne_zero] using Real.sin_two_mul (φ / 2)

private lemma ofReal_cos_sq_add_sin_sq (x : ℝ) :
    (Real.cos x : ℂ) ^ 2 + (Real.sin x : ℂ) ^ 2 = 1 := by
  exact_mod_cast Real.cos_sq_add_sin_sq x

private lemma ofReal_cos_half_sq (φ : ℝ) :
    (Real.cos φ : ℂ) = (Real.cos (φ / 2) : ℂ) ^ 2 - (Real.sin (φ / 2) : ℂ) ^ 2 := by
  exact_mod_cast cos_eq_cos_sq_sub_sin_sq_half φ

private lemma ofReal_sin_half_mul (φ : ℝ) :
    (Real.sin φ : ℂ) = 2 * (Real.sin (φ / 2) : ℂ) * (Real.cos (φ / 2) : ℂ) := by
  exact_mod_cast sin_eq_two_sin_cos_half φ

private lemma polar_coords (x y : ℝ) :
    ∃ θ : ℝ, Real.sqrt (x ^ 2 + y ^ 2) * Real.cos θ = x ∧
      Real.sqrt (x ^ 2 + y ^ 2) * Real.sin θ = y := by
  let w : ℂ := ⟨x, y⟩
  have h := norm_mul_exp_I_arg w
  rw [Complex.norm_def, Complex.normSq_apply, exp_I_mul_real] at h
  refine ⟨w.arg, ?_, ?_⟩
  · simpa only [w, sq, Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, sub_zero, zero_mul, add_zero] using
        congrArg Complex.re h
  · simpa only [w, sq, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, add_zero, zero_add,
      one_mul] using congrArg Complex.im h

/-! ### 1. Single-qubit Pauli and axis-angle rotation gates -/

/-- The single-qubit Pauli-`Y` register gate on `Fin 1 → Bool`, reindexing `Cslib.Quantum.pauliY`
along `Fin 1 → Bool ≃ Bool`. -/
noncomputable def pauliYGate : Gate 1 :=
  ⟨Cslib.Quantum.pauliY.submatrix (Equiv.funUnique (Fin 1) Bool) (Equiv.funUnique (Fin 1) Bool),
    Matrix.submatrix_equiv_mem_unitary.mpr pauliY_mem_unitaryGroup⟩

private lemma not_apply_bit (y x : Fin 1 → Bool) :
    (Gate.not : M1) y x = if y 0 = !x 0 then 1 else 0 := by
  rw [Gate.not_eq_submatrix_pauliX, Matrix.submatrix_apply, pauliX_apply]
  rfl

@[simp] theorem pauliYGate_apply (y x : Fin 1 → Bool) :
    (pauliYGate : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      if y 0 = x 0 then 0 else if y 0 then Complex.I else -Complex.I := by
  change Cslib.Quantum.pauliY (y 0) (x 0) = _
  rw [pauliY_apply]

/-- The Pauli linear combination `n · σ = n₀ X + n₁ Y + n₂ Z` on `Fin 1 → Bool`. -/
private noncomputable def pauliDot (n : Fin 3 → ℝ) :
    Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ :=
  (n 0 : ℂ) • (Gate.not : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) +
    (n 1 : ℂ) • (pauliYGate : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) +
    (n 2 : ℂ) • (Gate.pauliZ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)

private lemma pauliDot_apply (n : Fin 3 → ℝ) (y x : Fin 1 → Bool) :
    pauliDot n y x =
      if y 0 = x 0 then (if y 0 then -(n 2 : ℂ) else (n 2 : ℂ))
      else (n 0 : ℂ) + (if y 0 then Complex.I else -Complex.I) * (n 1 : ℂ) := by
  simp only [pauliDot, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, not_apply_bit,
    pauliYGate_apply, Gate.pauliZ_apply]
  cases y 0 <;> cases x 0 <;> simp only [Bool.false_eq_true, Bool.true_eq_false, Bool.not_false,
    Bool.not_true, ↓reduceIte, mul_zero, mul_one, zero_add, add_zero, mul_neg] <;> ring

private lemma pauliDot_isHermitian (n : Fin 3 → ℝ) : (pauliDot n).IsHermitian := by
  rw [Matrix.IsHermitian]
  apply ext_fin1_bool <;>
    simp only [Matrix.conjTranspose_apply, pauliDot_apply, bit1, Bool.false_eq_true,
      Bool.true_eq_false, ↓reduceIte, star_add, star_mul, star_neg, Complex.star_def,
      Complex.conj_ofReal, Complex.conj_I] <;>
    ring

private lemma pauliDot_mul_self (n : Fin 3 → ℝ) (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) :
    pauliDot n * pauliDot n = 1 := by
  have hnC : (n 0 : ℂ) ^ 2 + (n 1 : ℂ) ^ 2 + (n 2 : ℂ) ^ 2 = 1 := by exact_mod_cast hn
  apply ext_fin1_bool <;>
    simp only [matrix_mul_apply_fin1, pauliDot_apply, Matrix.one_apply, fin1_eq_iff, bit1,
      Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte]
  · linear_combination hnC - (n 1 : ℂ) ^ 2 * Complex.I_sq
  · ring
  · ring
  · linear_combination hnC - (n 1 : ℂ) ^ 2 * Complex.I_sq

private lemma pauli_lincomb_mul {P : M1} (hP2 : P * P = 1) (c₁ s₁ c₂ s₂ : ℂ) :
    (c₁ • (1 : M1) - (Complex.I * s₁) • P) * (c₂ • 1 - (Complex.I * s₂) • P) =
      (c₁ * c₂ - s₁ * s₂) • 1 - (Complex.I * (s₁ * c₂ + c₁ * s₂)) • P := by
  simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
    smul_smul, hP2]
  rw [show c₂ * c₁ = c₁ * c₂ by ring,
    show Complex.I * s₂ * (Complex.I * s₁) = -(s₁ * s₂) by
      linear_combination (s₁ * s₂) * Complex.I_sq,
    show c₂ * (Complex.I * s₁) = Complex.I * (s₁ * c₂) by ring,
    show Complex.I * s₂ * c₁ = Complex.I * (c₁ * s₂) by ring,
    mul_add, sub_smul, add_smul]
  module

private lemma star_pauli_lincomb {P : M1} (hP : star P = P) (c s : ℝ) :
    star ((c : ℂ) • (1 : M1) - (Complex.I * (s : ℂ)) • P) =
      (c : ℂ) • 1 - (Complex.I * ((-s : ℝ) : ℂ)) • P := by
  simp only [star_sub, star_smul, star_one, hP, star_mul, Complex.star_def, Complex.conj_ofReal,
    Complex.conj_I, Complex.ofReal_neg, neg_mul, mul_neg, mul_comm (s : ℂ)]

private theorem rotAxis_mem_unitaryGroup (n : Fin 3 → ℝ)
    (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) (θ : ℝ) :
    ((Real.cos (θ / 2) : ℂ) • (1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) -
        (Complex.I * (Real.sin (θ / 2) : ℂ)) • pauliDot n) ∈
      Matrix.unitaryGroup (Fin 1 → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_pauli_lincomb (pauliDot_isHermitian n),
    pauli_lincomb_mul (pauliDot_mul_self n hn)]
  simp only [Complex.ofReal_neg, mul_neg, neg_mul, sub_neg_eq_add, ← sq, ofReal_cos_sq_add_sin_sq,
    one_smul, mul_comm (Real.sin (θ / 2) : ℂ), add_neg_cancel, mul_zero, zero_smul, sub_zero]

/-- The single-qubit rotation `R_n(θ) = cos(θ/2) I - i sin(θ/2) (n · σ)` about a unit axis
`n ∈ S² ⊂ ℝ³`. -/
noncomputable def rotAxis (n : Fin 3 → ℝ) (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) (θ : ℝ) :
    Gate 1 :=
  ⟨(Real.cos (θ / 2) : ℂ) • (1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) -
      (Complex.I * (Real.sin (θ / 2) : ℂ)) • pauliDot n,
    rotAxis_mem_unitaryGroup n hn θ⟩

theorem rotAxis_coe (n : Fin 3 → ℝ) (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) (θ : ℝ) :
    (rotAxis n hn θ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) =
      (Real.cos (θ / 2) : ℂ) • (1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) -
        (Complex.I * (Real.sin (θ / 2) : ℂ)) •
          ((n 0 : ℂ) • (Gate.not : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) +
            (n 1 : ℂ) • (pauliYGate : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) +
            (n 2 : ℂ) • (Gate.pauliZ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)) := by
  rfl

@[simp] theorem rotAxis_apply (n : Fin 3 → ℝ) (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1)
    (θ : ℝ) (y x : Fin 1 → Bool) :
    (rotAxis n hn θ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      if y 0 = x 0 then
        (Real.cos (θ / 2) : ℂ) -
          Complex.I * (Real.sin (θ / 2) : ℂ) * (if y 0 then -(n 2 : ℂ) else (n 2 : ℂ))
      else
        -Complex.I * (Real.sin (θ / 2) : ℂ) *
          ((n 0 : ℂ) + (if y 0 then Complex.I else -Complex.I) * (n 1 : ℂ)) := by
  change ((Real.cos (θ / 2) : ℂ) • (1 : M1) -
      (Complex.I * (Real.sin (θ / 2) : ℂ)) • pauliDot n) y x = _
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, pauliDot_apply,
    fin1_eq_iff]
  cases y 0 <;> cases x 0 <;> simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
    mul_zero, mul_one, zero_sub] <;> ring

/-- Single-qubit rotation `R_x(θ) = exp(-i θ X / 2)` about the `X` axis. -/
noncomputable def rotX (θ : ℝ) : Gate 1 :=
  rotAxis ![1, 0, 0] (by norm_num) θ

/-- Single-qubit rotation `R_y(θ) = exp(-i θ Y / 2)` about the `Y` axis. -/
noncomputable def rotY (θ : ℝ) : Gate 1 :=
  rotAxis ![0, 1, 0] (by norm_num) θ

/-- Single-qubit rotation `R_z(θ) = exp(-i θ Z / 2)` about the `Z` axis. -/
noncomputable def rotZ (θ : ℝ) : Gate 1 :=
  rotAxis ![0, 0, 1] (by norm_num) θ

theorem rotX_eq_rotAxis (θ : ℝ) : rotX θ = rotAxis ![1, 0, 0] (by norm_num) θ := by rfl

theorem rotY_eq_rotAxis (θ : ℝ) : rotY θ = rotAxis ![0, 1, 0] (by norm_num) θ := by rfl

theorem rotZ_eq_rotAxis (θ : ℝ) : rotZ θ = rotAxis ![0, 0, 1] (by norm_num) θ := by rfl

@[simp] theorem rotX_apply (θ : ℝ) (y x : Fin 1 → Bool) :
    (rotX θ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      if y 0 = x 0 then (Real.cos (θ / 2) : ℂ) else -Complex.I * (Real.sin (θ / 2) : ℂ) := by
  rw [rotX, rotAxis_apply]
  cases y 0 <;> cases x 0 <;> simp

@[simp] theorem rotY_apply (θ : ℝ) (y x : Fin 1 → Bool) :
    (rotY θ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      if y 0 = x 0 then (Real.cos (θ / 2) : ℂ)
      else if y 0 then (Real.sin (θ / 2) : ℂ) else -(Real.sin (θ / 2) : ℂ) := by
  rw [rotY, rotAxis_apply]
  cases y 0 <;> cases x 0 <;>
    simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Complex.ofReal_zero, Complex.ofReal_one, mul_zero,
      mul_one, zero_add, sub_zero, neg_zero]
  · linear_combination (Real.sin (θ / 2) : ℂ) * Complex.I_sq
  · linear_combination -(Real.sin (θ / 2) : ℂ) * Complex.I_sq

@[simp] theorem rotZ_apply (θ : ℝ) (y x : Fin 1 → Bool) :
    (rotZ θ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      if y 0 = x 0 then
        if y 0 then Complex.exp (Complex.I * (θ / 2)) else Complex.exp (-(Complex.I * (θ / 2)))
      else 0 := by
  rw [rotZ, rotAxis_apply]
  cases y 0 <;> cases x 0 <;> simp [exp_I_mul_div_two, exp_neg_I_mul_div_two]

@[simp] theorem rotAxis_zero (n : Fin 3 → ℝ) (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) :
    rotAxis n hn 0 = 1 := by
  apply Subtype.ext
  change (rotAxis n hn 0 : M1) = 1
  rw [rotAxis_coe]
  simp

theorem rotAxis_add (n : Fin 3 → ℝ) (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) (θ₁ θ₂ : ℝ) :
    rotAxis n hn (θ₁ + θ₂) = rotAxis n hn θ₁ * rotAxis n hn θ₂ := by
  apply Subtype.ext
  rw [Submonoid.coe_mul]
  change (Real.cos ((θ₁ + θ₂) / 2) : ℂ) • (1 : M1) -
      (Complex.I * (Real.sin ((θ₁ + θ₂) / 2) : ℂ)) • pauliDot n =
    ((Real.cos (θ₁ / 2) : ℂ) • 1 - (Complex.I * (Real.sin (θ₁ / 2) : ℂ)) • pauliDot n) *
      ((Real.cos (θ₂ / 2) : ℂ) • 1 - (Complex.I * (Real.sin (θ₂ / 2) : ℂ)) • pauliDot n)
  rw [pauli_lincomb_mul (pauliDot_mul_self n hn), add_div, Real.cos_add, Real.sin_add]
  push_cast
  rfl

@[simp] theorem star_rotAxis (n : Fin 3 → ℝ) (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) (θ : ℝ) :
    star (rotAxis n hn θ) = rotAxis n hn (-θ) := by
  apply Subtype.ext
  rw [Unitary.coe_star]
  change star ((Real.cos (θ / 2) : ℂ) • (1 : M1) -
      (Complex.I * (Real.sin (θ / 2) : ℂ)) • pauliDot n) =
    (Real.cos (-θ / 2) : ℂ) • 1 - (Complex.I * (Real.sin (-θ / 2) : ℂ)) • pauliDot n
  rw [star_pauli_lincomb (pauliDot_isHermitian n), neg_div, Real.cos_neg, Real.sin_neg]

theorem rotAxis_neg (n : Fin 3 → ℝ) (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) (θ : ℝ) :
    rotAxis n hn (-θ) = (rotAxis n hn θ)⁻¹ := by
  rw [← star_rotAxis, gate_star_eq_inv]

theorem det_rotAxis (n : Fin 3 → ℝ) (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) (θ : ℝ) :
    Matrix.det (rotAxis n hn θ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) = 1 := by
  rw [det_fin1_bool]
  simp only [rotAxis_apply, bit1, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte]
  have hnC : (n 0 : ℂ) ^ 2 + (n 1 : ℂ) ^ 2 + (n 2 : ℂ) ^ 2 = 1 := by exact_mod_cast hn
  linear_combination ofReal_cos_sq_add_sin_sq (θ / 2) + (Real.sin (θ / 2) : ℂ) ^ 2 * hnC -
    (Real.sin (θ / 2) : ℂ) ^ 2 * ((n 2 : ℂ) ^ 2 + (n 0 : ℂ) ^ 2) * Complex.I_sq +
    (Real.sin (θ / 2) : ℂ) ^ 2 * (n 1 : ℂ) ^ 2 * (Complex.I ^ 2 - 1) * Complex.I_sq

private lemma conj_rotAxis_of_conj_pauliDot {V : Gate 1} {a b : Fin 3 → ℝ}
    (ha : a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 = 1) (hb : b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2 = 1)
    (hconj : (V : M1) * pauliDot a * star (V : M1) = pauliDot b) (θ : ℝ) :
    V * rotAxis a ha θ * star V = rotAxis b hb θ := by
  apply Subtype.ext
  rw [Submonoid.coe_mul, Submonoid.coe_mul, Unitary.coe_star]
  change (V : M1) * ((Real.cos (θ / 2) : ℂ) • (1 : M1) -
      (Complex.I * (Real.sin (θ / 2) : ℂ)) • pauliDot a) * star (V : M1) =
    (Real.cos (θ / 2) : ℂ) • 1 - (Complex.I * (Real.sin (θ / 2) : ℂ)) • pauliDot b
  simp only [mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    Matrix.mem_unitaryGroup_iff.mp V.property, hconj]

private lemma pauliDot_conj_rotZ (φ : ℝ) (v : Fin 3 → ℝ) :
    (rotZ φ : M1) * pauliDot v * star (rotZ φ : M1) =
      pauliDot ![v 0 * Real.cos φ - v 1 * Real.sin φ,
        v 0 * Real.sin φ + v 1 * Real.cos φ, v 2] := by
  rw [rotZ_eq_rotAxis]
  apply ext_fin1_bool <;>
    simp only [matrix_mul_apply_fin1, Matrix.star_apply, pauliDot_apply, rotAxis_apply, bit1,
      Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, mul_zero, zero_mul, add_zero, zero_add, mul_one,
      star_sub, star_mul, star_neg, Complex.star_def, map_zero, map_one, Complex.conj_ofReal,
      Complex.conj_I, Complex.ofReal_zero, Complex.ofReal_one, Complex.ofReal_sub,
      Complex.ofReal_add, Complex.ofReal_mul, ofReal_cos_half_sq φ, ofReal_sin_half_mul φ]
  · linear_combination (v 2 : ℂ) * ofReal_cos_sq_add_sin_sq (φ / 2) -
      (v 2 : ℂ) * (Real.sin (φ / 2) : ℂ) ^ 2 * Complex.I_sq
  · linear_combination ((v 0 : ℂ) * (Real.sin (φ / 2) : ℂ) ^ 2 -
      Complex.I * (v 1 : ℂ) * (Real.sin (φ / 2) : ℂ) ^ 2 +
      2 * (v 1 : ℂ) * (Real.sin (φ / 2) : ℂ) * (Real.cos (φ / 2) : ℂ)) * Complex.I_sq
  · linear_combination ((v 0 : ℂ) * (Real.sin (φ / 2) : ℂ) ^ 2 +
      Complex.I * (v 1 : ℂ) * (Real.sin (φ / 2) : ℂ) ^ 2 +
      2 * (v 1 : ℂ) * (Real.sin (φ / 2) : ℂ) * (Real.cos (φ / 2) : ℂ)) * Complex.I_sq
  · linear_combination -(v 2 : ℂ) * ofReal_cos_sq_add_sin_sq (φ / 2) +
      (v 2 : ℂ) * (Real.sin (φ / 2) : ℂ) ^ 2 * Complex.I_sq

private lemma pauliDot_conj_rotY (φ : ℝ) (v : Fin 3 → ℝ) :
    (rotY φ : M1) * pauliDot v * star (rotY φ : M1) =
      pauliDot ![v 0 * Real.cos φ + v 2 * Real.sin φ,
        v 1, -v 0 * Real.sin φ + v 2 * Real.cos φ] := by
  apply ext_fin1_bool <;>
    simp only [matrix_mul_apply_fin1, Matrix.star_apply, pauliDot_apply, rotY_apply, bit1,
      Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, star_neg, Complex.star_def, Complex.conj_ofReal,
      Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_neg, ofReal_cos_half_sq φ,
      ofReal_sin_half_mul φ]
  · ring
  · linear_combination -Complex.I * (v 1 : ℂ) * ofReal_cos_sq_add_sin_sq (φ / 2)
  · linear_combination Complex.I * (v 1 : ℂ) * ofReal_cos_sq_add_sin_sq (φ / 2)
  · ring

/-! ### 2. Exact Clifford+T rotation bridges -/

private lemma diag_eq_globalPhase_rotZ {M : M1} (φ : ℝ)
    (hff : M (bit1 false) (bit1 false) = 1) (hft : M (bit1 false) (bit1 true) = 0)
    (htf : M (bit1 true) (bit1 false) = 0)
    (htt : M (bit1 true) (bit1 true) = Complex.exp (Complex.I * ((2 * φ : ℝ) : ℂ))) :
    M = Complex.exp (Complex.I * (φ : ℂ)) • (rotZ (2 * φ) : M1) := by
  apply ext_fin1_bool <;>
    simp only [hff, hft, htf, htt, Matrix.smul_apply, smul_eq_mul, rotZ_apply, bit1,
      Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, mul_zero, ← Complex.exp_add]
  · rw [show Complex.I * (φ : ℂ) + -(Complex.I * (((2 * φ : ℝ) : ℂ) / 2)) = 0 by
      push_cast
      ring, Complex.exp_zero]
  · congr 1
    push_cast
    ring

/-- `Gate.phaseT` equals `R_z(π / 4)` up to the global phase `exp(i π / 8)`. -/
theorem phaseT_eq_globalPhase_rotZ :
    (Gate.phaseT : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) =
      Complex.exp (Complex.I * (Real.pi / 8)) •
        (rotZ (Real.pi / 4) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) := by
  simpa only [show 2 * (Real.pi / 8) = Real.pi / 4 by ring, Complex.ofReal_div,
    Complex.ofReal_ofNat] using diag_eq_globalPhase_rotZ (Real.pi / 8)
      (by simp [Gate.phaseT_apply, bit1]) (by simp [bit1]) (by simp [bit1])
      (by simp [Gate.phaseT_apply, bit1, show 2 * (Real.pi / 8) = Real.pi / 4 by ring])

/-- `Gate.phaseS` equals `R_z(π / 2)` up to the global phase `exp(i π / 4)`. -/
theorem phaseS_eq_globalPhase_rotZ :
    (Gate.phaseS : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) =
      Complex.exp (Complex.I * (Real.pi / 4)) •
        (rotZ (Real.pi / 2) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) := by
  simpa only [show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Complex.ofReal_div,
    Complex.ofReal_ofNat] using diag_eq_globalPhase_rotZ (Real.pi / 4)
      (by simp [Gate.phaseS_apply, bit1]) (by simp [Gate.phaseS_apply, bit1])
      (by simp [Gate.phaseS_apply, bit1])
      (by
        rw [show 2 * (Real.pi / 4) = Real.pi / 2 by ring, exp_I_mul_real]
        simp [Gate.phaseS_apply, bit1])

/-- `H R_z(θ) H = R_x(θ)`. -/
theorem hadamard_conj_rotZ (θ : ℝ) :
    Gate.hadamard * rotZ θ * Gate.hadamard = rotX θ := by
  have h2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 / 2 := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  apply Subtype.ext
  rw [Submonoid.coe_mul, Submonoid.coe_mul]
  apply ext_fin1_bool <;>
    simp only [matrix_mul_apply_fin1, Gate.hadamard_apply, rotZ_apply, rotX_apply, bit1,
      Bool.false_eq_true, Bool.true_eq_false, Bool.and_self, Bool.and_false, Bool.false_and,
      ↓reduceIte, mul_zero, add_zero, zero_add, exp_I_mul_div_two, exp_neg_I_mul_div_two]
  · linear_combination 2 * (Real.cos (θ / 2) : ℂ) * h2
  · linear_combination -2 * Complex.I * (Real.sin (θ / 2) : ℂ) * h2
  · linear_combination -2 * Complex.I * (Real.sin (θ / 2) : ℂ) * h2
  · linear_combination 2 * (Real.cos (θ / 2) : ℂ) * h2

/-- Conjugating `R_n(θ)` by `S = diag(1, i)` rotates the axis by 90 degrees about `Z`:
`S R_(n₀, n₁, n₂)(θ) S† = R_(-n₁, n₀, n₂)(θ)`. -/
theorem phaseS_conj_rotAxis (n : Fin 3 → ℝ) (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) (θ : ℝ) :
    Gate.phaseS * rotAxis n hn θ * star Gate.phaseS =
      rotAxis ![-(n 1), n 0, n 2] (by
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        linarith) θ := by
  refine conj_rotAxis_of_conj_pauliDot hn _ ?_ θ
  have hphase : star (Complex.exp (Complex.I * ((Real.pi : ℂ) / 4))) *
      Complex.exp (Complex.I * ((Real.pi : ℂ) / 4)) = 1 := by
    rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
    simp [map_ofNat]
  rw [phaseS_eq_globalPhase_rotZ, star_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
    smul_smul, hphase, one_smul, pauliDot_conj_rotZ]
  congr 1
  funext i
  fin_cases i <;> simp [Real.cos_pi_div_two, Real.sin_pi_div_two]

/-- `S R_x(θ) S† = R_y(θ)`. -/
theorem phaseS_conj_rotX (θ : ℝ) :
    Gate.phaseS * rotX θ * star Gate.phaseS = rotY θ := by
  rw [rotX_eq_rotAxis, phaseS_conj_rotAxis, rotY_eq_rotAxis]
  congr 1
  funext i
  fin_cases i <;> simp

/-- `X · R_y(-θ) · X = R_y(θ)` (after `[NielsenChuang2010]`). -/
theorem not_mul_rotY_neg_mul_not (θ : ℝ) :
    Gate.not * rotY (-θ) * Gate.not = rotY θ := by
  apply Subtype.ext
  rw [Submonoid.coe_mul, Submonoid.coe_mul]
  apply ext_fin1_bool <;>
    simp [matrix_mul_apply_fin1, not_apply_bit, rotY_apply, bit1, neg_div]

/-- `S† = S Z` (so `S†` is a length-2 product in Clifford+T). -/
theorem star_phaseS_eq :
    star Gate.phaseS = Gate.phaseS * Gate.pauliZ := by
  apply Subtype.ext
  rw [Submonoid.coe_mul, Unitary.coe_star]
  apply ext_fin1_bool <;>
    simp [matrix_mul_apply_fin1, Matrix.star_apply, Gate.phaseS_apply, bit1]

/-! ### 3. `SU(2)` Euler decompositions and axis-angle conjugation -/

/-- Every single-qubit gate `U : Gate 1` factors as a global phase times an `SU(2)` gate
(`det V = 1`). -/
theorem su2_factor_globalPhase (U : Gate 1) :
    ∃ φ : ℝ, ∃ V : Gate 1,
      Matrix.det (V : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) = 1 ∧
        (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) =
          Complex.exp (Complex.I * φ) • (V : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) := by
  set w : ℂ := Matrix.det (U : M1)
  set φ : ℝ := w.arg / 2
  have hphase_mul : Complex.exp (-(Complex.I * (φ : ℂ))) *
      star (Complex.exp (-(Complex.I * (φ : ℂ)))) = 1 := by
    rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
    simp
  refine ⟨φ, ⟨Complex.exp (-(Complex.I * (φ : ℂ))) • (U : M1), by
      rw [Matrix.mem_unitaryGroup_iff, star_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        hphase_mul, one_smul]
      exact Matrix.mem_unitaryGroup_iff.mp U.property⟩, ?_, ?_⟩
  · change Matrix.det (Complex.exp (-(Complex.I * (φ : ℂ))) • (U : M1)) = 1
    rw [Matrix.det_smul, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, pow_one]
    have hw : w = Complex.exp (Complex.I * (w.arg : ℂ)) := by
      have h := norm_mul_exp_I_arg w
      rw [norm_det_gate U, Complex.ofReal_one, one_mul] at h
      exact h.symm
    change Complex.exp (-(Complex.I * (φ : ℂ))) ^ 2 * w = 1
    rw [hw, sq, ← Complex.exp_add, ← Complex.exp_add,
      show -(Complex.I * (φ : ℂ)) + -(Complex.I * (φ : ℂ)) + Complex.I * (w.arg : ℂ) = 0 by
        simp only [φ, Complex.ofReal_div, Complex.ofReal_ofNat]
        ring,
      Complex.exp_zero]
  · change (U : M1) =
      Complex.exp (Complex.I * (φ : ℂ)) • (Complex.exp (-(Complex.I * (φ : ℂ))) • (U : M1))
    rw [smul_smul, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_smul]

/-- Exact `Z–Y–Z` Euler decomposition for any `U ∈ SU(2)` (`det U = 1`). -/
theorem su2_euler_zyz_of_det_one {U : Gate 1}
    (hU : Matrix.det (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) = 1) :
    ∃ α β γ : ℝ, U = rotZ α * rotY β * rotZ γ := by
  set a := (U : M1) (bit1 false) (bit1 false)
  set b := (U : M1) (bit1 false) (bit1 true)
  obtain ⟨hd, hc, hnorm⟩ := su2_entries hU
  have hnorm_ab : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.normSq_apply]
    linarith
  set β : ℝ := 2 * Real.arccos ‖a‖
  set α : ℝ := -(a.arg + (-b).arg)
  set γ : ℝ := -(a.arg - (-b).arg)
  have hcosβ : Real.cos (β / 2) = ‖a‖ := by
    rw [mul_div_cancel_left₀ _ two_ne_zero, Real.cos_arccos (by linarith [norm_nonneg a])
      (by nlinarith [norm_nonneg a, norm_nonneg b])]
  have hsinβ : Real.sin (β / 2) = ‖b‖ := by
    rw [mul_div_cancel_left₀ _ two_ne_zero, Real.sin_arccos,
      show 1 - ‖a‖ ^ 2 = ‖b‖ ^ 2 by linarith, Real.sqrt_sq (norm_nonneg b)]
  have hexp_mul (c u v : ℂ) : Complex.exp u * c * Complex.exp v = c * Complex.exp (u + v) := by
    rw [mul_right_comm, mul_comm _ c, ← Complex.exp_add]
  refine ⟨α, β, γ, Subtype.ext ?_⟩
  rw [Submonoid.coe_mul, Submonoid.coe_mul]
  apply ext_fin1_bool <;>
    simp only [matrix_mul_apply_fin1, rotZ_apply, rotY_apply, bit1, Bool.false_eq_true,
      Bool.true_eq_false, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, hcosβ, hsinβ, hc, hd,
      hexp_mul, α, γ, Complex.ofReal_neg, Complex.ofReal_add, Complex.ofReal_sub]
  · exact (norm_mul_exp_I_arg a).symm.trans (congrArg ((‖a‖ : ℂ) * Complex.exp ·) (by ring))
  · rw [neg_mul, ← norm_neg b]
    exact (neg_neg b).symm.trans
      (congrArg (- ·) ((norm_mul_exp_I_arg (-b)).symm.trans
        (congrArg ((‖-b‖ : ℂ) * Complex.exp ·) (by ring))))
  · rw [← star_neg, ← norm_neg b]
    exact (norm_mul_exp_neg_I_arg (-b)).symm.trans
      (congrArg ((‖-b‖ : ℂ) * Complex.exp ·) (by ring))
  · exact (norm_mul_exp_neg_I_arg a).symm.trans (congrArg ((‖a‖ : ℂ) * Complex.exp ·) (by ring))

/-- **`Z–Y–Z` Euler decomposition of `U(2)`** ([Nielsen & Chuang][NielsenChuang2010],
Section 4.2, Theorem 4.1): every single-qubit gate `U : Gate 1` factors as
`e^{i φ} R_z(α) R_y(β) R_z(γ)`. -/
theorem su2_euler_zyz (U : Gate 1) :
    ∃ φ α β γ : ℝ,
      (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) =
        Complex.exp (Complex.I * φ) •
          ((rotZ α * rotY β * rotZ γ : Gate 1) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) := by
  obtain ⟨φ, V, hV, hUV⟩ := su2_factor_globalPhase U
  obtain ⟨α, β, γ, rfl⟩ := su2_euler_zyz_of_det_one hV
  exact ⟨φ, α, β, γ, hUV⟩

/-- Every `U ∈ SU(2)` is an axis-angle rotation `rotAxis n hn θ` with `θ ∈ [0, 2π]`. -/
theorem su2_eq_rotAxis_Icc {U : Gate 1}
    (hU : Matrix.det (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) = 1) :
    ∃ (n : Fin 3 → ℝ) (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) (θ : ℝ),
      0 ≤ θ ∧ θ ≤ 2 * Real.pi ∧ U = rotAxis n hn θ := by
  set a := (U : M1) (bit1 false) (bit1 false)
  set b := (U : M1) (bit1 false) (bit1 true)
  obtain ⟨hd, hc, hnorm⟩ := su2_entries hU
  set θ : ℝ := 2 * Real.arccos a.re
  have hθ0 : 0 ≤ θ := by linarith [Real.arccos_nonneg a.re]
  have hθpi : θ ≤ 2 * Real.pi := by linarith [Real.arccos_le_pi a.re]
  have hcos : Real.cos (θ / 2) = a.re := by
    rw [mul_div_cancel_left₀ _ two_ne_zero, Real.cos_arccos
      (by nlinarith [sq_nonneg a.im, sq_nonneg b.re, sq_nonneg b.im])
      (by nlinarith [sq_nonneg a.im, sq_nonneg b.re, sq_nonneg b.im])]
  have hsin_sq : Real.sin (θ / 2) ^ 2 = a.im ^ 2 + b.re ^ 2 + b.im ^ 2 := by
    have hcos_sq : Real.cos (θ / 2) ^ 2 = a.re ^ 2 := by rw [hcos]
    linarith [Real.cos_sq_add_sin_sq (θ / 2), hcos_sq, hnorm]
  by_cases hs : Real.sin (θ / 2) = 0
  · refine ⟨![0, 0, 1], by norm_num, θ, hθ0, hθpi, Subtype.ext ?_⟩
    rw [rotAxis_coe, hs, Complex.ofReal_zero, mul_zero, zero_smul, sub_zero, hcos]
    apply ext_fin1_bool <;>
      simp only [hc, hd, Matrix.smul_apply, Matrix.one_apply, fin1_eq_iff, smul_eq_mul, bit1,
        Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, mul_one, mul_zero] <;>
      apply Complex.ext <;>
      simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re, Complex.zero_im,
        Complex.neg_re, Complex.neg_im, Complex.star_def, Complex.conj_re, Complex.conj_im] <;>
      nlinarith [hs, hsin_sq]
  · set s := Real.sin (θ / 2)
    set n : Fin 3 → ℝ := ![-b.im / s, -b.re / s, -a.im / s]
    have hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1 := by
      simp only [n, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      field_simp [hs]
      linarith [hsin_sq]
    refine ⟨n, hn, θ, hθ0, hθpi, Subtype.ext ?_⟩
    apply ext_fin1_bool <;>
      simp only [hc, hd, rotAxis_apply, bit1, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
        hcos, n, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
      apply Complex.ext <;>
      simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
        show Real.sin (θ / 2) = s from rfl, mul_zero, zero_mul, add_zero, zero_add, sub_zero,
        one_mul, neg_zero, mul_neg, neg_mul, neg_div, mul_div_cancel₀ _ hs] <;>
      ring

/-! #### Conjugation action of `rotZ` and `rotY` on Pauli vectors -/

/-- Conjugating `R_v(θ)` by `R_z(φ)` rotates the axis by angle `φ` about `Z`. -/
theorem rotZ_conj_rotAxis (φ : ℝ) (v : Fin 3 → ℝ)
    (hv : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1) (θ : ℝ) :
    rotZ φ * rotAxis v hv θ * star (rotZ φ) =
      rotAxis ![v 0 * Real.cos φ - v 1 * Real.sin φ,
        v 0 * Real.sin φ + v 1 * Real.cos φ, v 2] (by
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          linear_combination (v 0 ^ 2 + v 1 ^ 2) * Real.cos_sq_add_sin_sq φ + hv) θ :=
  conj_rotAxis_of_conj_pauliDot hv _ (pauliDot_conj_rotZ φ v) θ

private lemma exists_su2_conj_pauliDot {n m : Fin 3 → ℝ}
    (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1)
    (hm : m 0 ^ 2 + m 1 ^ 2 + m 2 ^ 2 = 1)
    (horth : n 0 * m 0 + n 1 * m 1 + n 2 * m 2 = 0) :
    ∃ V : Gate 1,
      Matrix.det (V : M1) = 1 ∧
        (V : M1) * pauliDot ![0, 0, 1] * star (V : M1) = pauliDot n ∧
        (V : M1) * pauliDot ![0, 1, 0] * star (V : M1) = pauliDot m := by
  set β : ℝ := Real.arccos (n 2)
  have hcosβ : Real.cos β = n 2 := Real.cos_arccos
    (by nlinarith [sq_nonneg (n 0), sq_nonneg (n 1)])
    (by nlinarith [sq_nonneg (n 0), sq_nonneg (n 1)])
  have hsinβ : Real.sin β = Real.sqrt (n 0 ^ 2 + n 1 ^ 2) := by
    rw [Real.sin_arccos, show 1 - n 2 ^ 2 = n 0 ^ 2 + n 1 ^ 2 by linarith]
  obtain ⟨α, hα_cos, hα_sin⟩ := polar_coords (n 0) (n 1)
  rw [← hsinβ] at hα_cos hα_sin
  set p₀ : ℝ := m 0 * Real.cos α + m 1 * Real.sin α
  set p : Fin 3 → ℝ := ![p₀, -m 0 * Real.sin α + m 1 * Real.cos α, m 2]
  set u : Fin 3 → ℝ :=
    ![p₀ * Real.cos β - m 2 * Real.sin β, p 1, p₀ * Real.sin β + m 2 * Real.cos β]
  have hu₂ : u 2 = 0 := by
    simp only [u, p₀, Matrix.cons_val]
    linear_combination m 0 * hα_cos + m 1 * hα_sin + m 2 * hcosβ + horth
  have hu_norm : u 0 ^ 2 + u 1 ^ 2 = 1 := by
    simp only [u, p, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hu₂ ⊢
    have hp : p₀ ^ 2 + (-m 0 * Real.sin α + m 1 * Real.cos α) ^ 2 + m 2 ^ 2 = 1 := by
      linear_combination (m 0 ^ 2 + m 1 ^ 2) * Real.cos_sq_add_sin_sq α + hm
    linear_combination (p₀ ^ 2 + m 2 ^ 2) * Real.cos_sq_add_sin_sq β + hp -
      (p₀ * Real.sin β + m 2 * Real.cos β) * hu₂
  obtain ⟨γ, hγ_cos, hγ_sin⟩ := polar_coords (u 1) (-u 0)
  rw [show Real.sqrt (u 1 ^ 2 + (-u 0) ^ 2) = 1 by rw [show u 1 ^ 2 + (-u 0) ^ 2 = 1 by linarith,
    Real.sqrt_one], one_mul] at hγ_cos hγ_sin
  refine ⟨rotZ α * rotY β * rotZ γ, by simp [rotZ_eq_rotAxis, rotY_eq_rotAxis, det_rotAxis], ?_, ?_⟩
  · rw [conj_pauli_mul, conj_pauli_mul, pauliDot_conj_rotZ, pauliDot_conj_rotY, pauliDot_conj_rotZ]
    congr 1
    funext i
    fin_cases i <;> simp [hα_cos, hα_sin, hcosβ]
  · have hγ : (rotZ γ : M1) * pauliDot ![0, 1, 0] * star (rotZ γ : M1) = pauliDot u := by
      rw [pauliDot_conj_rotZ]
      congr 1
      funext i
      fin_cases i <;> simp [hγ_cos, hγ_sin, hu₂]
    have hβ : (rotY β : M1) * pauliDot u * star (rotY β : M1) = pauliDot p := by
      refine conj_pauli_of_star ?_
      rw [show star (rotY β) = rotY (-β) from star_rotAxis _ _ _, pauliDot_conj_rotY]
      congr 1
      funext i
      fin_cases i <;> simp [u, p, Real.cos_neg, Real.sin_neg, sub_eq_add_neg]
    have hα : (rotZ α : M1) * pauliDot p * star (rotZ α : M1) = pauliDot m := by
      refine conj_pauli_of_star ?_
      rw [show star (rotZ α) = rotZ (-α) from star_rotAxis _ _ _, pauliDot_conj_rotZ]
      congr 1
      funext i
      fin_cases i <;> simp [p, p₀, Real.cos_neg, Real.sin_neg]
    rw [conj_pauli_mul, conj_pauli_mul, hγ, hβ, hα]

/-- **Axis-frame conjugation in `SU(2)`:** for any orthonormal pair `(n, m)` in `ℝ³`, there exists
`V ∈ SU(2)` conjugating `R_z(θ) ↦ R_n(θ)` and `R_y(θ) ↦ R_m(θ)` simultaneously for all `θ`. -/
theorem su2_exists_conj_axes {n m : Fin 3 → ℝ}
    (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1)
    (hm : m 0 ^ 2 + m 1 ^ 2 + m 2 ^ 2 = 1)
    (horth : n 0 * m 0 + n 1 * m 1 + n 2 * m 2 = 0) :
    ∃ V : Gate 1,
      Matrix.det (V : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) = 1 ∧
        (∀ θ : ℝ, V * rotZ θ * star V = rotAxis n hn θ) ∧
        (∀ θ : ℝ, V * rotY θ * star V = rotAxis m hm θ) := by
  obtain ⟨V, hdetV, hVZ, hVY⟩ := exists_su2_conj_pauliDot hn hm horth
  exact ⟨V, hdetV,
    fun θ => by
      rw [rotZ_eq_rotAxis]
      exact conj_rotAxis_of_conj_pauliDot (by norm_num) hn hVZ θ,
    fun θ => by
      rw [rotY_eq_rotAxis]
      exact conj_rotAxis_of_conj_pauliDot (by norm_num) hm hVY θ⟩

/-- **Orthogonal-axis Euler decomposition in `SU(2)`:** for any orthonormal pair `(n, m)` in `ℝ³`
and any `U ∈ SU(2)`, there exist `α, β, γ ∈ ℝ` with `U = R_n(α) R_m(β) R_n(γ)`. -/
theorem su2_euler_orthAxes {n m : Fin 3 → ℝ}
    (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1)
    (hm : m 0 ^ 2 + m 1 ^ 2 + m 2 ^ 2 = 1)
    (horth : n 0 * m 0 + n 1 * m 1 + n 2 * m 2 = 0)
    {U : Gate 1} (hU : Matrix.det (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) = 1) :
    ∃ α β γ : ℝ, U = rotAxis n hn α * rotAxis m hm β * rotAxis n hn γ := by
  obtain ⟨V, hdetV, hVZ, hVY⟩ := su2_exists_conj_axes hn hm horth
  obtain ⟨α, β, γ, hU'⟩ := su2_euler_zyz_of_det_one (U := star V * U * V) (by simp [hdetV, hU])
  refine ⟨α, β, γ, ?_⟩
  rw [← conj_star_conj V U, hU', conj_mul_gate, conj_mul_gate, hVZ α, hVY β, hVZ γ]

/-- **Five-factor axis decomposition in `SU(2)`:** for any two unit axes `n₁, n₂` in `ℝ³` with
`(n₁ · n₂)² ≤ 1 / 2` and any `U ∈ SU(2)`, there exist `t, α, β, γ ∈ ℝ` such that
`U = R_{n₁}(α) R_{n₂}(t) R_{n₁}(β) R_{n₂}(-t) R_{n₁}(γ)`. -/
theorem su2_five_factor_axes {n₁ n₂ : Fin 3 → ℝ}
    (hn₁ : n₁ 0 ^ 2 + n₁ 1 ^ 2 + n₁ 2 ^ 2 = 1)
    (hn₂ : n₂ 0 ^ 2 + n₂ 1 ^ 2 + n₂ 2 ^ 2 = 1)
    (hdot : (n₁ 0 * n₂ 0 + n₁ 1 * n₂ 1 + n₁ 2 * n₂ 2) ^ 2 ≤ 1 / 2)
    {U : Gate 1} (hU : Matrix.det (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) = 1) :
    ∃ t α β γ : ℝ,
      U = rotAxis n₁ hn₁ α * rotAxis n₂ hn₂ t * rotAxis n₁ hn₁ β *
        rotAxis n₂ hn₂ (-t) * rotAxis n₁ hn₁ γ := by
  set a : ℝ := n₁ 0 * n₂ 0 + n₁ 1 * n₂ 1 + n₁ 2 * n₂ 2
  set b : ℝ := Real.sqrt (1 - a ^ 2)
  have hb_pos : 0 < b := Real.sqrt_pos.mpr (by linarith)
  have hab : a ^ 2 + b ^ 2 = 1 := by linarith [Real.sq_sqrt (show (0 : ℝ) ≤ 1 - a ^ 2 by linarith)]
  let m₂ : Fin 3 → ℝ := fun i => (n₁ i - a * n₂ i) / b
  have hm₂_unit : m₂ 0 ^ 2 + m₂ 1 ^ 2 + m₂ 2 ^ 2 = 1 := by
    dsimp only [m₂]
    field_simp [hb_pos.ne']
    linear_combination hn₁ + a ^ 2 * hn₂ - hab
  have hm₂_orth : n₂ 0 * m₂ 0 + n₂ 1 * m₂ 1 + n₂ 2 * m₂ 2 = 0 := by
    dsimp only [m₂]
    field_simp [hb_pos.ne']
    linear_combination -a * hn₂
  obtain ⟨S, hdetS, hSZ_p, hSY_p⟩ := exists_su2_conj_pauliDot hn₂ hm₂_unit hm₂_orth
  have hSZ : ∀ θ, S * rotZ θ * star S = rotAxis n₂ hn₂ θ := fun θ =>
    rotZ_eq_rotAxis θ ▸ conj_rotAxis_of_conj_pauliDot (by norm_num) hn₂ hSZ_p θ
  set t : ℝ := Real.arccos (-(a ^ 2) / b ^ 2)
  have hcost : Real.cos t = -(a ^ 2) / b ^ 2 := Real.cos_arccos
    ((le_div_iff₀ (sq_pos_of_pos hb_pos)).mpr (by linarith))
    ((div_le_iff₀ (sq_pos_of_pos hb_pos)).mpr (by nlinarith [sq_nonneg a, sq_nonneg b]))
  let u₁ : Fin 3 → ℝ := ![0, b, a]
  let u₃ : Fin 3 → ℝ := ![-(b * Real.sin t), b * Real.cos t, a]
  have hu₁ : u₁ 0 ^ 2 + u₁ 1 ^ 2 + u₁ 2 ^ 2 = 1 := by
    simp only [u₁, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linarith
  have hu₃ : u₃ 0 ^ 2 + u₃ 1 ^ 2 + u₃ 2 ^ 2 = 1 := by
    simp only [u₃, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination b ^ 2 * Real.cos_sq_add_sin_sq t + hab
  have hu₁₃_orth : u₁ 0 * u₃ 0 + u₁ 1 * u₃ 1 + u₁ 2 * u₃ 2 = 0 := by
    simp only [u₁, u₃, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hcost]
    field_simp [hb_pos.ne']
    ring
  have hSu₁ : ∀ θ, S * rotAxis u₁ hu₁ θ * star S = rotAxis n₁ hn₁ θ :=
    conj_rotAxis_of_conj_pauliDot hu₁ hn₁ <| by
      have hu₁_p : pauliDot u₁ = (a : ℂ) • pauliDot ![0, 0, 1] + (b : ℂ) • pauliDot ![0, 1, 0] := by
        simp [pauliDot, u₁, add_comm]
      have hlin (i : Fin 3) : (a : ℂ) * (n₂ i : ℂ) + (b : ℂ) * (m₂ i : ℂ) = (n₁ i : ℂ) := by
        exact_mod_cast (by simp only [m₂, mul_div_cancel₀ _ hb_pos.ne', add_sub_cancel] :
          a * n₂ i + b * m₂ i = n₁ i)
      rw [hu₁_p, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.smul_mul, hSZ_p, hSY_p]
      simp only [pauliDot, ← hlin 0, ← hlin 1, ← hlin 2]
      module
  obtain ⟨α, β, γ, hU'⟩ :=
    su2_euler_orthAxes hu₁ hu₃ hu₁₃_orth (U := star S * U * S) (by simp [hdetS, hU])
  have hS_u₃ : S * rotAxis u₃ hu₃ β * star S =
      rotAxis n₂ hn₂ t * rotAxis n₁ hn₁ β * rotAxis n₂ hn₂ (-t) := by
    have hrotZ_u₁ : rotZ t * rotAxis u₁ hu₁ β * star (rotZ t) = rotAxis u₃ hu₃ β := by
      rw [rotZ_conj_rotAxis]
      congr 1
      funext i
      fin_cases i <;> simp [u₁, u₃]
    rw [← hrotZ_u₁, conj_mul_gate, conj_mul_gate, hSZ t, hSu₁ β, ← star_rotAxis n₂ hn₂ t,
      ← hSZ t, conj_star_gate]
  refine ⟨t, α, β, γ, ?_⟩
  rw [← conj_star_conj S U, hU', conj_mul_gate, conj_mul_gate, hSu₁ α, hS_u₃, hSu₁ γ]
  simp only [mul_assoc]

/-! ### 4. Operator norm and Dawson–Nielsen exact `SU(2)` commutator factorization -/

/-- Exact `ℓ²` operator-norm distance from `rotAxis n hn θ` to the identity:
`‖rotAxis n hn θ - 1‖ = 2 |sin(θ / 4)|`. -/
theorem norm_rotAxis_sub_one (n : Fin 3 → ℝ) (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) (θ : ℝ) :
    ‖(rotAxis n hn θ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) - 1‖ =
      2 * |Real.sin (θ / 4)| := by
  set U : M1 := (rotAxis n hn θ : M1)
  have hU_add_star : U + star U = ((2 * Real.cos (θ / 2) : ℝ) : ℂ) • (1 : M1) := by
    have hstar : star U = (rotAxis n hn (-θ) : M1) := congrArg Subtype.val (star_rotAxis n hn θ)
    rw [hstar]
    change ((Real.cos (θ / 2) : ℂ) • (1 : M1) - (Complex.I * (Real.sin (θ / 2) : ℂ)) • pauliDot n) +
        ((Real.cos (-θ / 2) : ℂ) • 1 - (Complex.I * (Real.sin (-θ / 2) : ℂ)) • pauliDot n) = _
    simp only [neg_div, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg, mul_neg, neg_smul,
      sub_neg_eq_add, sub_add_add_cancel, ← add_smul, two_mul, Complex.ofReal_add]
  have hgram : star (U - 1) * (U - 1) = (((2 * |Real.sin (θ / 4)|) ^ 2 : ℝ) : ℂ) • (1 : M1) := by
    have hU : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp (rotAxis n hn θ).property
    have h1 : star (U - 1) * (U - 1) = (2 : ℂ) • (1 : M1) - (U + star U) := by
      simp only [star_sub, star_one, sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, hU, two_smul]
      abel
    have htrig : (2 : ℝ) - 2 * Real.cos (θ / 2) = (2 * |Real.sin (θ / 4)|) ^ 2 := by
      rw [cos_half_eq_one_sub_two_sin_sq θ, mul_pow, sq_abs]
      ring
    rw [h1, hU_add_star, ← sub_smul, ← htrig]
    push_cast
    rfl
  have hnorm_sq : ‖U - 1‖ ^ 2 = (2 * |Real.sin (θ / 4)|) ^ 2 := by
    rw [sq, ← CStarRing.norm_star_mul_self, hgram, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (sq_nonneg _), norm_one, mul_one]
  nlinarith [norm_nonneg (U - 1), abs_nonneg (Real.sin (θ / 4))]

private lemma exists_orth_unit_vec (n : Fin 3 → ℝ) :
    ∃ m : Fin 3 → ℝ,
      m 0 ^ 2 + m 1 ^ 2 + m 2 ^ 2 = 1 ∧ n 0 * m 0 + n 1 * m 1 + n 2 * m 2 = 0 := by
  by_cases h01 : n 0 ^ 2 + n 1 ^ 2 = 0
  · refine ⟨![1, 0, 0], by norm_num, ?_⟩
    simp [show n 0 = 0 by nlinarith [sq_nonneg (n 0), sq_nonneg (n 1)]]
  · set r := Real.sqrt (n 0 ^ 2 + n 1 ^ 2)
    have hpos : 0 < n 0 ^ 2 + n 1 ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h01)
    have hr : r ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    refine ⟨![-(n 1) / r, n 0 / r, 0], ?_, ?_⟩
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      field_simp [hr]
      linarith [Real.sq_sqrt hpos.le]
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring

private lemma exists_conj_rotAxis {a b : Fin 3 → ℝ}
    (ha : a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 = 1) (hb : b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2 = 1) :
    ∃ S : Gate 1,
      Matrix.det (S : M1) = 1 ∧
        ∀ θ : ℝ, S * rotAxis a ha θ * star S = rotAxis b hb θ := by
  obtain ⟨a', ha', ha_orth⟩ := exists_orth_unit_vec a
  obtain ⟨b', hb', hb_orth⟩ := exists_orth_unit_vec b
  obtain ⟨S₁, hdet₁, hS₁Z, _⟩ := su2_exists_conj_axes ha ha' ha_orth
  obtain ⟨S₂, hdet₂, hS₂Z, _⟩ := su2_exists_conj_axes hb hb' hb_orth
  refine ⟨S₂ * star S₁, by simp [hdet₁, hdet₂], fun θ => ?_⟩
  rw [← hS₁Z θ, ← hS₂Z θ]
  simp [gate_star_eq_inv, mul_assoc]

private lemma rotX_rotY_commutator_re (φ : ℝ) :
    (((rotX φ * rotY φ * star (rotX φ) * star (rotY φ) : Gate 1) : M1)
        (bit1 false) (bit1 false)).re =
      1 - 2 * Real.sin (φ / 2) ^ 4 := by
  rw [show star (rotX φ) = rotX (-φ) from star_rotAxis _ _ _,
    show star (rotY φ) = rotY (-φ) from star_rotAxis _ _ _]
  simp only [Submonoid.coe_mul, matrix_mul_apply_fin1, rotX_apply, rotY_apply, bit1,
    Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, neg_div, Real.cos_neg, Real.sin_neg,
    Complex.ofReal_neg, mul_neg, Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.add_im,
    Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, mul_zero, zero_mul, add_zero, zero_add, sub_zero, neg_zero]
  linear_combination (Real.cos (φ / 2) ^ 2 + Real.sin (φ / 2) ^ 2 + 1) *
    Real.cos_sq_add_sin_sq (φ / 2)

private lemma norm_conj_sub_one (S U : Gate 1) :
    ‖((S * U * star S : Gate 1) : M1) - 1‖ = ‖(U : M1) - 1‖ := by
  have hrewrite : ((S * U * star S : Gate 1) : M1) - 1 =
      (S : M1) * ((U : M1) - 1) * star (S : M1) := by
    simp only [Submonoid.coe_mul, Unitary.coe_star, mul_sub, sub_mul, Matrix.mul_one,
      Matrix.mem_unitaryGroup_iff.mp S.property]
  rw [hrewrite, CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem S.property),
    CStarRing.norm_mem_unitary_mul _ S.property]

/-- **Exact `SU(2)` balanced group-commutator factorization**
([Dawson & Nielsen][DawsonNielsen2006], Section 4.1, "Balanced commutators in `SU(2)`"): every
`U ∈ SU(2)` factors as a group commutator `U = V * W * star V * star W` with `V, W ∈ SU(2)` and
global balanced bounds `‖V - 1‖ ≤ √‖U - 1‖`, `‖W - 1‖ ≤ √‖U - 1‖`. This establishes the rigorous
global constant `c_gc = 1` for all `U ∈ SU(2)`, whereas Section 4.1 gives an informal local
asymptotic `c_gc ≈ 1 / √2` near the identity and leaves an explicit global bound to the reader. -/
theorem su2_commutator_factor {U : Gate 1}
    (hU : Matrix.det (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) = 1) :
    ∃ V W : Gate 1,
      Matrix.det (V : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) = 1 ∧
        Matrix.det (W : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) = 1 ∧
        U = V * W * star V * star W ∧
        ‖(V : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) - 1‖ ≤
          Real.sqrt ‖(U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) - 1‖ ∧
        ‖(W : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) - 1‖ ≤
          Real.sqrt ‖(U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) - 1‖ := by
  obtain ⟨n, hn, ψ, hψ0, hψ2pi, rfl⟩ := su2_eq_rotAxis_Icc hU
  have hsin_nn : 0 ≤ Real.sin (ψ / 4) :=
    Real.sin_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  set r : ℝ := Real.sqrt (Real.sin (ψ / 4))
  set φ : ℝ := 2 * Real.arcsin r
  have hφ0 : 0 ≤ φ := by linarith [Real.arcsin_nonneg.mpr (Real.sqrt_nonneg (Real.sin (ψ / 4)))]
  have hφpi : φ ≤ Real.pi := by linarith [Real.arcsin_le_pi_div_two r]
  have hsinφ2_sq : Real.sin (φ / 2) ^ 2 = Real.sin (ψ / 4) := by
    rw [mul_div_cancel_left₀ _ two_ne_zero,
      Real.sin_arcsin (by linarith [Real.sqrt_nonneg (Real.sin (ψ / 4))])
        (Real.sqrt_le_one.mpr (Real.sin_le_one _)),
      Real.sq_sqrt hsin_nn]
  let C : Gate 1 := rotX φ * rotY φ * star (rotX φ) * star (rotY φ)
  obtain ⟨a, ha, ψ', hψ'0, hψ'2pi, hCeq⟩ := su2_eq_rotAxis_Icc (U := C)
    (by simp [C, rotX_eq_rotAxis, rotY_eq_rotAxis, det_rotAxis])
  have hcos_eq : Real.cos (ψ' / 2) = Real.cos (ψ / 2) := by
    have hCeq_re : ((C : M1) (bit1 false) (bit1 false)).re = Real.cos (ψ' / 2) := by
      rw [hCeq]
      simp only [rotAxis_apply, bit1, Bool.false_eq_true, ↓reduceIte, Complex.sub_re,
        Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, mul_zero, sub_zero]
    have hpow4 : Real.sin (φ / 2) ^ 4 = Real.sin (ψ / 4) ^ 2 := by
      linear_combination (Real.sin (φ / 2) ^ 2 + Real.sin (ψ / 4)) * hsinφ2_sq
    linarith [rotX_rotY_commutator_re φ, cos_half_eq_one_sub_two_sin_sq ψ]
  have hψ_eq : ψ' = ψ := by
    linarith [Real.injOn_cos ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hcos_eq]
  subst hψ_eq
  obtain ⟨S, hdetS, hSconj⟩ := exists_conj_rotAxis ha hn
  refine ⟨S * rotX φ * star S, S * rotY φ * star S,
    by simp [hdetS, rotX_eq_rotAxis, det_rotAxis],
    by simp [hdetS, rotY_eq_rotAxis, det_rotAxis], ?_, ?_, ?_⟩
  · rw [← hSconj ψ', ← hCeq]
    simp [C, gate_star_eq_inv, mul_assoc]
  all_goals
    simp only [norm_conj_sub_one, rotX_eq_rotAxis, rotY_eq_rotAxis, norm_rotAxis_sub_one,
      abs_of_nonneg hsin_nn]
    apply Real.le_sqrt_of_sq_le
    have hcos_sq : (1 : ℝ) / 2 ≤ Real.cos (φ / 4) ^ 2 := by
      have hcos : Real.sqrt 2 / 2 ≤ Real.cos (φ / 4) :=
        Real.cos_pi_div_four ▸ Real.antitoneOn_cos ⟨by linarith, by linarith⟩
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by linarith)
      nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
    have hdouble : Real.sin (φ / 2) = 2 * Real.sin (φ / 4) * Real.cos (φ / 4) := by
      simpa [show φ / 2 / 2 = φ / 4 by ring] using sin_eq_two_sin_cos_half (φ / 2)
    rw [mul_pow, sq_abs, ← hsinφ2_sq, hdouble, mul_pow, mul_pow]
    nlinarith [sq_nonneg (Real.sin (φ / 4)), hcos_sq]

end Cslib.Quantum.Synthesis
