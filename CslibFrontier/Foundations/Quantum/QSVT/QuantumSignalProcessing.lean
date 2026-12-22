/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Quantum.QSVT.QSPPolynomials
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.RingTheory.Polynomial.Chebyshev
import CslibFrontier.Foundations.Algebra.Polynomial.Degree
import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup

/-!
# Quantum Signal Processing (QSP) over `SU(2)` and Reflections

This module formalizes single-qubit Quantum Signal Processing over `Matrix Bool Bool ℂ`
following Gilyén–Su–Low–Wiebe ([GilyenSuLowWiebe2019], §3.1, pp. 7–14):

1. **Signal and phase operators (`expIZ`, `qspW`, `qspR`, `qspUnitary`, `qspReflect`):**
   single-qubit `z`-rotations `exp(i φ σ_z)`, the `W(x)` signal unitary, the reflection signal
   `R(x)` ([GilyenSuLowWiebe2019], Definition 7), and the alternating products `U_Φ(x)` and
   `∏_{j=1}^d exp(i φ_j σ_z) R(x)`.
2. **Chebyshev recovery (`qspUnitary_zero`, `qspReflect_chebyshev`):** evaluating `qspUnitary` at
   zero phases produces `T_d` on the diagonal and `i U_{d-1} √(1 - x²)` off the diagonal, while
   evaluating `qspReflect` at `(1 - d) π / 2, π / 2, …, π / 2` yields `T_d` in the `(false, false)`
   entry ([GilyenSuLowWiebe2019], Lemma 9, p. 13).
3. **Full `SU(2)` QSP characterization (`qspUnitary_iff_polynomials`):** `U_Φ(x)` implements a pair
   `(P, Q)` on `x ∈ [-1, 1]` iff `deg P ≤ k`, `deg Q < k`, `P` has parity `k mod 2`, `Q` has
   parity `(k + 1) mod 2`, and `‖P(x)‖^2 + (1 - x^2) ‖Q(x)‖^2 = 1` on `[-1, 1]`
   ([GilyenSuLowWiebe2019], Theorem 3, pp. 8–9).
4. **Polynomial completion and reflection/real QSP (`qspReflect_of_qspUnitary`,
   `exists_qspReflect_of_P`, `exists_qspReflect_of_real`):** combining the noncomputable
   characterizations imported from `QSPPolynomials.lean` (`exists_Q_of_P`, `exists_P_of_Q`,
   `even_nonneg_eq_sq_add_one_sub_sq`, `exists_complex_qsp_of_real`, using `Complex.exists_root`)
   with `qspUnitary_iff_polynomials` yields existence characterizations of achievable complex and
   real reflection-QSP polynomials ([GilyenSuLowWiebe2019], Theorems 4–5, Lemma 6, and
   Corollaries 8 and 10, pp. 10–14).

## Main definitions

* `Cslib.Quantum.QSVT.expIZ`: diagonal phase rotation `diag(exp(i φ), exp(-i φ))`.
* `Cslib.Quantum.QSVT.qspW`: `W(x)` signal unitary `[[x, i√(1-x²)], [i√(1-x²), x]]`.
* `Cslib.Quantum.QSVT.qspR`: reflection signal unitary `[[x, √(1-x²)], [√(1-x²), -x]]`.
* `Cslib.Quantum.QSVT.qspUnitary`: `U_Φ(x)` alternating product over `W(x)`.
* `Cslib.Quantum.QSVT.qspReflect`: reflection QSP product `∏_{j} exp(i φ_j σ_z) R(x)`.
* `Cslib.Quantum.QSVT.qspMatrix`: QSP target matrix `[[P(x), i Q(x) √(1-x²)], ...]`.

## Main results

* `Cslib.Quantum.QSVT.qspUnitary_iff_polynomials`: QSP characterization
  ([GilyenSuLowWiebe2019], Theorem 3, pp. 8–9).
* `Cslib.Quantum.QSVT.qspReflect_of_qspUnitary`, `Cslib.Quantum.QSVT.qspReflect_chebyshev`,
  `Cslib.Quantum.QSVT.exists_qspReflect_of_real`: reflection QSP, Chebyshev phases, and real QSP
  ([GilyenSuLowWiebe2019], Corollaries 8 and 10, Lemma 9, pp. 12–14).

## References

* [A. Gilyén, Y. Su, G. H. Low, N. Wiebe, *Quantum singular value transformation and beyond:
  exponential improvements for quantum matrix arithmetics*][GilyenSuLowWiebe2019], §3.1.
-/

public section

namespace Cslib.Quantum.QSVT

open Matrix Polynomial Finset
open scoped BigOperators ComplexOrder

/-! ### QSP Signal Unitaries and Alternating Phase Products -/

section QSPMatrices

/-- Diagonal `σ_z`-rotation `exp(i φ σ_z) = diag(exp(i φ), exp(-i φ))` on `Bool`. -/
@[expose] noncomputable def expIZ (φ : ℝ) : Matrix Bool Bool ℂ :=
  diagonal fun b => if b then Complex.exp (-Complex.I * φ) else Complex.exp (Complex.I * φ)

/-- Coordinate evaluation of `expIZ`. -/
@[simp]
theorem expIZ_apply (φ : ℝ) (a b : Bool) :
    expIZ φ a b = if a = b then
      (if a then Complex.exp (-Complex.I * φ) else Complex.exp (Complex.I * φ)) else 0 := by
  simp [expIZ, diagonal_apply]

/-- `expIZ 0 = 1`. -/
@[simp]
theorem expIZ_zero : expIZ 0 = 1 := by
  ext a b
  cases a <;> cases b <;> simp

/-- Multiplication law `expIZ φ₁ * expIZ φ₂ = expIZ (φ₁ + φ₂)`. -/
theorem expIZ_mul_expIZ (φ₁ φ₂ : ℝ) : expIZ φ₁ * expIZ φ₂ = expIZ (φ₁ + φ₂) := by
  ext a b
  cases a <;> cases b <;>
    simp [Matrix.mul_apply, ← Complex.exp_add] <;> ring_nf

/-- Conjugate transpose `(expIZ φ)ᴴ = expIZ (-φ)`. -/
@[simp]
theorem expIZ_conjTranspose (φ : ℝ) : (expIZ φ)ᴴ = expIZ (-φ) := by
  ext a b
  cases a <;> cases b <;>
    simp [conjTranspose_apply, ← Complex.exp_conj]

/-- `expIZ φ` is unitary for every `φ : ℝ`. -/
theorem expIZ_mem_unitaryGroup (φ : ℝ) : expIZ φ ∈ unitaryGroup Bool ℂ := by
  rw [mem_unitaryGroup_iff]
  change expIZ φ * (expIZ φ)ᴴ = 1
  rw [expIZ_conjTranspose, expIZ_mul_expIZ, add_neg_cancel, expIZ_zero]

/-- Signal-processing rotation `W(x) = [[x, i √(1 - x²)], [i √(1 - x²), x]]` on `Bool`. -/
@[expose] noncomputable def qspW (x : ℝ) : Matrix Bool Bool ℂ :=
  of fun a b => if a = b then (x : ℂ) else Complex.I * (Real.sqrt (1 - x ^ 2) : ℂ)

/-- Coordinate evaluation of `qspW`. -/
@[simp]
theorem qspW_apply (x : ℝ) (a b : Bool) :
    qspW x a b = if a = b then (x : ℂ) else Complex.I * (Real.sqrt (1 - x ^ 2) : ℂ) :=
  rfl

/-- Conjugate transpose `(qspW x)ᴴ` negates the off-diagonal `i` factors. -/
@[simp]
theorem qspW_conjTranspose (x : ℝ) :
    (qspW x)ᴴ =
      of fun a b => if a = b then (x : ℂ) else -Complex.I * (Real.sqrt (1 - x ^ 2) : ℂ) := by
  ext a b
  cases a <;> cases b <;> simp [conjTranspose_apply]

/-- `qspW x` is unitary whenever `x ∈ [-1, 1]`. -/
theorem qspW_mem_unitaryGroup {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    qspW x ∈ unitaryGroup Bool ℂ := by
  have h1x : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hsqrt : (Real.sqrt (1 - x ^ 2) : ℂ) ^ 2 = 1 - (x : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt h1x]; push_cast; ring
  rw [mem_unitaryGroup_iff]
  change qspW x * (qspW x)ᴴ = 1
  ext a b
  cases a <;> cases b <;>
    simp only [Matrix.mul_apply, Fintype.sum_bool, qspW_apply, qspW_conjTranspose, Matrix.of_apply,
      Matrix.one_apply, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte]
  · linear_combination -(Real.sqrt (1 - x ^ 2) : ℂ) ^ 2 * Complex.I_sq + hsqrt
  · ring
  · ring
  · linear_combination -(Real.sqrt (1 - x ^ 2) : ℂ) ^ 2 * Complex.I_sq + hsqrt

/-- Reflection signal operator `R(x) = [[x, √(1 - x²)], [√(1 - x²), -x]]`
([GilyenSuLowWiebe2019], Definition 7, p. 12). -/
@[expose] noncomputable def qspR (x : ℝ) : Matrix Bool Bool ℂ :=
  of fun a b =>
    if a = b then (if a then -(x : ℂ) else (x : ℂ)) else (Real.sqrt (1 - x ^ 2) : ℂ)

/-- Coordinate evaluation of `qspR`. -/
@[simp]
theorem qspR_apply (x : ℝ) (a b : Bool) :
    qspR x a b =
      if a = b then (if a then -(x : ℂ) else (x : ℂ)) else (Real.sqrt (1 - x ^ 2) : ℂ) :=
  rfl

/-- `qspR x` is Hermitian for every `x : ℝ`. -/
theorem qspR_isHermitian (x : ℝ) : (qspR x).IsHermitian := by
  ext a b
  cases a <;> cases b <;> simp [conjTranspose_apply]

/-- `qspR x` squares to `1` whenever `x ∈ [-1, 1]`. -/
theorem qspR_mul_self {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) : qspR x * qspR x = 1 := by
  have h1x : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hsqrt : (Real.sqrt (1 - x ^ 2) : ℂ) ^ 2 = 1 - (x : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt h1x]; push_cast; ring
  ext a b
  cases a <;> cases b <;>
    simp only [Matrix.mul_apply, Fintype.sum_bool, qspR_apply, Matrix.one_apply,
      Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte]
  · linear_combination hsqrt
  · ring
  · ring
  · linear_combination hsqrt

/-- `qspR x` is unitary whenever `x ∈ [-1, 1]`. -/
theorem qspR_mem_unitaryGroup {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    qspR x ∈ unitaryGroup Bool ℂ :=
  Matrix.IsHermitian.mem_unitaryGroup_of_mul_self (qspR_isHermitian x) (qspR_mul_self hx)

/-- Exact relation between `qspW x` and `qspR x`:
`W(x) = i exp(-i (π/4) σ_z) R(x) exp(-i (π/4) σ_z)`.
(Note: [GilyenSuLowWiebe2019], Eq. (16) on p. 13 prints `+i (π/4) σ_z` on the right, whereas
`-i (π/4) σ_z` matches Eq. (14) and `φ_1 = φ'_0 + φ'_d + (d - 1) π / 2`.) -/
theorem qspW_eq_I_smul_expIZ_mul_qspR (x : ℝ) :
    qspW x = Complex.I • (expIZ (-Real.pi / 4) * qspR x * expIZ (-Real.pi / 4)) := by
  have h1 : Complex.exp (Complex.I * ((-Real.pi / 4 : ℝ) : ℂ)) *
      Complex.exp (Complex.I * ((-Real.pi / 4 : ℝ) : ℂ)) = -Complex.I := by
    rw [← Complex.exp_add, show Complex.I * ((-Real.pi / 4 : ℝ) : ℂ) +
        Complex.I * ((-Real.pi / 4 : ℝ) : ℂ) = -Real.pi / 2 * Complex.I by push_cast; ring,
      Complex.exp_neg_pi_div_two_mul_I]
  have h2 : Complex.exp (-Complex.I * ((-Real.pi / 4 : ℝ) : ℂ)) *
      Complex.exp (-Complex.I * ((-Real.pi / 4 : ℝ) : ℂ)) = Complex.I := by
    rw [← Complex.exp_add, show -Complex.I * ((-Real.pi / 4 : ℝ) : ℂ) +
        -Complex.I * ((-Real.pi / 4 : ℝ) : ℂ) = Real.pi / 2 * Complex.I by push_cast; ring,
      Complex.exp_pi_div_two_mul_I]
  ext a b
  cases a <;> cases b <;>
    simp only [qspW_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fintype.sum_bool,
      expIZ_apply, qspR_apply, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, mul_zero,
      zero_mul, add_zero, zero_add]
  · calc (x : ℂ) = Complex.I * (-Complex.I * x) := by
          rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
      _ = Complex.I * (Complex.exp (Complex.I * ((-Real.pi / 4 : ℝ) : ℂ)) * (x : ℂ) *
            Complex.exp (Complex.I * ((-Real.pi / 4 : ℝ) : ℂ))) := by
          rw [mul_comm (Complex.exp _) (x : ℂ), mul_assoc (x : ℂ), h1]
          ring
  · refine Eq.symm ?_
    calc Complex.I * (Complex.exp (Complex.I * ((-Real.pi / 4 : ℝ) : ℂ)) *
          (Real.sqrt (1 - x ^ 2) : ℂ) * Complex.exp (-Complex.I * ((-Real.pi / 4 : ℝ) : ℂ)))
        = Complex.I * (Real.sqrt (1 - x ^ 2) : ℂ) *
            Complex.exp (Complex.I * ((-Real.pi / 4 : ℝ) : ℂ) +
              -Complex.I * ((-Real.pi / 4 : ℝ) : ℂ)) := by rw [Complex.exp_add]; ring
      _ = Complex.I * (Real.sqrt (1 - x ^ 2) : ℂ) := by simp
  · refine Eq.symm ?_
    calc Complex.I * (Complex.exp (-Complex.I * ((-Real.pi / 4 : ℝ) : ℂ)) *
          (Real.sqrt (1 - x ^ 2) : ℂ) * Complex.exp (Complex.I * ((-Real.pi / 4 : ℝ) : ℂ)))
        = Complex.I * (Real.sqrt (1 - x ^ 2) : ℂ) *
            Complex.exp (-Complex.I * ((-Real.pi / 4 : ℝ) : ℂ) +
              Complex.I * ((-Real.pi / 4 : ℝ) : ℂ)) := by rw [Complex.exp_add]; ring
      _ = Complex.I * (Real.sqrt (1 - x ^ 2) : ℂ) := by simp
  · calc (x : ℂ) = Complex.I * (Complex.I * (-x)) := by
          rw [← mul_assoc, Complex.I_mul_I, neg_one_mul, neg_neg]
      _ = Complex.I * (Complex.exp (-Complex.I * ((-Real.pi / 4 : ℝ) : ℂ)) * (-(x : ℂ)) *
            Complex.exp (-Complex.I * ((-Real.pi / 4 : ℝ) : ℂ))) := by
          rw [mul_comm (Complex.exp _) (-(x : ℂ)), mul_assoc (-(x : ℂ)), h2]
          ring

/-- Alternating QSP product `U_Φ(x) = e^{i φ_0 σ_z} ∏_{j=1}^k W(x) e^{i φ_j σ_z}`
([GilyenSuLowWiebe2019], Eq. (3), p. 8). Defined recursively by right-peeling `Fin.init Φ`. -/
@[expose] noncomputable def qspUnitary : ∀ {k : ℕ}, (Fin (k + 1) → ℝ) → ℝ → Matrix Bool Bool ℂ
  | 0, Φ, _ => expIZ (Φ 0)
  | k + 1, Φ, x => qspUnitary (Fin.init Φ) x * qspW x * expIZ (Φ (Fin.last (k + 1)))

@[simp]
theorem qspUnitary_zero_len (Φ : Fin 1 → ℝ) (x : ℝ) : qspUnitary Φ x = expIZ (Φ 0) :=
  rfl

theorem qspUnitary_succ_right {k : ℕ} (Φ : Fin (k + 2) → ℝ) (x : ℝ) :
    qspUnitary Φ x = qspUnitary (Fin.init Φ) x * qspW x * expIZ (Φ (Fin.last (k + 1))) :=
  rfl

/-- Left-peeling recurrence `U_Φ(x) = exp(i Φ₀ σ_z) * W(x) * U_{tail Φ}(x)`. -/
theorem qspUnitary_succ_left :
    ∀ {k : ℕ} (Φ : Fin (k + 2) → ℝ) (x : ℝ),
      qspUnitary Φ x = expIZ (Φ 0) * qspW x * qspUnitary (Fin.tail Φ) x
  | 0, Φ, x => by simp [qspUnitary_succ_right, Fin.init, Fin.tail]
  | k + 1, Φ, x => by
      have ih := qspUnitary_succ_left (Fin.init Φ) x
      have hcomm : Fin.init (Fin.tail Φ) = Fin.tail (Fin.init Φ) := by ext i; rfl
      rw [qspUnitary_succ_right, ih, show Fin.init Φ 0 = Φ 0 from rfl,
        qspUnitary_succ_right (Fin.tail Φ), ← hcomm,
        show Fin.tail Φ (Fin.last (k + 1)) = Φ (Fin.last (k + 2)) from rfl]
      simp only [Matrix.mul_assoc]

/-- Unitarity of `qspUnitary Φ x` for `x ∈ [-1, 1]`. -/
theorem qspUnitary_mem_unitaryGroup :
    ∀ {k : ℕ} (Φ : Fin (k + 1) → ℝ) {x : ℝ}, x ∈ Set.Icc (-1 : ℝ) 1 →
      qspUnitary Φ x ∈ unitaryGroup Bool ℂ
  | 0, Φ, _, _ => expIZ_mem_unitaryGroup (Φ 0)
  | _ + 1, Φ, _, hx =>
      Submonoid.mul_mem _
        (Submonoid.mul_mem _ (qspUnitary_mem_unitaryGroup (Fin.init Φ) hx)
          (qspW_mem_unitaryGroup hx))
        (expIZ_mem_unitaryGroup (Φ _))

/-- Reflection-based QSP product `∏_{j=0}^{d-1} e^{i φ_j σ_z} R(x)`
([GilyenSuLowWiebe2019], Eq. (14), p. 13). -/
@[expose] noncomputable def qspReflect : ∀ {d : ℕ}, (Fin d → ℝ) → ℝ → Matrix Bool Bool ℂ
  | 0, _, _ => 1
  | _ + 1, Φ, x => expIZ (Φ 0) * qspR x * qspReflect (Fin.tail Φ) x

@[simp]
theorem qspReflect_zero (Φ : Fin 0 → ℝ) (x : ℝ) : qspReflect Φ x = 1 :=
  rfl

@[simp]
theorem qspReflect_succ {d : ℕ} (Φ : Fin (d + 1) → ℝ) (x : ℝ) :
    qspReflect Φ x = expIZ (Φ 0) * qspR x * qspReflect (Fin.tail Φ) x :=
  rfl

/-- Unitarity of `qspReflect Φ x` for `x ∈ [-1, 1]`. -/
theorem qspReflect_mem_unitaryGroup :
    ∀ {d : ℕ} (Φ : Fin d → ℝ) {x : ℝ}, x ∈ Set.Icc (-1 : ℝ) 1 →
      qspReflect Φ x ∈ unitaryGroup Bool ℂ
  | 0, _, _, _ => by simp
  | _ + 1, Φ, x, hx =>
      Submonoid.mul_mem _
        (Submonoid.mul_mem _ (expIZ_mem_unitaryGroup (Φ 0)) (qspR_mem_unitaryGroup hx))
        (qspReflect_mem_unitaryGroup (Fin.tail Φ) hx)

/-- Negating phases entrywise conjugates the reflection QSP product. -/
theorem qspReflect_neg :
    ∀ {d : ℕ} (Φ : Fin d → ℝ) (x : ℝ) (a b : Bool),
      qspReflect (-Φ) x a b = star (qspReflect Φ x a b)
  | 0, _, _, a, b => by cases a <;> cases b <;> simp
  | d + 1, Φ, x, a, b => by
      have ih := fun a' b' => qspReflect_neg (Fin.tail Φ) x a' b'
      have htail : Fin.tail (-Φ) = -Fin.tail Φ := rfl
      rw [qspReflect_succ, qspReflect_succ, htail]
      cases a <;> cases b <;>
        simp [Matrix.mul_apply, Pi.neg_apply, expIZ_apply, qspR_apply,
          ← Complex.exp_conj, ih, mul_neg, neg_mul]

end QSPMatrices

/-! ### Chebyshev Polynomial Recovery in QSP and Reflection QSP -/

section ChebyshevQSP

private lemma qspW_pow (d : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    (qspW x) ^ d = of fun a b => match a, b with
      | false, false => (Polynomial.Chebyshev.T ℂ d).eval (x : ℂ)
      | false, true  =>
          Complex.I * (Polynomial.Chebyshev.U ℂ ((d : ℤ) - 1)).eval (x : ℂ) *
            (Real.sqrt (1 - x ^ 2) : ℂ)
      | true,  false =>
          Complex.I * (Polynomial.Chebyshev.U ℂ ((d : ℤ) - 1)).eval (x : ℂ) *
            (Real.sqrt (1 - x ^ 2) : ℂ)
      | true,  true  => (Polynomial.Chebyshev.T ℂ d).eval (x : ℂ) := by
  have h1x : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hsqrt_sq : (Complex.I * (Real.sqrt (1 - x ^ 2) : ℂ)) *
      (Complex.I * (Real.sqrt (1 - x ^ 2) : ℂ)) = -(1 - (x : ℂ) ^ 2) := by
    rw [show (Complex.I * (Real.sqrt (1 - x ^ 2) : ℂ)) *
      (Complex.I * (Real.sqrt (1 - x ^ 2) : ℂ)) =
      Complex.I ^ 2 * ((Real.sqrt (1 - x ^ 2) : ℂ) ^ 2) by ring,
      Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt h1x]
    push_cast; ring
  induction d with
  | zero =>
      ext a b; cases a <;> cases b <;>
        simp [Polynomial.Chebyshev.T_zero, Polynomial.Chebyshev.U_neg_one]
  | succ d ih =>
      rw [pow_succ, ih]
      have hT := congrArg (Polynomial.eval (x : ℂ))
        (Polynomial.Chebyshev.T_eq_X_mul_T_sub_pol_U ℂ ((d : ℤ) - 1))
      have hU := congrArg (Polynomial.eval (x : ℂ))
        (Polynomial.Chebyshev.U_eq_X_mul_U_add_T ℂ ((d : ℤ) - 1))
      rw [show ((d : ℤ) - 1 + 2 : ℤ) = ((d + 1 : ℕ) : ℤ) by omega,
        show ((d : ℤ) - 1 + 1 : ℤ) = (d : ℤ) by omega] at hT
      rw [show ((d : ℤ) - 1 + 1 : ℤ) = (d : ℤ) by omega] at hU
      simp only [eval_sub, eval_add, eval_mul, eval_X, eval_one, eval_pow] at hT hU
      ext a b
      cases a <;> cases b <;>
        simp only [Matrix.mul_apply, Fintype.sum_bool, Matrix.of_apply, qspW_apply,
          ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false]
      · rw [hT]; linear_combination (Polynomial.Chebyshev.U ℂ ((d : ℤ) - 1)).eval (x : ℂ) * hsqrt_sq
      · rw [show (((d + 1 : ℕ) : ℤ) - 1 : ℤ) = (d : ℤ) by omega, hU]; ring
      · rw [show (((d + 1 : ℕ) : ℤ) - 1 : ℤ) = (d : ℤ) by omega, hU]; ring
      · rw [hT]; linear_combination (Polynomial.Chebyshev.U ℂ ((d : ℤ) - 1)).eval (x : ℂ) * hsqrt_sq

/-- Evaluating `qspUnitary 0 x` equals `(qspW x) ^ d` and produces the Chebyshev polynomials
`T_d` on the diagonal and `i U_{d-1} √(1 - x²)` off the diagonal for `x ∈ [-1, 1]`. -/
theorem qspUnitary_zero (d : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    qspUnitary (fun _ : Fin (d + 1) => (0 : ℝ)) x =
      of fun a b => match a, b with
        | false, false => (Polynomial.Chebyshev.T ℂ d).eval (x : ℂ)
        | false, true  =>
            Complex.I * (Polynomial.Chebyshev.U ℂ ((d : ℤ) - 1)).eval (x : ℂ) *
              (Real.sqrt (1 - x ^ 2) : ℂ)
        | true,  false =>
            Complex.I * (Polynomial.Chebyshev.U ℂ ((d : ℤ) - 1)).eval (x : ℂ) *
              (Real.sqrt (1 - x ^ 2) : ℂ)
        | true,  true  => (Polynomial.Chebyshev.T ℂ d).eval (x : ℂ) := by
  have hpow : ∀ m : ℕ, qspUnitary (fun _ : Fin (m + 1) => (0 : ℝ)) x = (qspW x) ^ m := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
        rw [qspUnitary_succ_right, show Fin.init (fun _ : Fin (m + 2) => (0 : ℝ)) =
          fun _ => 0 from rfl, ih, expIZ_zero, Matrix.mul_one, pow_succ]
  rw [hpow d, qspW_pow d hx]
  ext a b; cases a <;> cases b <;> rfl

private lemma expIZ_mul_expIZ_mul (a b : ℝ) (M : Matrix Bool Bool ℂ) :
    expIZ a * (expIZ b * M) = expIZ (a + b) * M := by
  rw [← Matrix.mul_assoc, expIZ_mul_expIZ]

private lemma qspUnitary_eq_I_smul_midReflect :
    ∀ (m : ℕ) (Φ₀ : Fin (m + 2) → ℝ) (x : ℝ),
      qspUnitary Φ₀ x =
        (Complex.I ^ (m + 1)) •
          (expIZ (Φ₀ 0 - Real.pi / 4) * qspR x *
            qspReflect (fun j : Fin m => Φ₀ j.succ.castSucc - Real.pi / 2) x *
            expIZ (Φ₀ (Fin.last (m + 1)) - Real.pi / 4))
  | 0, Φ₀, x => by
      simp only [qspUnitary_succ_left, qspUnitary_zero_len, qspW_eq_I_smul_expIZ_mul_qspR,
        qspReflect_zero, Matrix.mul_smul, Matrix.smul_mul]
      rw [pow_one]
      congr 1
      rw [show (Fin.tail Φ₀) 0 = Φ₀ (Fin.last 1) from rfl, Matrix.mul_one]
      simp only [Matrix.mul_assoc, expIZ_mul_expIZ_mul, expIZ_mul_expIZ]
      rw [show Φ₀ 0 + -Real.pi / 4 = Φ₀ 0 - Real.pi / 4 by ring,
        show -Real.pi / 4 + Φ₀ (Fin.last 1) = Φ₀ (Fin.last (0 + 1)) - Real.pi / 4 by ring]
  | m + 1, Φ₀, x => by
      have ih := qspUnitary_eq_I_smul_midReflect m (Fin.tail Φ₀) x
      rw [qspUnitary_succ_left, ih, qspW_eq_I_smul_expIZ_mul_qspR]
      simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul]
      rw [← pow_succ Complex.I (m + 1)]
      congr 1
      have hsucc : (fun j : Fin m => (Fin.tail Φ₀) j.succ.castSucc - Real.pi / 2) =
          Fin.tail (fun j : Fin (m + 1) => Φ₀ j.succ.castSucc - Real.pi / 2) := rfl
      rw [show (Fin.tail Φ₀) 0 = Φ₀ 1 from rfl,
        show (Fin.tail Φ₀) (Fin.last (m + 1)) = Φ₀ (Fin.last (m + 2)) from rfl, hsucc,
        qspReflect_succ (fun j : Fin (m + 1) => Φ₀ j.succ.castSucc - Real.pi / 2) x]
      simp only [Matrix.mul_assoc, expIZ_mul_expIZ_mul]
      rw [show Φ₀ 0 + -Real.pi / 4 = Φ₀ 0 - Real.pi / 4 by ring,
        show -Real.pi / 4 + (Φ₀ 1 - Real.pi / 4) = Φ₀ (Fin.succ 0).castSucc - Real.pi / 2 by
          rw [show (Fin.succ 0).castSucc = (1 : Fin (m + 1 + 2)) from by
            ext; simp [Nat.mod_eq_of_lt (by omega : 1 < m + 1 + 2)]]; ring]

/-- Lifting `qspUnitary` phases to `qspReflect` phases ([GilyenSuLowWiebe2019], Corollary 8,
Eq. (14)–(16), pp. 12–13): for `d ≥ 1` and any `Φ₀ : Fin (d + 1) → ℝ`, the phases
`φ 0 := Φ₀ 0 + Φ₀ (Fin.last d) + (d - 1) π / 2`, `φ i := Φ₀ i.castSucc - π / 2` (`i ≠ 0`)
satisfy `(qspReflect φ x) false false = (qspUnitary Φ₀ x) false false` for every `x : ℝ`. -/
theorem qspReflect_of_qspUnitary {d : ℕ} (hd : 1 ≤ d) (Φ₀ : Fin (d + 1) → ℝ) (x : ℝ) :
    let φ : Fin d → ℝ := fun i =>
      if (i : ℕ) = 0 then Φ₀ 0 + Φ₀ (Fin.last d) + ((d : ℝ) - 1) * Real.pi / 2
      else Φ₀ i.castSucc - Real.pi / 2
    qspReflect φ x false false = qspUnitary Φ₀ x false false := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  intro φ
  rw [qspUnitary_eq_I_smul_midReflect m Φ₀ x]
  have htail : Fin.tail φ = fun j : Fin m => Φ₀ j.succ.castSucc - Real.pi / 2 := by
    ext j; simp [Fin.tail, φ, Fin.succ]
  have h0 : φ 0 = Φ₀ 0 + Φ₀ (Fin.last (m + 1)) + (m : ℝ) * Real.pi / 2 := by
    simp only [φ, Fin.val_zero, ↓reduceIte]; push_cast; ring
  rw [qspReflect_succ, htail, h0]
  set M := qspR x * qspReflect (fun j : Fin m => Φ₀ j.succ.castSucc - Real.pi / 2) x
  have hM1 : (expIZ (Φ₀ 0 + Φ₀ (Fin.last (m + 1)) + (m : ℝ) * Real.pi / 2) * M) false false =
      Complex.exp (Complex.I *
        ((Φ₀ 0 + Φ₀ (Fin.last (m + 1)) + (m : ℝ) * Real.pi / 2 : ℝ) : ℂ)) * M false false := by
    simp [Matrix.mul_apply, expIZ_apply]
  have hM2 : (expIZ (Φ₀ 0 - Real.pi / 4) * M * expIZ (Φ₀ (Fin.last (m + 1)) - Real.pi / 4))
      false false =
      Complex.exp (Complex.I * ((Φ₀ 0 - Real.pi / 4 : ℝ) : ℂ)) * M false false *
        Complex.exp (Complex.I * ((Φ₀ (Fin.last (m + 1)) - Real.pi / 4 : ℝ) : ℂ)) := by
    simp [Matrix.mul_apply, expIZ_apply]
  have hI : Complex.I ^ (m + 1) =
      Complex.exp (Complex.I * ((((m + 1 : ℕ) : ℝ) * (Real.pi / 2) : ℝ) : ℂ)) := by
    rw [show Complex.I * ((((m + 1 : ℕ) : ℝ) * (Real.pi / 2) : ℝ) : ℂ) =
      ((m + 1 : ℕ) : ℂ) * ((Real.pi / 2 : ℂ) * Complex.I) by push_cast; ring,
      Complex.exp_natCast_mul, Complex.exp_pi_div_two_mul_I]
  rw [Matrix.smul_apply, smul_eq_mul, Matrix.mul_assoc (expIZ _),
    Matrix.mul_assoc (expIZ (Φ₀ 0 - Real.pi / 4))]
  change (expIZ _ * M) false false =
    Complex.I ^ (m + 1) * (expIZ (Φ₀ 0 - Real.pi / 4) * M * expIZ _) false false
  rw [hM1, hM2, hI]
  set m0 := M false false
  calc Complex.exp
          (Complex.I * ((Φ₀ 0 + Φ₀ (Fin.last (m + 1)) + (m : ℝ) * Real.pi / 2 : ℝ) : ℂ)) * m0
      = Complex.exp (Complex.I * ((((m + 1 : ℕ) : ℝ) * (Real.pi / 2) : ℝ) : ℂ)) *
          (Complex.exp (Complex.I * ((Φ₀ 0 - Real.pi / 4 : ℝ) : ℂ)) * m0 *
            Complex.exp (Complex.I * ((Φ₀ (Fin.last (m + 1)) - Real.pi / 4 : ℝ) : ℂ))) := by
        rw [show Complex.exp (Complex.I * ((((m + 1 : ℕ) : ℝ) * (Real.pi / 2) : ℝ) : ℂ)) *
              (Complex.exp (Complex.I * ((Φ₀ 0 - Real.pi / 4 : ℝ) : ℂ)) * m0 *
                Complex.exp (Complex.I * ((Φ₀ (Fin.last (m + 1)) - Real.pi / 4 : ℝ) : ℂ))) =
              (Complex.exp (Complex.I * ((((m + 1 : ℕ) : ℝ) * (Real.pi / 2) : ℝ) : ℂ)) *
                Complex.exp (Complex.I * ((Φ₀ 0 - Real.pi / 4 : ℝ) : ℂ)) *
                Complex.exp
                  (Complex.I * ((Φ₀ (Fin.last (m + 1)) - Real.pi / 4 : ℝ) : ℂ))) * m0 by ring,
          ← Complex.exp_add, ← Complex.exp_add]
        congr 3; push_cast; ring

/-- **Chebyshev polynomial QSP phases** ([GilyenSuLowWiebe2019], Lemma 9, p. 13):
for `d : ℕ`, setting `φ 0 = (1 - d) π / 2` and `φ j = π / 2` (`j ≠ 0`) yields
`(qspReflect φ x) false false = (Polynomial.Chebyshev.T ℂ d).eval (x : ℂ)` for all
`x ∈ [-1, 1]`. -/
theorem qspReflect_chebyshev {d : ℕ} {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    let φ : Fin d → ℝ := fun i => if (i : ℕ) = 0 then (1 - (d : ℝ)) * Real.pi / 2 else Real.pi / 2
    qspReflect φ x false false = (Polynomial.Chebyshev.T ℂ d).eval (x : ℂ) := by
  cases d with
  | zero => simp [Polynomial.Chebyshev.T_zero]
  | succ m =>
      intro φ
      let φ_lift : Fin (m + 1) → ℝ := fun i =>
        if (i : ℕ) = 0 then (((m + 1 : ℕ) : ℝ) - 1) * Real.pi / 2 else -Real.pi / 2
      have hneg : φ = -φ_lift := by
        ext i; dsimp [φ, φ_lift]; split_ifs <;> ring
      have hTreal : star ((Polynomial.Chebyshev.T ℂ (m + 1)).eval (x : ℂ)) =
          (Polynomial.Chebyshev.T ℂ (m + 1)).eval (x : ℂ) := by
        rw [← Polynomial.Chebyshev.map_T Complex.ofRealHom (m + 1), ← Complex.ofRealHom_eq_coe,
          Polynomial.eval_map_apply, Complex.ofRealHom_eq_coe, Complex.star_def,
          Complex.conj_ofReal]
      have hlift := qspReflect_of_qspUnitary (Nat.succ_pos m) (fun _ => 0) x
      dsimp only at hlift
      simp only [zero_add] at hlift
      rw [hneg, qspReflect_neg,
        show φ_lift = fun i : Fin (m + 1) =>
          if (i : ℕ) = 0 then (((m + 1 : ℕ) : ℝ) - 1) * Real.pi / 2
          else 0 - Real.pi / 2 by
          ext i; dsimp [φ_lift]; split_ifs <;> ring,
        hlift, qspUnitary_zero (m + 1) hx]
      simpa using hTreal

/-- Boundary evaluation at `x ∈ {-1, 1}` of `qspReflect Φ x` ([GilyenSuLowWiebe2019],
Corollary 8, p. 13): `qspReflect Φ x false false = x ^ d * exp (i ∑ j, Φ j)`. -/
theorem qspReflect_boundary_pm_one :
    ∀ {d : ℕ} (Φ : Fin d → ℝ) {x : ℝ}, (x = 1 ∨ x = -1) →
      qspReflect Φ x false false = (x : ℂ) ^ d * Complex.exp (Complex.I * ∑ j, (Φ j : ℂ))
  | 0, _, _, _ => by simp
  | d + 1, Φ, x, hx => by
      have ih := qspReflect_boundary_pm_one (Fin.tail Φ) hx
      have hsq : Real.sqrt (1 - x ^ 2) = 0 := by rcases hx with rfl | rfl <;> norm_num
      have hR : qspR x = diagonal fun b => if b then -(x : ℂ) else (x : ℂ) := by
        ext a b; cases a <;> cases b <;> simp [qspR_apply, hsq]
      rw [qspReflect_succ, hR, Fin.sum_univ_succ]
      simp only [Matrix.mul_apply, Fintype.sum_bool, expIZ_apply, diagonal_apply, ↓reduceIte,
        Bool.false_eq_true, zero_mul, zero_add]
      rw [ih, pow_succ', mul_add, Complex.exp_add,
        show (∑ j, (Fin.tail Φ j : ℂ)) = ∑ i : Fin d, (Φ i.succ : ℂ) from rfl]
      ring

/-- Boundary evaluation at `x = 0` for any even `d` ([GilyenSuLowWiebe2019], Corollary 8,
p. 13). -/
theorem qspReflect_boundary_zero_of_even {d : ℕ} (hd : Even d) (Φ : Fin d → ℝ) :
    qspReflect Φ 0 false false =
      Complex.exp (-Complex.I * ∑ j : Fin d, ((-1 : ℝ) ^ ((j : ℕ) + 1) * Φ j : ℂ)) := by
  obtain ⟨m, rfl⟩ := even_iff_exists_two_mul.mp hd
  clear hd
  induction m with
  | zero => simp
  | succ m ih =>
      let he : Fin (2 * m + 2) ≃ Fin (2 * (m + 1)) := finCongr (by omega)
      let ψ : Fin (2 * m) → ℝ := fun j => Φ (he j.succ.succ)
      have hblk : expIZ (Φ 0) * qspR 0 * expIZ (Φ 1) * qspR 0 = expIZ (Φ 0 - Φ 1) := by
        ext a b; cases a <;> cases b <;>
          simp [Matrix.mul_apply, expIZ_apply, qspR_apply, ← Complex.exp_add] <;> ring_nf
      have hstep : qspReflect Φ 0 = expIZ (Φ 0 - Φ 1) * qspReflect ψ 0 := by
        have ht : Fin.tail (Fin.tail Φ) = ψ := by ext j; rfl
        rw [qspReflect_succ, qspReflect_succ, show (Fin.tail Φ) 0 = Φ 1 from rfl, ht]
        simp only [← Matrix.mul_assoc] at hblk ⊢; rw [hblk]
      have h00 : (expIZ (Φ 0 - Φ 1) * qspReflect ψ 0) false false =
          Complex.exp (Complex.I * ((Φ 0 - Φ 1 : ℝ) : ℂ)) * qspReflect ψ 0 false false := by
        simp [Matrix.mul_apply]
      rw [hstep, h00, ih ψ, ← Complex.exp_add]
      congr 1
      rw [← he.sum_comp, Fin.sum_univ_succ, Fin.sum_univ_succ]
      have hsum : (∑ j : Fin (2 * m),
          ((-1 : ℝ) ^ ((he j.succ.succ : ℕ) + 1) * Φ (he j.succ.succ) : ℂ)) =
          ∑ j : Fin (2 * m), ((-1 : ℝ) ^ ((j : ℕ) + 1) * ψ j : ℂ) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        have hj : (he j.succ.succ : ℕ) = (j : ℕ) + 2 := rfl
        dsimp only [ψ]
        rw [hj, pow_succ _ ((j : ℕ) + 2), pow_succ _ ((j : ℕ) + 1)]
        push_cast
        ring
      have h01 : (he 0 : Fin (2 * (m + 1))) = 0 ∧ (he (Fin.succ 0) : Fin (2 * (m + 1))) = 1 := by
        constructor <;> ext <;> simp [he, Nat.mod_eq_of_lt (by omega : 1 < 2 * (m + 1))]
      rw [hsum, h01.1, h01.2]
      have hv1 : (1 : Fin (2 * (m + 1))).val = 1 := Nat.mod_eq_of_lt (by omega : 1 < 2 * (m + 1))
      rw [Fin.val_zero, hv1]; push_cast; ring

end ChebyshevQSP

/-! ### Full `SU(2)` QSP Characterization (Theorem 3) -/

section Theorem3

/-- Target `SU(2)` matrix `[[P(x), i Q(x) √(1-x²)], [i Q*(x) √(1-x²), P*(x)]]`
([GilyenSuLowWiebe2019], Eq. (3), p. 8). -/
@[expose] noncomputable def qspMatrix (P Q : Polynomial ℂ) (x : ℝ) : Matrix Bool Bool ℂ :=
  of fun a b => match a, b with
    | false, false => P.eval (x : ℂ)
    | false, true  => Complex.I * Q.eval (x : ℂ) * (Real.sqrt (1 - x ^ 2) : ℂ)
    | true,  false => Complex.I * (starPoly Q).eval (x : ℂ) * (Real.sqrt (1 - x ^ 2) : ℂ)
    | true,  true  => (starPoly P).eval (x : ℂ)

private lemma qspMatrix_step_eq (P Q : Polynomial ℂ) (φ : ℝ) {x : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    let z := Complex.exp (Complex.I * φ)
    qspMatrix P Q x * qspW x * expIZ φ =
      qspMatrix (C z * (X * P - (1 - X ^ 2) * Q)) (C (star z) * (P + X * Q)) x := by
  have h1x : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hsqrt : (Real.sqrt (1 - x ^ 2) : ℂ) ^ 2 = 1 - (x : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt h1x]; push_cast; ring
  ext a b
  cases a <;> cases b <;>
    simp only [qspMatrix, Matrix.mul_apply, Fintype.sum_bool, Matrix.of_apply, qspW_apply,
      expIZ_apply, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, mul_zero, add_zero, zero_add,
      eval_mul, eval_C, eval_add, eval_sub, eval_X, eval_one, eval_pow, starPoly_eval_ofReal,
      Complex.star_def, map_mul, map_add, map_sub, map_one, map_pow, map_neg, Complex.conj_ofReal,
      Complex.conj_I, ← Complex.exp_conj, neg_mul, neg_neg]
  · linear_combination Q.eval (x : ℂ) * Complex.exp (Complex.I * φ) *
      ((Real.sqrt (1 - x ^ 2) : ℂ) ^ 2 * Complex.I_sq - hsqrt)
  · ring
  · ring
  · linear_combination (starRingEnd ℂ) (Q.eval (x : ℂ)) * Complex.exp (-(Complex.I * φ)) *
      ((Real.sqrt (1 - x ^ 2) : ℂ) ^ 2 * Complex.I_sq - hsqrt)

/-- Forward direction of [GilyenSuLowWiebe2019], Theorem 3 (pp. 8–9): every `qspUnitary Φ`
has the polynomial form `(P, Q)` satisfying conditions `(i)–(iii)`. -/
theorem exists_polynomials_of_qspUnitary :
    ∀ {k : ℕ} (Φ : Fin (k + 1) → ℝ),
      ∃ P Q : Polynomial ℂ,
        P.degree ≤ (k : ℕ) ∧ Q.degree < (k : ℕ) ∧
        HasParity P k ∧ HasParity Q (k + 1) ∧
        (∀ x ∈ Set.Icc (-1 : ℝ) 1,
          ‖P.eval (x : ℂ)‖ ^ 2 + (1 - x ^ 2) * ‖Q.eval (x : ℂ)‖ ^ 2 = 1) ∧
        (∀ x ∈ Set.Icc (-1 : ℝ) 1, qspUnitary Φ x = qspMatrix P Q x)
  | 0, Φ => by
      refine ⟨C (Complex.exp (Complex.I * Φ 0)), 0, by simp, by simp, HasParity.const _,
        HasParity.zero _, fun x _ => by simp, fun x _ => ?_⟩
      ext a b; cases a <;> cases b <;> simp [qspMatrix, expIZ_apply, ← Complex.exp_conj]
  | k + 1, Φ => by
      obtain ⟨P₀, Q₀, hP₀, hQ₀, hparP₀, hparQ₀, _, hmat₀⟩ :=
        exists_polynomials_of_qspUnitary (Fin.init Φ)
      set φ := Φ (Fin.last (k + 1))
      set z := Complex.exp (Complex.I * φ)
      set P₁ : Polynomial ℂ := C z * (X * P₀ - (1 - X ^ 2) * Q₀)
      set Q₁ : Polynomial ℂ := C (star z) * (P₀ + X * Q₀)
      have hP₀n : P₀.natDegree ≤ k := Polynomial.natDegree_le_of_degree_le hP₀
      have hdegP₁ : P₁.degree ≤ ((k + 1 : ℕ) : WithBot ℕ) := by
        have h1 : (X * P₀).natDegree ≤ k + 1 :=
          Polynomial.natDegree_mul_le.trans (by rw [Polynomial.natDegree_X]; omega)
        have h2 : ((1 - X ^ 2) * Q₀).natDegree ≤ k + 1 := by
          by_cases hQ0 : Q₀ = 0
          · simp [hQ0]
          · have hk : 1 ≤ k := Nat.pos_of_ne_zero fun h0 => by
              subst h0; exact hQ0 (Polynomial.degree_eq_bot.mp (Nat.WithBot.lt_zero_iff.mp hQ₀))
            have hQ₀n := Polynomial.natDegree_le_pred_of_degree_lt hQ₀
            have h1x : (1 - X ^ 2 : Polynomial ℂ).natDegree ≤ 2 := by compute_degree!
            exact Polynomial.natDegree_mul_le.trans (by omega)
        exact Polynomial.degree_le_natDegree.trans (by
          exact_mod_cast (Polynomial.natDegree_C_mul_le _ _).trans
            ((Polynomial.natDegree_sub_le _ _).trans (max_le h1 h2)))
      have hdegQ₁ : Q₁.degree < ((k + 1 : ℕ) : WithBot ℕ) := by
        have hXQ : (X * Q₀).degree < ((k + 1 : ℕ) : WithBot ℕ) := by
          rw [mul_comm]
          exact (Polynomial.degree_mul_lt_add_of_lt_of_le hQ₀
            (le_of_eq Polynomial.degree_X)).trans_eq (by exact_mod_cast (by omega : k + 1 = k + 1))
        dsimp only [Q₁]; rw [Polynomial.C_mul']
        exact (Polynomial.degree_smul_le _ _).trans_lt ((Polynomial.degree_add_le _ _).trans_lt
          (max_lt (lt_of_le_of_lt hP₀ (by exact_mod_cast Nat.lt_succ_self k)) hXQ))
      have hpar1X2 : HasParity (1 - X ^ 2 : Polynomial ℂ) 0 := HasParity.one.sub hasParity_X_sq
      refine ⟨P₁, Q₁, hdegP₁, hdegQ₁,
        HasParity.C_mul z ((HasParity.X.mul hparP₀).mod_two (by omega) |>.sub
          ((hpar1X2.mul hparQ₀).mod_two (by omega))),
        HasParity.C_mul (star z) (hparP₀.mod_two (by omega) |>.add
          ((HasParity.X.mul hparQ₀).mod_two (by omega))),
        fun x hx => ?_, fun x hx => ?_⟩
      · have hunit := qspUnitary_mem_unitaryGroup Φ hx
        rw [qspUnitary_succ_right, hmat₀ x hx, qspMatrix_step_eq P₀ Q₀ φ hx] at hunit
        have hcol' : (qspMatrix P₁ Q₁ x * (qspMatrix P₁ Q₁ x)ᴴ) false false = 1 :=
          congrFun (congrFun (mem_unitaryGroup_iff.mp hunit) false) false
        have hcol := congrArg Complex.re hcol'
        simp only [Matrix.mul_apply, Fintype.sum_bool, conjTranspose_apply, qspMatrix,
          Matrix.of_apply, starPoly_eval_ofReal, Complex.one_re, Complex.add_re, Complex.mul_re,
          Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.I_re,
          Complex.I_im, Complex.ofReal_re, Complex.ofReal_im] at hcol
        nlinarith [Complex.normSq_eq_norm_sq (P₁.eval (x : ℂ)),
          Complex.normSq_eq_norm_sq (Q₁.eval (x : ℂ)),
          Complex.normSq_apply (P₁.eval (x : ℂ)), Complex.normSq_apply (Q₁.eval (x : ℂ)),
          Real.sq_sqrt (by nlinarith [hx.1, hx.2] : 0 ≤ 1 - x ^ 2)]
      · rw [qspUnitary_succ_right, hmat₀ x hx, qspMatrix_step_eq P₀ Q₀ φ hx]

private lemma exp_I_mul_star_exp_I (φ : ℝ) :
    Complex.exp (Complex.I * φ) * star (Complex.exp (Complex.I * φ)) = 1 := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, mul_comm Complex.I,
    Complex.norm_exp_ofReal_mul_I]
  norm_num

private lemma exists_unit_peel_angle (a b : ℂ) (h : ‖a‖ = ‖b‖) :
    ∃ φ : ℝ, star (Complex.exp (Complex.I * φ)) * a = Complex.exp (Complex.I * φ) * b := by
  by_cases hb0 : b = 0
  · exact ⟨0, by simp [hb0, norm_eq_zero.mp (h.trans (by simp [hb0]))]⟩
  refine ⟨Complex.arg (a / b) / 2, ?_⟩
  set z := Complex.exp (Complex.I * (Complex.arg (a / b) / 2 : ℝ))
  have harg := Complex.norm_mul_exp_arg_mul_I (a / b)
  rw [norm_div, h, div_self (norm_ne_zero_iff.mpr hb0), Complex.ofReal_one, one_mul,
    mul_comm] at harg
  have h2z : z * z = a / b := by
    rw [show z * z = Complex.exp (Complex.I * Complex.arg (a / b)) by
      dsimp only [z]; rw [← Complex.exp_add]; congr 1; push_cast; ring, harg]
  calc star z * a = star z * (z * z * b) := by rw [h2z, div_mul_cancel₀ _ hb0]
    _ = (z * star z) * (z * b) := by ring
    _ = z * b := by rw [exp_I_mul_star_exp_I, one_mul]

private lemma qspPeel_top_norm_eq {d : ℕ} {P Q : Polynomial ℂ} (hPn : P.natDegree ≤ d + 1)
    (hQn : Q.natDegree ≤ d) (hid : P * starPoly P + (1 - X ^ 2) * (Q * starPoly Q) = 1) :
    ‖P.coeff (d + 1)‖ = ‖Q.coeff d‖ := by
  have hP2 := (Cslib.ForMathlib.Polynomial.natDegree_mul_le_and_coeff hPn
    ((starPoly_natDegree P).le.trans hPn)).2
  have hQQ := Cslib.ForMathlib.Polynomial.natDegree_mul_le_and_coeff hQn
    ((starPoly_natDegree Q).le.trans hQn)
  have hQ2 := (Cslib.ForMathlib.Polynomial.natDegree_mul_le_and_coeff
    (show (1 - X ^ 2 : Polynomial ℂ).natDegree ≤ 2 by compute_degree!) hQQ.1).2
  have hcoeff := congrArg (fun R : Polynomial ℂ => (R.coeff (d + 1 + (d + 1))).re) hid
  rw [show 2 + (d + d) = d + 1 + (d + 1) by omega, hQQ.2] at hQ2
  have hc1 : (1 : Polynomial ℂ).coeff (d + 1 + (d + 1)) = 0 := by simp [Polynomial.coeff_one]
  simp only [Polynomial.coeff_add, hP2, hQ2, hc1, show (1 - X ^ 2 : Polynomial ℂ).coeff 2 = -1 by
    compute_degree!, neg_one_mul, starPoly_coeff, Complex.star_def, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, Complex.add_re, Complex.neg_re, Complex.ofReal_re,
    Complex.zero_re] at hcoeff
  nlinarith [hcoeff, norm_nonneg (P.coeff (d + 1)), norm_nonneg (Q.coeff d)]

private lemma exists_qspPeel_step {d : ℕ} {P Q : Polynomial ℂ}
    (hP : P.degree ≤ (d + 1 : ℕ)) (hQ : Q.degree < ((d + 1 : ℕ) : WithBot ℕ))
    (hparP : HasParity P (d + 1)) (hparQ : HasParity Q (d + 2))
    (hid : P * starPoly P + (1 - X ^ 2) * (Q * starPoly Q) = 1) :
    ∃ (φ : ℝ) (P' Q' : Polynomial ℂ),
      P'.degree ≤ (d : ℕ) ∧ Q'.degree < (d : ℕ) ∧ HasParity P' d ∧ HasParity Q' (d + 1) ∧
      P' * starPoly P' + (1 - X ^ 2) * (Q' * starPoly Q') = 1 ∧
      ∀ x ∈ Set.Icc (-1 : ℝ) 1, qspMatrix P' Q' x * qspW x * expIZ φ = qspMatrix P Q x := by
  have hPn := Polynomial.natDegree_le_of_degree_le hP
  have hQn := Polynomial.natDegree_le_pred_of_degree_lt hQ
  obtain ⟨φ, htop⟩ := exists_unit_peel_angle (P.coeff (d + 1)) (Q.coeff d)
    (qspPeel_top_norm_eq hPn hQn hid)
  set z := Complex.exp (Complex.I * φ)
  have hCzz : C z * C (star z) = 1 := by rw [← map_mul, exp_I_mul_star_exp_I, map_one]
  set P' : Polynomial ℂ := C (star z) * (X * P) + C z * ((1 - X ^ 2) * Q)
  set Q' : Polynomial ℂ := C z * (X * Q) - C (star z) * P
  have hparP' : HasParity P' d :=
    (HasParity.C_mul (star z) ((HasParity.X.mul hparP).mod_two (by omega))).add
      (HasParity.C_mul z (((HasParity.one.sub hasParity_X_sq).mul hparQ).mod_two (by omega)))
  have hparQ' : HasParity Q' (d + 1) :=
    (HasParity.C_mul z ((HasParity.X.mul hparQ).mod_two (by omega))).sub
      (HasParity.C_mul (star z) (hparP.mod_two (by omega)))
  have hdegP' : P'.degree ≤ (d : ℕ) := Polynomial.degree_le_natDegree.trans (by
    exact_mod_cast Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm => by
      by_cases hmp : m % 2 ≠ d % 2
      · exact hparP' m hmp
      · rcases m with _ | _ | m'
        · omega
        · omega
        · rw [show P' = C (star z) * (X * P) + C z * (Q - X ^ 2 * Q) by dsimp [P']; ring,
            coeff_add, coeff_C_mul, coeff_C_mul, coeff_X_mul, coeff_sub, coeff_X_pow_mul]
          by_cases hmd : m' = d
          · rw [hmd, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : Q.natDegree < d + 2),
              zero_sub]
            linear_combination htop
          · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < m' + 1),
              Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : Q.natDegree < m' + 2),
              Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : Q.natDegree < m')])
  have hdegQ' : Q'.degree < (d : ℕ) := (Polynomial.degree_lt_iff_coeff_zero Q' d).mpr fun m hm => by
    by_cases hmp : m % 2 ≠ (d + 1) % 2
    · exact hparQ' m hmp
    · rcases m with _ | m'
      · omega
      · rw [show Q' = C z * (X * Q) - C (star z) * P by rfl, coeff_sub, coeff_C_mul, coeff_C_mul,
          coeff_X_mul]
        by_cases hmd : m' = d
        · rw [hmd]
          linear_combination -htop
        · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : Q.natDegree < m'),
            Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < m' + 1)]
  refine ⟨φ, P', Q', hdegP', hdegQ', hparP', hparQ', ?_, fun x hx => ?_⟩
  · rw [show P' * starPoly P' + (1 - X ^ 2) * (Q' * starPoly Q') =
      (C z * C (star z)) * ((X ^ 2 + (1 - X ^ 2)) * (P * starPoly P) +
        ((1 - X ^ 2) + X ^ 2) * ((1 - X ^ 2) * (Q * starPoly Q))) by
      simp only [P', Q', starPoly_add, starPoly_sub, starPoly_mul, starPoly_C, starPoly_X,
        starPoly_one, starPoly_pow, star_star]; ring, hCzz]
    linear_combination hid
  · rw [qspMatrix_step_eq P' Q' φ hx]
    congr 1
    · rw [show C z * (X * P' - (1 - X ^ 2) * Q') =
        (C z * C (star z)) * P by dsimp [P', Q']; ring, hCzz, one_mul]
    · rw [show C (star z) * (P' + X * Q') =
        (C z * C (star z)) * Q by dsimp [P', Q']; ring, hCzz, one_mul]

private lemma exists_qspUnitary_of_poly_id :
    ∀ {k : ℕ} {P Q : Polynomial ℂ},
      P.degree ≤ (k : ℕ) → Q.degree < (k : ℕ) → HasParity P k → HasParity Q (k + 1) →
      P * starPoly P + (1 - X ^ 2) * (Q * starPoly Q) = 1 →
      ∃ Φ : Fin (k + 1) → ℝ, ∀ x ∈ Set.Icc (-1 : ℝ) 1, qspUnitary Φ x = qspMatrix P Q x
  | 0, P, Q, hP, hQ, _, _, hid => by
      have hQ0 : Q = 0 := Polynomial.degree_eq_bot.mp (Nat.WithBot.lt_zero_iff.mp hQ)
      have hP0 : P = C (P.coeff 0) :=
        Polynomial.eq_C_of_natDegree_le_zero (Polynomial.natDegree_le_of_degree_le hP)
      have hc_norm : ‖P.coeff 0‖ = 1 := by
        have h1 := qspPair_norm_sq_eq_one_of_poly hid 1
        rw [hQ0, hP0] at h1
        simp only [eval_zero, eval_C, norm_zero, zero_pow (by norm_num : 2 ≠ 0), mul_zero,
          add_zero] at h1
        nlinarith [norm_nonneg (P.coeff 0)]
      set φ₀ := Complex.arg (P.coeff 0)
      have hc_eq : Complex.exp (Complex.I * φ₀) = P.coeff 0 := by
        have h := Complex.norm_mul_exp_arg_mul_I (P.coeff 0)
        rwa [hc_norm, Complex.ofReal_one, one_mul, mul_comm] at h
      have hc_star : Complex.exp (-Complex.I * φ₀) = star (P.coeff 0) := by
        rw [← hc_eq, Complex.star_def, ← Complex.exp_conj]; simp
      refine ⟨fun _ => φ₀, fun x _ => ?_⟩
      ext a b
      rw [hP0, hQ0]
      cases a <;> cases b
      · simpa [qspUnitary_zero_len, qspMatrix, expIZ_apply] using hc_eq
      · simp [qspUnitary_zero_len, qspMatrix, expIZ_apply]
      · simp [qspUnitary_zero_len, qspMatrix, expIZ_apply]
      · simpa [qspUnitary_zero_len, qspMatrix, expIZ_apply, neg_mul] using hc_star
  | d + 1, P, Q, hP, hQ, hparP, hparQ, hid => by
      obtain ⟨φ, P', Q', hdegP', hdegQ', hparP', hparQ', hid', hstep⟩ :=
        exists_qspPeel_step hP hQ hparP hparQ hid
      obtain ⟨Φ', hΦ'⟩ := exists_qspUnitary_of_poly_id hdegP' hdegQ' hparP' hparQ' hid'
      refine ⟨Fin.snoc Φ' φ, fun x hx => ?_⟩
      have hsnoc : qspUnitary (Fin.snoc Φ' φ) x = qspUnitary Φ' x * qspW x * expIZ φ := by
        rw [qspUnitary_succ_right]; congr 2 <;> [congr 1; simp]; ext i; simp
      rw [hsnoc, hΦ' x hx, hstep x hx]

/-- Backward direction of [GilyenSuLowWiebe2019], Theorem 3 (pp. 8–9): every `(P, Q)` satisfying
`(i)–(iii)` is realized by some `Φ : Fin (k + 1) → ℝ`. -/
theorem exists_qspUnitary_of_polynomials {k : ℕ} {P Q : Polynomial ℂ}
    (hP : P.degree ≤ (k : ℕ)) (hQ : Q.degree < (k : ℕ))
    (hparP : HasParity P k) (hparQ : HasParity Q (k + 1))
    (hnorm : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      ‖P.eval (x : ℂ)‖ ^ 2 + (1 - x ^ 2) * ‖Q.eval (x : ℂ)‖ ^ 2 = 1) :
    ∃ Φ : Fin (k + 1) → ℝ, ∀ x ∈ Set.Icc (-1 : ℝ) 1, qspUnitary Φ x = qspMatrix P Q x :=
  exists_qspUnitary_of_poly_id hP hQ hparP hparQ (qspPair_poly_of_Icc hnorm)

/-- **Full `SU(2)` QSP characterization** ([GilyenSuLowWiebe2019], Theorem 3, pp. 8–9):
there exists `Φ : Fin (k + 1) → ℝ` with `qspUnitary Φ x = qspMatrix P Q x` for all `x ∈ [-1, 1]`
iff `P.degree ≤ k`, `Q.degree < k`, `HasParity P k`, `HasParity Q (k + 1)`, and
`‖P(x)‖^2 + (1 - x^2) ‖Q(x)‖^2 = 1` on `[-1, 1]`. -/
theorem qspUnitary_iff_polynomials {k : ℕ} (P Q : Polynomial ℂ) :
    (∃ Φ : Fin (k + 1) → ℝ, ∀ x ∈ Set.Icc (-1 : ℝ) 1, qspUnitary Φ x = qspMatrix P Q x) ↔
      P.degree ≤ (k : ℕ) ∧ Q.degree < (k : ℕ) ∧
      HasParity P k ∧ HasParity Q (k + 1) ∧
      ∀ x ∈ Set.Icc (-1 : ℝ) 1,
        ‖P.eval (x : ℂ)‖ ^ 2 + (1 - x ^ 2) * ‖Q.eval (x : ℂ)‖ ^ 2 = 1 := by
  constructor
  · rintro ⟨Φ, hΦ⟩
    obtain ⟨P', Q', hP', hQ', hparP', hparQ', hnorm', hmat'⟩ :=
      exists_polynomials_of_qspUnitary Φ
    have hPeq : P' = P := by
      apply Polynomial.eq_of_infinite_eval_eq
      refine ((Set.Icc_infinite (by norm_num : (-1 : ℝ) < 1)).image
        Complex.ofReal_injective.injOn).mono ?_
      rintro z ⟨x, hx, rfl⟩
      have h := congrFun (congrFun ((hmat' x hx).symm.trans (hΦ x hx)) false) false
      simpa [qspMatrix] using h
    have hQeq : Q' = Q := by
      apply Polynomial.eq_of_infinite_eval_eq
      refine ((Set.Ioo_infinite (by norm_num : (-1 : ℝ) < 1)).image
        Complex.ofReal_injective.injOn).mono ?_
      rintro z ⟨x, hx, rfl⟩
      have hx_cc : x ∈ Set.Icc (-1 : ℝ) 1 := ⟨hx.1.le, hx.2.le⟩
      have h := congrFun (congrFun ((hmat' x hx_cc).symm.trans (hΦ x hx_cc)) false) true
      simp only [qspMatrix, Matrix.of_apply] at h
      have hpos : 0 < Real.sqrt (1 - x ^ 2) := Real.sqrt_pos.mpr (by nlinarith [hx.1, hx.2])
      exact mul_left_cancel₀ Complex.I_ne_zero
        (mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr hpos.ne') h)
    subst hPeq; subst hQeq
    exact ⟨hP', hQ', hparP', hparQ', hnorm'⟩
  · rintro ⟨hP, hQ, hparP, hparQ, hnorm⟩
    exact exists_qspUnitary_of_polynomials hP hQ hparP hparQ hnorm

end Theorem3

/-! ### Reflection QSP Realization and Real QSP (Corollaries 8 and 10) -/

section Corollaries8And10

/-- Single-polynomial reflection QSP ([GilyenSuLowWiebe2019], Corollary 8, pp. 12–13):
every polynomial `P ∈ ℂ[X]` of degree `≤ d` (`1 ≤ d`) satisfying the Theorem 4 conditions is
realized as the `(false, false)` entry of `qspReflect Φ x` on `[-1, 1]` for some phase sequence
`Φ : Fin d → ℝ`, with explicit boundary phases at `±1` and `0`. -/
theorem exists_qspReflect_of_P {d : ℕ} (hd : 1 ≤ d) (P : Polynomial ℂ) (hP_deg : P.natDegree ≤ d)
    (hP_par : HasParity P d) (hP_le : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ‖P.eval (x : ℂ)‖ ≤ 1)
    (hP_ge : ∀ x : ℝ, 1 ≤ |x| → 1 ≤ ‖P.eval (x : ℂ)‖)
    (hP_imag : Even d → ∀ x : ℝ, 1 ≤ ‖P.eval (Complex.I * (x : ℂ))‖) :
    ∃ Φ : Fin d → ℝ,
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, qspReflect Φ x false false = P.eval (x : ℂ)) ∧
      (∀ x : ℝ, (x = 1 ∨ x = -1) →
        P.eval (x : ℂ) = (x : ℂ) ^ d * Complex.exp (Complex.I * ∑ j, (Φ j : ℂ))) ∧
      (Even d → P.eval 0 =
        Complex.exp (-Complex.I * ∑ j : Fin d, ((-1 : ℝ) ^ ((j : ℕ) + 1) * Φ j : ℂ))) := by
  obtain ⟨Q, hQ_deg, hQ_par, hid⟩ := exists_Q_of_P d P hP_deg hP_par hP_le hP_ge hP_imag
  have hP_deg' : P.degree ≤ (d : ℕ) :=
    Polynomial.degree_le_natDegree.trans (Nat.cast_le.mpr hP_deg)
  obtain ⟨Φ₀, hΦ₀⟩ := exists_qspUnitary_of_polynomials hP_deg' hQ_deg hP_par hQ_par
    fun x _ => qspPair_norm_sq_eq_one_of_poly hid x
  let φ : Fin d → ℝ := fun i =>
    if (i : ℕ) = 0 then Φ₀ 0 + Φ₀ (Fin.last d) + ((d : ℝ) - 1) * Real.pi / 2
    else Φ₀ i.castSucc - Real.pi / 2
  have hrealize : ∀ x ∈ Set.Icc (-1 : ℝ) 1, qspReflect φ x false false = P.eval (x : ℂ) :=
    fun x hx => by
      have hlift := qspReflect_of_qspUnitary hd Φ₀ x
      have hU := congrFun (congrFun (hΦ₀ x hx) false) false
      dsimp only [φ]; dsimp only at hlift
      exact hlift.trans hU
  refine ⟨φ, hrealize, fun x hx => ?_, fun hd_ev => ?_⟩
  · have hx_cc : x ∈ Set.Icc (-1 : ℝ) 1 := by
      rcases hx with rfl | rfl <;> exact ⟨by norm_num, by norm_num⟩
    rw [← hrealize x hx_cc, qspReflect_boundary_pm_one φ hx]
  · have h0 := hrealize 0 ⟨by norm_num, by norm_num⟩
    simp only [Complex.ofReal_zero] at h0
    rw [← h0, qspReflect_boundary_zero_of_even hd_ev φ]

/-- Real reflection QSP ([GilyenSuLowWiebe2019], Corollary 10, p. 14): every real polynomial
`P_R ∈ ℝ[X]` of degree `≤ d` (`1 ≤ d`) with parity `d mod 2` and `|P_R(x)| ≤ 1` on `[-1, 1]`
equals `rePoly P` for a Corollary 8 complex QSP polynomial `P` realized by some `Φ : Fin d → ℝ`
on `[-1, 1]`. -/
theorem exists_qspReflect_of_real {d : ℕ} (hd : 1 ≤ d) (P_R : Polynomial ℝ)
    (hP_deg : P_R.natDegree ≤ d) (hP_par : HasParity P_R d)
    (hP_le : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |P_R.eval x| ≤ 1) :
    ∃ P : Polynomial ℂ, ∃ Φ : Fin d → ℝ,
      P.natDegree ≤ d ∧ HasParity P d ∧ rePoly P = P_R ∧
        (∀ x ∈ Set.Icc (-1 : ℝ) 1, qspReflect Φ x false false = P.eval (x : ℂ)) ∧
        (∀ x ∈ Set.Icc (-1 : ℝ) 1, (qspReflect Φ x false false).re = P_R.eval x) := by
  have hQ0_deg : (0 : Polynomial ℝ).degree < (d : WithBot ℕ) := WithBot.bot_lt_coe d
  have hle : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      P_R.eval x ^ 2 + (1 - x ^ 2) * (0 : Polynomial ℝ).eval x ^ 2 ≤ 1 := fun x hx => by
    simp only [eval_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      add_zero]
    nlinarith [abs_le.mp (hP_le x hx)]
  obtain ⟨P, Q, hP_c_deg, hQ_c_deg, hP_c_par, hQ_c_par, hid, hreP, _⟩ :=
    exists_complex_qsp_of_real d P_R 0 hP_deg hQ0_deg hP_par (HasParity.zero (d + 1)) hle
  obtain ⟨_, _, hP_cond1, hP_cond2, hP_cond3⟩ :=
    (exists_Q_iff_of_P d P).mp ⟨hP_c_deg, hP_c_par, Q, hQ_c_deg, hQ_c_par, hid⟩
  obtain ⟨Φ, hΦ, _, _⟩ :=
    exists_qspReflect_of_P hd P hP_c_deg hP_c_par hP_cond1 hP_cond2 hP_cond3
  refine ⟨P, Φ, hP_c_deg, hP_c_par, hreP, hΦ, fun x hx => ?_⟩
  rw [hΦ x hx, rePoly_eq_iff_re_eval.mp hreP x]

end Corollaries8And10

end Cslib.Quantum.QSVT
