/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Quantum.Hadamard
public import CslibFrontier.Foundations.Quantum.QSVT.BlockEncoding
public import CslibFrontier.Foundations.Quantum.QSVT.QSPPolynomials
public import CslibFrontier.Foundations.Quantum.QSVT.QuantumSignalProcessing
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.UnitaryGroup
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Spectral
import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantum Singular Value Transformation (QSVT)

This module formalizes orthogonal projectors (`OrthogonalProj`), singular value transformations
`svTransformOdd` and `svTransformEven` ([GilyenSuLowWiebe2019], Definition 16, p. 18), alternating
phase sequences `altPhaseSeq` (Definition 15, p. 17), Jordan-subspace QSVT (**Theorem 17**, p. 18),
real-polynomial QSVT via linear combination of `±Φ` (**Corollary 18**, p. 19), and block-encoding
extraction (`blockExtract_altPhaseSeq_odd`, `blockExtract_altPhaseSeq_even`).

## Main definitions

* `Cslib.Quantum.QSVT.OrthogonalProj`: orthogonal projector `Π : Matrix ι ι ℂ` with `Πᴴ = Π` and
  `Π * Π = Π`.
* `Cslib.Quantum.QSVT.projReflect`, `Cslib.Quantum.QSVT.phaseOp`: reflection `2Π - I` and
  projector-controlled phase operator `e^{i φ (2Π - I)}`.
* `Cslib.Quantum.QSVT.singularValue`: nonnegative `i`-th singular value `√(λ_i(Aᴴ * A))`.
* `Cslib.Quantum.QSVT.svTransformEven`, `Cslib.Quantum.QSVT.svTransformOdd`: even and odd
  singular value transformations ([GilyenSuLowWiebe2019], Definition 16, p. 18).
* `Cslib.Quantum.QSVT.altPhaseSeq`: alternating phase modulation sequence `U_Φ`
  ([GilyenSuLowWiebe2019], Definition 15, p. 17).
* `Cslib.Quantum.QSVT.qspRealCtrlU`: controlled alternating phase sequence
  `|0⟩⟨0| ⊗ U_Φ + |1⟩⟨1| ⊗ U_{-Φ}` ([GilyenSuLowWiebe2019], Corollary 18, p. 19).

## Main results

* `Cslib.Quantum.QSVT.l2_opNorm_svTransformEven_le`,
  `Cslib.Quantum.QSVT.l2_opNorm_svTransformOdd_le`: `L2Operator`-norm bounds for singular value
  transformations on `[0, R]`.
* `Cslib.Quantum.QSVT.svTransformEven_polynomial`, `Cslib.Quantum.QSVT.svTransformOdd_polynomial`:
  agreement of polynomial QSVT with `Polynomial.aeval (Aᴴ * A) Q` and
  `A * Polynomial.aeval (Aᴴ * A) Q`.
* `Cslib.Quantum.QSVT.proj_altPhaseSeq_odd_of_qspReflect`,
  `Cslib.Quantum.QSVT.proj_altPhaseSeq_even_of_qspReflect`: Jordan-subspace QSVT reduction
  ([GilyenSuLowWiebe2019], Theorem 17, p. 18).
* `Cslib.Quantum.QSVT.exists_altPhaseSeq_odd`, `Cslib.Quantum.QSVT.exists_altPhaseSeq_even`,
  `Cslib.Quantum.QSVT.exists_altPhaseSeq_of_real`: uniform phase existence for complex and real QSVT
  polynomials ([GilyenSuLowWiebe2019], Theorem 17 and Corollary 18, pp. 18–20).
* `Cslib.Quantum.QSVT.blockExtract_altPhaseSeq_odd`,
  `Cslib.Quantum.QSVT.blockExtract_altPhaseSeq_even`: ancilla block extraction of alternating phase
  sequences.

## References

* [A. Gilyén, Y. Su, G. H. Low, N. Wiebe, *Quantum singular value transformation and beyond:
  exponential improvements for quantum matrix arithmetics*][GilyenSuLowWiebe2019], §3.2–§3.3.
-/

@[expose] public section

namespace Cslib.Quantum.QSVT

open Matrix Finset
open scoped BigOperators Kronecker Matrix.Norms.L2Operator

/-! ### Orthogonal Projectors and Projector-Controlled Phase Operators -/

/-- Orthogonal projector `Π : Matrix ι ι ℂ` (`Πᴴ = Π` and `Π * Π = Π`). -/
@[ext]
structure OrthogonalProj (ι : Type*) [Fintype ι] where
  /-- Underlying matrix of the orthogonal projector. -/
  toMatrix : Matrix ι ι ℂ
  /-- Hermiticity `Πᴴ = Π`. -/
  hermitian : toMatrix.IsHermitian
  /-- Idempotency `Π * Π = Π`. -/
  idem : toMatrix * toMatrix = toMatrix

namespace OrthogonalProj

/-- The zero projector `0 : OrthogonalProj ι`. -/
def zero (ι : Type*) [Fintype ι] : OrthogonalProj ι where
  toMatrix := 0
  hermitian := isHermitian_zero
  idem := mul_zero 0

@[simp]
theorem toMatrix_conjTranspose {ι : Type*} [Fintype ι] (P : OrthogonalProj ι) :
    P.toMatrixᴴ = P.toMatrix :=
  P.hermitian.eq

section Decidable

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The identity projector `1 : OrthogonalProj ι`. -/
def one (ι : Type*) [Fintype ι] [DecidableEq ι] : OrthogonalProj ι where
  toMatrix := 1
  hermitian := isHermitian_one
  idem := one_mul 1

/-- Orthogonal complement `I - Π` of an orthogonal projector `Π`. -/
def comp (P : OrthogonalProj ι) : OrthogonalProj ι where
  toMatrix := 1 - P.toMatrix
  hermitian := isHermitian_one.sub P.hermitian
  idem := by simp only [Matrix.mul_sub, Matrix.sub_mul, one_mul, mul_one, P.idem]; abel

/-- Ancilla projector `|k₀⟩⟨k₀| ⊗ I` on register `κ × ι`. -/
noncomputable def ancilla {κ : Type*} [Fintype κ] [DecidableEq κ] (k₀ : κ) :
    OrthogonalProj (κ × ι) where
  toMatrix := ancillaProj k₀
  hermitian := ancillaProj_isHermitian k₀
  idem := ancillaProj_mul_self k₀

@[simp]
theorem comp_toMatrix (P : OrthogonalProj ι) : P.comp.toMatrix = 1 - P.toMatrix := rfl

theorem mul_comp (P : OrthogonalProj ι) : P.toMatrix * P.comp.toMatrix = 0 := by
  simp only [comp_toMatrix, Matrix.mul_sub, mul_one, P.idem, sub_self]

theorem comp_mul (P : OrthogonalProj ι) : P.comp.toMatrix * P.toMatrix = 0 := by
  simp only [comp_toMatrix, Matrix.sub_mul, one_mul, P.idem, sub_self]

theorem l2_opNorm_le_one (P : OrthogonalProj ι) : ‖P.toMatrix‖ ≤ 1 :=
  IsStarProjection.norm_le ⟨P.idem, P.hermitian.isSelfAdjoint⟩

end Decidable

end OrthogonalProj

section PhaseOp

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Reflection `2Π - I` associated with an orthogonal projector `Π`. -/
def projReflect (P : OrthogonalProj ι) : Matrix ι ι ℂ :=
  (2 : ℂ) • P.toMatrix - 1

theorem projReflect_isHermitian (P : OrthogonalProj ι) : (projReflect P).IsHermitian := by
  ext i j
  have h := P.hermitian.apply i j
  simp only [projReflect, conjTranspose_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, star_sub, star_mul, star_one, star_ite, star_zero]
  rw [show star (2 : ℂ) = 2 by norm_num, h]
  simp only [eq_comm]; ring

@[simp]
theorem projReflect_mul_self (P : OrthogonalProj ι) : projReflect P * projReflect P = 1 := by
  have h22 : (2 : ℂ) • P.toMatrix * ((2 : ℂ) • P.toMatrix) = (4 : ℂ) • P.toMatrix := by
    rw [smul_mul_assoc, mul_smul_comm, P.idem, smul_smul]; norm_num
  have h4 : (2 : ℂ) • P.toMatrix + (2 : ℂ) • P.toMatrix = (4 : ℂ) • P.toMatrix := by
    rw [← add_smul]; norm_num
  rw [projReflect, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, h22, mul_one, one_mul, one_mul]
  calc (4 : ℂ) • P.toMatrix - (2 : ℂ) • P.toMatrix - ((2 : ℂ) • P.toMatrix - 1)
      = (4 : ℂ) • P.toMatrix - ((2 : ℂ) • P.toMatrix + (2 : ℂ) • P.toMatrix) + 1 := by abel
    _ = 1 := by rw [h4]; abel

theorem projReflect_mem_unitaryGroup (P : OrthogonalProj ι) : projReflect P ∈ unitaryGroup ι ℂ :=
  (projReflect_isHermitian P).mem_unitaryGroup_of_mul_self (projReflect_mul_self P)

/-- Projector-controlled phase operator `e^{i φ (2Π - I)} = e^{i φ} Π + e^{-i φ} (I - Π)`. -/
noncomputable def phaseOp (P : OrthogonalProj ι) (φ : ℝ) : Matrix ι ι ℂ :=
  Complex.exp (Complex.I * φ) • P.toMatrix + Complex.exp (-Complex.I * φ) • P.comp.toMatrix

theorem phaseOp_add (P : OrthogonalProj ι) (φ ψ : ℝ) :
    phaseOp P φ * phaseOp P ψ = phaseOp P (φ + ψ) := by
  simp only [phaseOp, Matrix.mul_add, Matrix.add_mul, smul_mul_assoc, mul_smul_comm, P.idem,
    P.comp.idem, OrthogonalProj.mul_comp, OrthogonalProj.comp_mul, smul_zero, add_zero, zero_add,
    smul_smul, ← Complex.exp_add]
  congr 2 <;> congr 1 <;> push_cast <;> ring

@[simp]
theorem phaseOp_zero (P : OrthogonalProj ι) : phaseOp P 0 = 1 := by
  simp only [phaseOp, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul,
    OrthogonalProj.comp_toMatrix]
  abel

@[simp]
theorem conjTranspose_phaseOp (P : OrthogonalProj ι) (φ : ℝ) :
    (phaseOp P φ)ᴴ = phaseOp P (-φ) := by
  have h1 : star (Complex.exp (Complex.I * φ)) = Complex.exp (-Complex.I * φ) := by
    rw [Complex.star_def, ← Complex.exp_conj]; simp
  have h2 : star (Complex.exp (-Complex.I * φ)) = Complex.exp (Complex.I * φ) := by
    rw [Complex.star_def, ← Complex.exp_conj]; simp
  simp only [phaseOp, conjTranspose_add, conjTranspose_smul, OrthogonalProj.toMatrix_conjTranspose,
    Complex.ofReal_neg, mul_neg]
  rw [show -(Complex.I * (φ : ℂ)) = -Complex.I * φ by ring, h1, h2,
    show -(-Complex.I * (φ : ℂ)) = Complex.I * φ by ring]

theorem phaseOp_mem_unitaryGroup (P : OrthogonalProj ι) (φ : ℝ) :
    phaseOp P φ ∈ unitaryGroup ι ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_phaseOp, phaseOp_add,
    add_neg_cancel, phaseOp_zero]

theorem phaseOp_mul_proj (P : OrthogonalProj ι) (φ : ℝ) :
    phaseOp P φ * P.toMatrix = Complex.exp (Complex.I * φ) • P.toMatrix := by
  simp only [phaseOp, Matrix.add_mul, smul_mul_assoc, P.idem, OrthogonalProj.comp_mul, smul_zero,
    add_zero]

theorem phaseOp_mul_comp (P : OrthogonalProj ι) (φ : ℝ) :
    phaseOp P φ * P.comp.toMatrix = Complex.exp (-Complex.I * φ) • P.comp.toMatrix := by
  simp only [phaseOp, Matrix.add_mul, smul_mul_assoc, OrthogonalProj.mul_comp, smul_zero,
    P.comp.idem, zero_add]

end PhaseOp

/-! ### Singular Value Transformations (`svTransformEven`, `svTransformOdd`) -/

section SVTransform

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- Nonnegative `i`-th singular value `σ_i = √(λ_i(Aᴴ * A))` of `A : Matrix m n ℂ`. -/
noncomputable def singularValue (A : Matrix m n ℂ) (i : n) : ℝ :=
  Real.sqrt ((isHermitian_conjTranspose_mul_self A).eigenvalues i)

/-- Singular values of `A` lie in `[0, R]` whenever `‖A‖ ≤ R`. -/
theorem singularValue_mem_Icc {A : Matrix m n ℂ} {R : ℝ} (hA : ‖A‖ ≤ R) (i : n) :
    singularValue A i ∈ Set.Icc 0 R := by
  have hH := isHermitian_conjTranspose_mul_self A
  have hle : |hH.eigenvalues i| ≤ ‖A‖ ^ 2 := by
    have h1 := Cslib.ForMathlib.Matrix.IsHermitian.abs_eigenvalues_le_opNorm hH i
    change |hH.eigenvalues i| ≤ ‖Aᴴ * A‖ at h1
    rwa [Matrix.l2_opNorm_conjTranspose_mul_self, ← sq] at h1
  refine ⟨Real.sqrt_nonneg _, ?_⟩
  rw [singularValue, ← Real.sqrt_sq ((norm_nonneg A).trans hA)]
  exact Real.sqrt_le_sqrt
    ((le_abs_self _).trans (hle.trans (pow_le_pow_left₀ (norm_nonneg _) hA 2)))

/-- Even singular value transformation `f^{(SV,even)}(A) = V diag(f(σ_i)) Vᴴ`
([GilyenSuLowWiebe2019], Definition 16, p. 18). -/
noncomputable def svTransformEven (f : ℝ → ℂ) (A : Matrix m n ℂ) : Matrix n n ℂ :=
  let hH := isHermitian_conjTranspose_mul_self A
  (hH.eigenvectorUnitary : Matrix n n ℂ) * diagonal (fun i => f (singularValue A i)) *
    (hH.eigenvectorUnitary : Matrix n n ℂ)ᴴ

/-- Odd singular value transformation `f^{(SV,odd)}(A) = A V diag(f(σ_i)/σ_i) Vᴴ` (with `0` at
`σ_i = 0`, matching [GilyenSuLowWiebe2019], Definition 16, p. 18). -/
noncomputable def svTransformOdd (f : ℝ → ℂ) (A : Matrix m n ℂ) : Matrix m n ℂ :=
  A * svTransformEven (fun x => if x = 0 then 0 else f x / (x : ℂ)) A

theorem svTransformEven_add (f g : ℝ → ℂ) (A : Matrix m n ℂ) :
    svTransformEven (fun x => f x + g x) A = svTransformEven f A + svTransformEven g A := by
  dsimp only [svTransformEven]
  rw [← diagonal_add, Matrix.mul_add, Matrix.add_mul]

theorem svTransformEven_sub (f g : ℝ → ℂ) (A : Matrix m n ℂ) :
    svTransformEven (fun x => f x - g x) A = svTransformEven f A - svTransformEven g A := by
  dsimp only [svTransformEven]
  rw [← diagonal_sub, Matrix.mul_sub, Matrix.sub_mul]

theorem svTransformEven_smul (c : ℂ) (f : ℝ → ℂ) (A : Matrix m n ℂ) :
    svTransformEven (fun x => c * f x) A = c • svTransformEven f A := by
  dsimp only [svTransformEven]
  rw [show (fun i => c * f (singularValue A i)) = c • (fun i => f (singularValue A i)) from rfl,
    diagonal_smul, Matrix.mul_smul, Matrix.smul_mul]

theorem svTransformOdd_add (f g : ℝ → ℂ) (A : Matrix m n ℂ) :
    svTransformOdd (fun x => f x + g x) A = svTransformOdd f A + svTransformOdd g A := by
  have h : (fun x : ℝ => if x = 0 then (0 : ℂ) else (f x + g x) / (x : ℂ)) =
      fun x => (if x = 0 then 0 else f x / (x : ℂ)) + (if x = 0 then 0 else g x / (x : ℂ)) := by
    ext x; split_ifs <;> simp [add_div]
  simp only [svTransformOdd, h, svTransformEven_add, Matrix.mul_add]

theorem svTransformOdd_sub (f g : ℝ → ℂ) (A : Matrix m n ℂ) :
    svTransformOdd (fun x => f x - g x) A = svTransformOdd f A - svTransformOdd g A := by
  have h : (fun x : ℝ => if x = 0 then (0 : ℂ) else (f x - g x) / (x : ℂ)) =
      fun x => (if x = 0 then 0 else f x / (x : ℂ)) - (if x = 0 then 0 else g x / (x : ℂ)) := by
    ext x; split_ifs <;> simp [sub_div]
  simp only [svTransformOdd, h, svTransformEven_sub, Matrix.mul_sub]

theorem svTransformOdd_smul (c : ℂ) (f : ℝ → ℂ) (A : Matrix m n ℂ) :
    svTransformOdd (fun x => c * f x) A = c • svTransformOdd f A := by
  have h : (fun x : ℝ => if x = 0 then (0 : ℂ) else c * f x / (x : ℂ)) =
      fun x => c * (if x = 0 then 0 else f x / (x : ℂ)) := by
    ext x; split_ifs <;> simp [mul_div_assoc]
  simp only [svTransformOdd, h, svTransformEven_smul, Matrix.mul_smul]

theorem l2_opNorm_svTransformEven_le {f : ℝ → ℂ} {A : Matrix m n ℂ} {R C : ℝ} (hA : ‖A‖ ≤ R)
    (hf : ∀ x ∈ Set.Icc 0 R, ‖f x‖ ≤ C) :
    ‖svTransformEven f A‖ ≤ C := by
  have hR : 0 ≤ R := (norm_nonneg A).trans hA
  have hC : 0 ≤ C := (norm_nonneg (f 0)).trans (hf 0 ⟨le_rfl, hR⟩)
  let hH := isHermitian_conjTranspose_mul_self A
  let V : Matrix n n ℂ := hH.eigenvectorUnitary
  have hV : V ∈ unitaryGroup n ℂ := Subtype.coe_prop _
  have hV1 : ‖V‖ ≤ 1 := Cslib.ForMathlib.Matrix.l2_opNorm_le_one_of_mem_unitaryGroup hV
  have hVh1 : ‖Vᴴ‖ ≤ 1 := by simpa [l2_opNorm_conjTranspose] using hV1
  have hD : ‖diagonal (fun i => f (singularValue A i))‖ ≤ C := by
    rw [l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg hC).mpr fun i => hf _ (singularValue_mem_Icc hA i)
  calc ‖svTransformEven f A‖ = ‖V * diagonal (fun i => f (singularValue A i)) * Vᴴ‖ := rfl
    _ ≤ ‖V‖ * ‖diagonal (fun i => f (singularValue A i))‖ * ‖Vᴴ‖ :=
        (l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _))
    _ ≤ 1 * C * 1 := mul_le_mul (mul_le_mul hV1 hD (norm_nonneg _) zero_le_one) hVh1
        (norm_nonneg _) (by positivity)
    _ = C := by ring

private lemma spectral_conj_conjTranspose_mul_self (A : Matrix m n ℂ) :
    let hH := isHermitian_conjTranspose_mul_self A
    (hH.eigenvectorUnitary : Matrix n n ℂ)ᴴ * (Aᴴ * A) * (hH.eigenvectorUnitary : Matrix n n ℂ) =
      diagonal (fun i => ((singularValue A i : ℂ) ^ 2)) := by
  let hH := isHermitian_conjTranspose_mul_self A
  let V : Matrix n n ℂ := hH.eigenvectorUnitary
  have hVV : Vᴴ * V = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hs := hH.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] at hs
  calc Vᴴ * (Aᴴ * A) * V
      = Vᴴ * (V * diagonal (RCLike.ofReal ∘ hH.eigenvalues) * Vᴴ) * V := by congr 2
    _ = (Vᴴ * V) * diagonal (RCLike.ofReal ∘ hH.eigenvalues) * (Vᴴ * V) := by
        simp only [Matrix.mul_assoc]
    _ = diagonal (RCLike.ofReal ∘ hH.eigenvalues) := by rw [hVV, one_mul, mul_one]
    _ = diagonal (fun i => ((singularValue A i : ℂ) ^ 2)) := by
        ext i j; simp only [diagonal_apply, Function.comp_apply, singularValue]
        split_ifs with hij
        · subst hij
          rw [← Complex.ofReal_pow, Real.sq_sqrt (eigenvalues_conjTranspose_mul_self_nonneg A i)]
          rfl
        · rfl

theorem l2_opNorm_svTransformOdd_le {f : ℝ → ℂ} {A : Matrix m n ℂ} {R C : ℝ} (hA : ‖A‖ ≤ R)
    (hf : ∀ x ∈ Set.Icc 0 R, ‖f x‖ ≤ C) :
    ‖svTransformOdd f A‖ ≤ C := by
  have hR : 0 ≤ R := (norm_nonneg A).trans hA
  have hC : 0 ≤ C := (norm_nonneg (f 0)).trans (hf 0 ⟨le_rfl, hR⟩)
  let hH := isHermitian_conjTranspose_mul_self A
  let V : Matrix n n ℂ := hH.eigenvectorUnitary
  let g : ℝ → ℂ := fun x => if x = 0 then 0 else f x / (x : ℂ)
  let g₂ : ℝ → ℂ := fun x => if x = 0 then 0 else ((‖f x‖ ^ 2 : ℝ) : ℂ)
  have hprod : (svTransformOdd f A)ᴴ * svTransformOdd f A = svTransformEven g₂ A := by
    calc (svTransformOdd f A)ᴴ * svTransformOdd f A
        = V * (diagonal fun i => g (singularValue A i))ᴴ * (Vᴴ * (Aᴴ * A) * V) *
            diagonal (fun i => g (singularValue A i)) * Vᴴ := by
          simp only [svTransformOdd, svTransformEven, conjTranspose_mul,
            conjTranspose_conjTranspose, Matrix.mul_assoc]
          rfl
      _ = V * ((diagonal fun i => star (g (singularValue A i))) *
            diagonal (fun i => ((singularValue A i : ℂ) ^ 2)) *
            diagonal fun i => g (singularValue A i)) * Vᴴ := by
          simp only [diagonal_conjTranspose, Matrix.mul_assoc]
          congr 2
          calc Vᴴ * (Aᴴ * (A * (V * ((diagonal fun i => g (singularValue A i)) * Vᴴ))))
              = (Vᴴ * (Aᴴ * A) * V) * ((diagonal fun i => g (singularValue A i)) * Vᴴ) := by
                simp only [Matrix.mul_assoc]
            _ = (diagonal fun i => ((singularValue A i : ℂ) ^ 2)) *
                  ((diagonal fun i => g (singularValue A i)) * Vᴴ) := by
                dsimp only [V]; rw [spectral_conj_conjTranspose_mul_self A]
      _ = svTransformEven g₂ A := by
          congr 2; ext i j
          simp only [diagonal_mul_diagonal, diagonal_apply]
          split_ifs with hij
          · subst hij; dsimp only [g, g₂]
            split_ifs with hx0
            · simp
            · have hxc : (singularValue A i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx0
              have hstar : star (singularValue A i : ℂ) = (singularValue A i : ℂ) := by
                rw [Complex.star_def, Complex.conj_ofReal]
              rw [star_div₀, hstar]
              calc star (f (singularValue A i)) / (singularValue A i : ℂ) *
                    (singularValue A i : ℂ) ^ 2 *
                      (f (singularValue A i) / (singularValue A i : ℂ))
                  = star (f (singularValue A i)) * f (singularValue A i) := by field_simp
                _ = ((‖f (singularValue A i)‖ ^ 2 : ℝ) : ℂ) := by
                    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
                      Complex.ofReal_pow]
          · rfl
  have hsq : ‖svTransformOdd f A‖ ^ 2 ≤ C ^ 2 := by
    rw [sq, ← Matrix.l2_opNorm_conjTranspose_mul_self, hprod]
    refine l2_opNorm_svTransformEven_le hA fun x hx => ?_
    dsimp only [g₂]; split_ifs
    · simpa using sq_nonneg C
    · rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hf x hx) 2
  exact (sq_le_sq₀ (norm_nonneg _) hC).mp hsq

theorem l2_opNorm_svTransformEven_sub_le {f g : ℝ → ℂ} {A : Matrix m n ℂ} {R C : ℝ}
    (hA : ‖A‖ ≤ R) (hfg : ∀ x ∈ Set.Icc 0 R, ‖f x - g x‖ ≤ C) :
    ‖svTransformEven f A - svTransformEven g A‖ ≤ C := by
  rw [← svTransformEven_sub]
  exact l2_opNorm_svTransformEven_le hA hfg

/-- Singular-value closeness bound for odd transformations on `[0, R]`. -/
theorem l2_opNorm_svTransformOdd_sub_le_of_singular_values {f g : ℝ → ℂ} {A : Matrix m n ℂ}
    {R C : ℝ} (hA : ‖A‖ ≤ R) (hfg : ∀ x ∈ Set.Icc 0 R, ‖f x - g x‖ ≤ C) :
    ‖svTransformOdd f A - svTransformOdd g A‖ ≤ C := by
  rw [← svTransformOdd_sub]
  exact l2_opNorm_svTransformOdd_le hA hfg

private lemma singularValue_eigenvector_mulVec (A : Matrix m n ℂ) (i : n) :
    let v := ((isHermitian_conjTranspose_mul_self A).eigenvectorUnitary : Matrix n n ℂ) *ᵥ
      Pi.single i 1
    (Aᴴ * A) *ᵥ v = ((singularValue A i ^ 2 : ℝ) : ℂ) • v := by
  let hH := isHermitian_conjTranspose_mul_self A
  let V : Matrix n n ℂ := hH.eigenvectorUnitary
  have hV : V * Vᴴ = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
  calc (Aᴴ * A) *ᵥ (V *ᵥ Pi.single i 1)
      = (V * (Vᴴ * (Aᴴ * A) * V)) *ᵥ Pi.single i 1 := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hV, one_mul, Matrix.mulVec_mulVec]
    _ = V *ᵥ (diagonal (fun j => ((singularValue A j : ℂ) ^ 2)) *ᵥ Pi.single i 1) := by
        rw [spectral_conj_conjTranspose_mul_self A, ← Matrix.mulVec_mulVec]
    _ = ((singularValue A i ^ 2 : ℝ) : ℂ) • (V *ᵥ Pi.single i 1) := by
        rw [Matrix.diagonal_mulVec_single, mul_one, ← Complex.ofReal_pow,
          show Pi.single i ((singularValue A i ^ 2 : ℝ) : ℂ) =
            ((singularValue A i ^ 2 : ℝ) : ℂ) • Pi.single i (1 : ℂ) by
              ext j; by_cases h : j = i <;> simp [h],
          mulVec_smul]

private lemma svTransformEven_mulVec_of_eigenvector {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] (B : Matrix α β ℂ) (f : ℝ → ℂ) (w : β → ℂ) {r : ℝ} (hr : 0 ≤ r)
    (hw : (Bᴴ * B) *ᵥ w = ((r ^ 2 : ℝ) : ℂ) • w) :
    svTransformEven f B *ᵥ w = f r • w := by
  let hH := isHermitian_conjTranspose_mul_self B
  let V : Matrix β β ℂ := hH.eigenvectorUnitary
  have hV : V * Vᴴ = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hcoord : ∀ j : β, f (singularValue B j) * (Vᴴ *ᵥ w) j = f r * (Vᴴ *ᵥ w) j := by
    intro j
    by_cases hij : singularValue B j = r
    · rw [hij]
    · have hsq : ((singularValue B j ^ 2 : ℝ) : ℂ) ≠ ((r ^ 2 : ℝ) : ℂ) := fun h =>
        hij ((sq_eq_sq₀ (Real.sqrt_nonneg _) hr).mp (Complex.ofReal_inj.mp h))
      have hLHS : ((singularValue B j ^ 2 : ℝ) : ℂ) * (Vᴴ *ᵥ w) j =
          ((Vᴴ * (Bᴴ * B)) *ᵥ w) j := by
        have hs := congrArg (fun M : Matrix β β ℂ => (M *ᵥ (Vᴴ *ᵥ w)) j)
          (spectral_conj_conjTranspose_mul_self B)
        rw [Matrix.mulVec_diagonal, ← Complex.ofReal_pow] at hs
        calc ((singularValue B j ^ 2 : ℝ) : ℂ) * (Vᴴ *ᵥ w) j
            = ((Vᴴ * (Bᴴ * B) * V) *ᵥ (Vᴴ *ᵥ w)) j := hs.symm
          _ = ((Vᴴ * (Bᴴ * B)) *ᵥ ((V * Vᴴ) *ᵥ w)) j := by
              simp only [← Matrix.mulVec_mulVec]
          _ = ((Vᴴ * (Bᴴ * B)) *ᵥ w) j := by rw [hV, one_mulVec]
      have hRHS : ((Vᴴ * (Bᴴ * B)) *ᵥ w) j = ((r ^ 2 : ℝ) : ℂ) * (Vᴴ *ᵥ w) j := by
        rw [← Matrix.mulVec_mulVec, hw, mulVec_smul, Pi.smul_apply, smul_eq_mul]
      have hz : (Vᴴ *ᵥ w) j = 0 := by
        by_contra hnz
        exact hsq (mul_right_cancel₀ hnz (hLHS.trans hRHS))
      rw [hz, mul_zero, mul_zero]
  dsimp only [svTransformEven]
  have hdiag : diagonal (fun j => f (singularValue B j)) *ᵥ (Vᴴ *ᵥ w) = f r • (Vᴴ *ᵥ w) := by
    ext j; rw [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]; exact hcoord j
  calc (V * diagonal (fun j => f (singularValue B j)) * Vᴴ) *ᵥ w
      = V *ᵥ (diagonal (fun j => f (singularValue B j)) *ᵥ (Vᴴ *ᵥ w)) := by
        simp only [← Matrix.mulVec_mulVec]
    _ = f r • ((V * Vᴴ) *ᵥ w) := by rw [hdiag, mulVec_smul, Matrix.mulVec_mulVec]
    _ = f r • w := by rw [hV, one_mulVec]

private lemma eq_of_eigenvector_cols {α γ δ : Type*} [Fintype α] [Fintype γ] [DecidableEq γ]
    {A : Matrix α γ ℂ} {M₁ M₂ : Matrix δ γ ℂ}
    (h : ∀ i : γ,
      M₁ *ᵥ (((isHermitian_conjTranspose_mul_self A).eigenvectorUnitary : Matrix γ γ ℂ) *ᵥ
        Pi.single i 1) =
      M₂ *ᵥ (((isHermitian_conjTranspose_mul_self A).eigenvectorUnitary : Matrix γ γ ℂ) *ᵥ
        Pi.single i 1)) : M₁ = M₂ := by
  let hH := isHermitian_conjTranspose_mul_self A
  let V : Matrix γ γ ℂ := hH.eigenvectorUnitary
  have hMV : M₁ * V = M₂ * V := by
    ext j i
    have hi := congrFun (h i) j
    dsimp only [V]
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec] at hi
    simpa only [Matrix.mulVec_single, MulOpposite.op_one, one_smul, Matrix.col_apply] using hi
  have hVV : V * Vᴴ = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
  calc M₁ = (M₁ * V) * Vᴴ := by rw [Matrix.mul_assoc, hVV, Matrix.mul_one]
    _ = (M₂ * V) * Vᴴ := by rw [hMV]
    _ = M₂ := by rw [Matrix.mul_assoc, hVV, Matrix.mul_one]

/-- Isometry invariance of `svTransformEven`: `Kᴴ * f^{(SV,even)}(L A Kᴴ) * K = f^{(SV,even)}(A)`.
-/
theorem svTransformEven_isometry_conj {r p m n : Type*} [Fintype r] [Fintype p] [Fintype m]
    [Fintype n] [DecidableEq m] [DecidableEq p] [DecidableEq n] {L : Matrix r m ℂ}
    {K : Matrix p n ℂ} (hLL : Lᴴ * L = 1) (hKK : Kᴴ * K = 1) (A : Matrix m n ℂ) (f : ℝ → ℂ) :
    Kᴴ * svTransformEven f (L * A * Kᴴ) * K = svTransformEven f A := by
  let M := L * A * Kᴴ
  refine eq_of_eigenvector_cols (A := A) fun i => ?_
  let v := ((isHermitian_conjTranspose_mul_self A).eigenvectorUnitary : Matrix n n ℂ) *ᵥ
    Pi.single i 1
  have hvEig := singularValue_eigenvector_mulVec A i
  have hMM : Mᴴ * M = K * (Aᴴ * A) * Kᴴ := by
    simp only [M, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Lᴴ L, hLL, Matrix.one_mul, ← Matrix.mul_assoc]
  have hwEig : (Mᴴ * M) *ᵥ (K *ᵥ v) = ((singularValue A i ^ 2 : ℝ) : ℂ) • (K *ᵥ v) := by
    calc (Mᴴ * M) *ᵥ (K *ᵥ v)
        = (K * (Aᴴ * A)) *ᵥ ((Kᴴ * K) *ᵥ v) := by
          rw [hMM]; simp only [← Matrix.mulVec_mulVec]
      _ = K *ᵥ ((Aᴴ * A) *ᵥ v) := by rw [hKK, one_mulVec, ← Matrix.mulVec_mulVec]
      _ = _ := by rw [hvEig, mulVec_smul]
  have hσ : 0 ≤ singularValue A i := Real.sqrt_nonneg _
  calc (Kᴴ * svTransformEven f M * K) *ᵥ v
      = Kᴴ *ᵥ (svTransformEven f M *ᵥ (K *ᵥ v)) := by simp only [← Matrix.mulVec_mulVec]
    _ = f (singularValue A i) • v := by
        rw [svTransformEven_mulVec_of_eigenvector M f (K *ᵥ v) hσ hwEig,
          mulVec_smul, Matrix.mulVec_mulVec, hKK, one_mulVec]
    _ = svTransformEven f A *ᵥ v :=
        (svTransformEven_mulVec_of_eigenvector A f v hσ hvEig).symm

/-- Isometry invariance of `svTransformOdd`: `Lᴴ * f^{(SV,odd)}(L A Kᴴ) * K = f^{(SV,odd)}(A)`.
-/
theorem svTransformOdd_isometry_conj {r p m n : Type*} [Fintype r] [Fintype p] [Fintype m]
    [Fintype n] [DecidableEq m] [DecidableEq p] [DecidableEq n] {L : Matrix r m ℂ}
    {K : Matrix p n ℂ} (hLL : Lᴴ * L = 1) (hKK : Kᴴ * K = 1) (A : Matrix m n ℂ) (f : ℝ → ℂ) :
    Lᴴ * svTransformOdd f (L * A * Kᴴ) * K = svTransformOdd f A := by
  rw [svTransformOdd]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Lᴴ L, hLL, Matrix.one_mul, ← Matrix.mul_assoc L A Kᴴ,
    ← Matrix.mul_assoc Kᴴ, svTransformEven_isometry_conj hLL hKK A]
  rfl

private lemma eq_zero_of_sum_norm_sq_eq_zero {α : Type*} [Fintype α] {v : α → ℂ}
    (h : ∑ i : α, ‖v i‖ ^ 2 = 0) : v = 0 := by
  funext i
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp h i (Finset.mem_univ _)))

private lemma aeval_mulVec_of_mulVec_eq {H : Matrix n n ℂ} {v : n → ℂ} {μ : ℂ}
    (hv : H *ᵥ v = μ • v) (Q : Polynomial ℂ) :
    Polynomial.aeval H Q *ᵥ v = Q.eval μ • v := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq =>
      simp only [map_add, Polynomial.eval_add, add_mulVec, add_smul, hp, hq]
  | monomial k c =>
      simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul,
        Matrix.one_mul, Polynomial.eval_monomial]
      have hpow : ∀ r : ℕ, (H ^ r) *ᵥ v = (μ ^ r) • v := by
        intro r
        induction r with
        | zero => simp
        | succ r ih => rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, hv, smul_smul, ← pow_succ]
      rw [smul_mulVec, hpow k, smul_smul, mul_comm]

/-- Even polynomial QSVT agrees with `Polynomial.aeval (Aᴴ * A) Q` where `P = Q(X²)`. -/
theorem svTransformEven_polynomial {P Q : Polynomial ℂ} (hPQ : P = Q.comp (Polynomial.X ^ 2))
    (A : Matrix m n ℂ) :
    svTransformEven (fun x => P.eval (x : ℂ)) A = Polynomial.aeval (Aᴴ * A) Q := by
  refine eq_of_eigenvector_cols (A := A) fun i => ?_
  have hv := singularValue_eigenvector_mulVec A i
  have hσ0 : 0 ≤ singularValue A i := Real.sqrt_nonneg _
  dsimp only at hv ⊢
  rw [svTransformEven_mulVec_of_eigenvector A _ _ hσ0 hv, aeval_mulVec_of_mulVec_eq hv Q, hPQ,
    Polynomial.eval_comp, Polynomial.eval_pow, Polynomial.eval_X, Complex.ofReal_pow]

/-- Odd polynomial QSVT agrees with `A * Polynomial.aeval (Aᴴ * A) Q` where `P = X * Q(X²)`. -/
theorem svTransformOdd_polynomial {P Q : Polynomial ℂ}
    (hPQ : P = Polynomial.X * Q.comp (Polynomial.X ^ 2)) (A : Matrix m n ℂ) :
    svTransformOdd (fun x => P.eval (x : ℂ)) A = A * Polynomial.aeval (Aᴴ * A) Q := by
  refine eq_of_eigenvector_cols (A := A) fun i => ?_
  let v := ((isHermitian_conjTranspose_mul_self A).eigenvectorUnitary : Matrix n n ℂ) *ᵥ
    Pi.single i 1
  have hv : (Aᴴ * A) *ᵥ v = ((singularValue A i ^ 2 : ℝ) : ℂ) • v :=
    singularValue_eigenvector_mulVec A i
  have hσ0 : 0 ≤ singularValue A i := Real.sqrt_nonneg _
  change (A * svTransformEven (fun x => if x = 0 then 0 else P.eval (x : ℂ) / (x : ℂ)) A) *ᵥ v =
    (A * Polynomial.aeval (Aᴴ * A) Q) *ᵥ v
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    svTransformEven_mulVec_of_eigenvector A _ _ hσ0 hv, aeval_mulVec_of_mulVec_eq hv Q,
    mulVec_smul, mulVec_smul]
  by_cases hσ : singularValue A i = 0
  · have hsq : ∑ k : m, ‖(A *ᵥ v) k‖ ^ 2 = 0 := by
      rw [Matrix.sum_norm_sq_mulVec_eq_re_dotProduct, hv, hσ, zero_pow two_ne_zero,
        Complex.ofReal_zero, zero_smul, dotProduct_zero, map_zero]
    rw [eq_zero_of_sum_norm_sq_eq_zero hsq, smul_zero, smul_zero]
  · simp only [hσ, ite_false, hPQ, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_comp,
      Polynomial.eval_pow, Complex.ofReal_pow]
    rw [mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hσ)]

end SVTransform

/-! ### Alternating Phase Sequences (`altPhaseSeq`) -/

section AltPhaseSeq

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Alternating phase sequence `U_Φ` ([GilyenSuLowWiebe2019], Definition 15, p. 17) of length
`d` over `U : Matrix ι ι ℂ` and projectors `P₀, P₁ : OrthogonalProj ι`. -/
noncomputable def altPhaseSeq (U : Matrix ι ι ℂ) (P₀ P₁ : OrthogonalProj ι) :
    ∀ {d : ℕ}, (Fin d → ℝ) → Matrix ι ι ℂ
  | 0, _ => 1
  | k + 1, Φ =>
      (if Even (k + 1) then phaseOp P₁ (Φ 0) * Uᴴ else phaseOp P₀ (Φ 0) * U) *
        altPhaseSeq U P₀ P₁ (Fin.tail Φ)

@[simp]
theorem altPhaseSeq_zero (U : Matrix ι ι ℂ) (P₀ P₁ : OrthogonalProj ι) (Φ : Fin 0 → ℝ) :
    altPhaseSeq U P₀ P₁ Φ = 1 := rfl

theorem altPhaseSeq_succ (U : Matrix ι ι ℂ) (P₀ P₁ : OrthogonalProj ι) {k : ℕ}
    (Φ : Fin (k + 1) → ℝ) :
    altPhaseSeq U P₀ P₁ Φ =
      (if Even (k + 1) then phaseOp P₁ (Φ 0) * Uᴴ else phaseOp P₀ (Φ 0) * U) *
        altPhaseSeq U P₀ P₁ (Fin.tail Φ) := rfl

theorem altPhaseSeq_mem_unitaryGroup {U : Matrix ι ι ℂ} (hU : U ∈ unitaryGroup ι ℂ)
    (P₀ P₁ : OrthogonalProj ι) : ∀ {d : ℕ} (Φ : Fin d → ℝ),
      altPhaseSeq U P₀ P₁ Φ ∈ unitaryGroup ι ℂ
  | 0, _ => Submonoid.one_mem _
  | k + 1, Φ => by
      have hUh : Uᴴ ∈ unitaryGroup ι ℂ := by
        rw [← star_eq_conjTranspose]; exact Unitary.star_mem hU
      have hstep : (if Even (k + 1) then phaseOp P₁ (Φ 0) * Uᴴ else phaseOp P₀ (Φ 0) * U) ∈
          unitaryGroup ι ℂ := by
        split_ifs
        · exact Submonoid.mul_mem _ (phaseOp_mem_unitaryGroup P₁ _) hUh
        · exact Submonoid.mul_mem _ (phaseOp_mem_unitaryGroup P₀ _) hU
      rw [altPhaseSeq_succ]
      exact Submonoid.mul_mem _ hstep (altPhaseSeq_mem_unitaryGroup hU P₀ P₁ (Fin.tail Φ))

/-- Sensitivity of `altPhaseSeq` to perturbation of `U` (telescoping in `d`). -/
theorem l2_opNorm_altPhaseSeq_sub_le {U V : Matrix ι ι ℂ}
    (hU : U ∈ unitaryGroup ι ℂ) (hV : V ∈ unitaryGroup ι ℂ) (P₀ P₁ : OrthogonalProj ι) :
    ∀ {d : ℕ} (Φ : Fin d → ℝ),
      ‖altPhaseSeq U P₀ P₁ Φ - altPhaseSeq V P₀ P₁ Φ‖ ≤ (d : ℝ) * ‖U - V‖
  | 0, _ => by simp
  | k + 1, Φ => by
      let S₁ := if Even (k + 1) then phaseOp P₁ (Φ 0) * Uᴴ else phaseOp P₀ (Φ 0) * U
      let S₂ := if Even (k + 1) then phaseOp P₁ (Φ 0) * Vᴴ else phaseOp P₀ (Φ 0) * V
      let T₁ := altPhaseSeq U P₀ P₁ (Fin.tail Φ)
      let T₂ := altPhaseSeq V P₀ P₁ (Fin.tail Φ)
      have hS₁₂ : ‖S₁ - S₂‖ ≤ ‖U - V‖ := by
        dsimp only [S₁, S₂]; split_ifs
        · rw [← Matrix.mul_sub]
          have hp : ‖phaseOp P₁ (Φ 0)‖ ≤ 1 :=
            Cslib.ForMathlib.Matrix.l2_opNorm_le_one_of_mem_unitaryGroup
              (phaseOp_mem_unitaryGroup _ _)
          refine (l2_opNorm_mul _ _).trans ?_
          rw [← conjTranspose_sub, l2_opNorm_conjTranspose]
          exact (mul_le_mul_of_nonneg_right hp (norm_nonneg _)).trans_eq (one_mul _)
        · rw [← Matrix.mul_sub]
          have hp : ‖phaseOp P₀ (Φ 0)‖ ≤ 1 :=
            Cslib.ForMathlib.Matrix.l2_opNorm_le_one_of_mem_unitaryGroup
              (phaseOp_mem_unitaryGroup _ _)
          exact ((l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right hp (norm_nonneg _))).trans_eq
            (one_mul _)
      have hT₁ : ‖T₁‖ ≤ 1 :=
        Cslib.ForMathlib.Matrix.l2_opNorm_le_one_of_mem_unitaryGroup
          (altPhaseSeq_mem_unitaryGroup hU P₀ P₁ (Fin.tail Φ))
      have hS₂ : ‖S₂‖ ≤ 1 := by
        dsimp only [S₂]; split_ifs
        · have hVh : Vᴴ ∈ unitaryGroup ι ℂ := by
            rw [← star_eq_conjTranspose]; exact Unitary.star_mem hV
          exact Cslib.ForMathlib.Matrix.l2_opNorm_le_one_of_mem_unitaryGroup
            (Submonoid.mul_mem _ (phaseOp_mem_unitaryGroup _ _) hVh)
        · exact Cslib.ForMathlib.Matrix.l2_opNorm_le_one_of_mem_unitaryGroup
            (Submonoid.mul_mem _ (phaseOp_mem_unitaryGroup _ _) hV)
      have hdiff : S₁ * T₁ - S₂ * T₂ = (S₁ - S₂) * T₁ + S₂ * (T₁ - T₂) := by noncomm_ring
      calc ‖altPhaseSeq U P₀ P₁ Φ - altPhaseSeq V P₀ P₁ Φ‖
          = ‖(S₁ - S₂) * T₁ + S₂ * (T₁ - T₂)‖ := by rw [altPhaseSeq_succ, altPhaseSeq_succ, hdiff]
        _ ≤ ‖(S₁ - S₂) * T₁‖ + ‖S₂ * (T₁ - T₂)‖ := norm_add_le _ _
        _ ≤ ‖S₁ - S₂‖ * ‖T₁‖ + ‖S₂‖ * ‖T₁ - T₂‖ :=
            add_le_add (l2_opNorm_mul _ _) (l2_opNorm_mul _ _)
        _ ≤ ‖U - V‖ * 1 + 1 * ((k : ℝ) * ‖U - V‖) :=
            add_le_add (mul_le_mul hS₁₂ hT₁ (norm_nonneg _) (norm_nonneg _))
              (mul_le_mul hS₂ (l2_opNorm_altPhaseSeq_sub_le hU hV P₀ P₁ (Fin.tail Φ))
                (norm_nonneg _) zero_le_one)
        _ = ((k + 1 : ℕ) : ℝ) * ‖U - V‖ := by push_cast; ring

end AltPhaseSeq

/-! ### Theorem 17: Jordan Subspace Reduction and Phase-Finding -/

section Theorem17

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma sum_norm_sq_proj_mulVec {U : Matrix ι ι ℂ} (hU : U ∈ unitaryGroup ι ℂ)
    (P₀ P₁ : OrthogonalProj ι) {v : ι → ℂ} {σ : ℝ} (hvP : P₁.toMatrix *ᵥ v = v)
    (hvEig : ((P₀.toMatrix * U * P₁.toMatrix)ᴴ * (P₀.toMatrix * U * P₁.toMatrix)) *ᵥ v =
      ((σ ^ 2 : ℝ) : ℂ) • v) :
    ∑ i, ‖(P₀.toMatrix *ᵥ (U *ᵥ v)) i‖ ^ 2 = σ ^ 2 * ∑ i, ‖v i‖ ^ 2 ∧
      ∑ i, ‖(P₀.comp.toMatrix *ᵥ (U *ᵥ v)) i‖ ^ 2 = (1 - σ ^ 2) * ∑ i, ‖v i‖ ^ 2 := by
  have hvU : RCLike.re (star (U *ᵥ v) ⬝ᵥ (U *ᵥ v)) = ∑ i, ‖v i‖ ^ 2 := by
    rw [Matrix.re_star_dotProduct_self,
      Matrix.sum_norm_sq_isometry_mulVec ((mem_unitaryGroup_iff').mp hU) v,
      Matrix.re_star_dotProduct_self]
  have hreP₀ : RCLike.re (star (U *ᵥ v) ⬝ᵥ ((P₀.toMatrixᴴ * P₀.toMatrix) *ᵥ (U *ᵥ v))) =
      σ ^ 2 * ∑ i, ‖v i‖ ^ 2 := by
    have hdot : star (U *ᵥ v) ⬝ᵥ ((P₀.toMatrixᴴ * P₀.toMatrix) *ᵥ (U *ᵥ v)) =
        star v ⬝ᵥ (((P₀.toMatrix * U * P₁.toMatrix)ᴴ *
          (P₀.toMatrix * U * P₁.toMatrix)) *ᵥ v) := by
      conv_lhs => rw [← hvP]
      simp only [conjTranspose_mul, P₀.hermitian.eq, P₁.hermitian.eq, P₀.idem,
        ← Matrix.mulVec_mulVec, star_mulVec, vecMul_vecMul, dotProduct_mulVec, Matrix.mul_assoc]
    rw [hdot, hvEig, dotProduct_smul, smul_eq_mul]
    change (((σ ^ 2 : ℝ) : ℂ) * (star v ⬝ᵥ v)).re = _
    rw [Complex.re_ofReal_mul]
    exact congrArg (σ ^ 2 * ·) (Matrix.re_star_dotProduct_self v)
  rw [Matrix.sum_norm_sq_mulVec_eq_re_dotProduct, Matrix.sum_norm_sq_mulVec_eq_re_dotProduct]
  refine ⟨hreP₀, ?_⟩
  rw [P₀.comp.hermitian.eq, P₀.comp.idem, P₀.comp_toMatrix, Matrix.sub_mulVec, one_mulVec,
    dotProduct_sub, map_sub, hvU,
    show RCLike.re (star (U *ᵥ v) ⬝ᵥ (P₀.toMatrix *ᵥ (U *ᵥ v))) = σ ^ 2 * ∑ i, ‖v i‖ ^ 2 by
      rw [← hreP₀, P₀.hermitian.eq, P₀.idem]]
  ring

private lemma jordan_compl_mulVec {W : Matrix ι ι ℂ} (hWW : W * Wᴴ = 1) {σ s : ℝ} (hs0 : s ≠ 0)
    (hss : (s : ℂ) ^ 2 = 1 - (σ : ℂ) ^ 2) {x x₁ y z : ι → ℂ}
    (hx : W *ᵥ x = (σ : ℂ) • y + (s : ℂ) • z) (hy : Wᴴ *ᵥ y = (σ : ℂ) • x + (s : ℂ) • x₁) :
    W *ᵥ x₁ = (s : ℂ) • y - (σ : ℂ) • z := by
  have h1 : (s : ℂ) • x₁ = Wᴴ *ᵥ y - (σ : ℂ) • x := eq_sub_of_add_eq' hy.symm
  have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs0
  have h2 : W *ᵥ ((s : ℂ) • x₁) = y - (σ : ℂ) • ((σ : ℂ) • y + (s : ℂ) • z) := by
    rw [h1, mulVec_sub, Matrix.mulVec_mulVec, hWW, one_mulVec, mulVec_smul, hx]
  rw [mulVec_smul] at h2
  ext i
  have hi := congrFun h2 i
  simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul] at hi ⊢
  apply mul_left_cancel₀ hsc
  calc (s : ℂ) * (W *ᵥ x₁) i = y i - (σ : ℂ) * ((σ : ℂ) * y i + s * z i) := hi
    _ = (1 - (σ : ℂ) ^ 2) * y i - (s : ℂ) * ((σ : ℂ) * z i) := by ring
    _ = (s : ℂ) * ((s : ℂ) * y i - (σ : ℂ) * z i) := by rw [← hss]; ring

private lemma exists_jordan_quadruple {U : Matrix ι ι ℂ} (hU : U ∈ unitaryGroup ι ℂ)
    (P₀ P₁ : OrthogonalProj ι) {v : ι → ℂ} {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1)
    (hvP : P₁.toMatrix *ᵥ v = v)
    (hvEig : ((P₀.toMatrix * U * P₁.toMatrix)ᴴ * (P₀.toMatrix * U * P₁.toMatrix)) *ᵥ v =
      ((σ ^ 2 : ℝ) : ℂ) • v) :
    ∃ (w₀ w₁ v₁ : ι → ℂ),
      (σ = 0 → w₀ = 0) ∧
      P₀.toMatrix *ᵥ w₀ = w₀ ∧ P₀.comp.toMatrix *ᵥ w₁ = w₁ ∧ P₁.comp.toMatrix *ᵥ v₁ = v₁ ∧
      U *ᵥ v = (σ : ℂ) • w₀ + (Real.sqrt (1 - σ ^ 2) : ℂ) • w₁ ∧
      U *ᵥ v₁ = (Real.sqrt (1 - σ ^ 2) : ℂ) • w₀ - (σ : ℂ) • w₁ ∧
      Uᴴ *ᵥ w₀ = (σ : ℂ) • v + (Real.sqrt (1 - σ ^ 2) : ℂ) • v₁ ∧
      Uᴴ *ᵥ w₁ = (Real.sqrt (1 - σ ^ 2) : ℂ) • v - (σ : ℂ) • v₁ := by
  have hUhU : Uᴴ * U = 1 := (mem_unitaryGroup_iff').mp hU
  have hUUh : U * Uᴴ = 1 := (mem_unitaryGroup_iff).mp hU
  have ⟨hP₀_norm, hP₀c_norm⟩ := sum_norm_sq_proj_mulVec hU P₀ P₁ hvP hvEig
  have hsq1 : 0 ≤ 1 - σ ^ 2 := sub_nonneg.mpr (by nlinarith)
  by_cases h0 : σ = 0
  · subst h0
    refine ⟨0, U *ᵥ v, 0, fun _ => rfl, by simp, ?_, by simp, by simp, by simp, by simp, ?_⟩
    · rw [OrthogonalProj.comp_toMatrix, sub_mulVec, one_mulVec,
        show P₀.toMatrix *ᵥ (U *ᵥ v) = 0 from
          eq_zero_of_sum_norm_sq_eq_zero (by simpa using hP₀_norm), sub_zero]
    · simp [Matrix.mulVec_mulVec, hUhU]
  · by_cases h1 : σ = 1
    · subst h1
      have hw₁ : P₀.comp.toMatrix *ᵥ (U *ᵥ v) = 0 :=
        eq_zero_of_sum_norm_sq_eq_zero (by simpa using hP₀c_norm)
      refine ⟨U *ᵥ v, 0, 0, fun h => by norm_num at h, ?_, by simp, by simp, by simp,
        by simp, by simp [Matrix.mulVec_mulVec, hUhU], by simp⟩
      rwa [OrthogonalProj.comp_toMatrix, sub_mulVec, one_mulVec, sub_eq_zero, eq_comm] at hw₁
    · set s := Real.sqrt (1 - σ ^ 2)
      have hs0 : s ≠ 0 := Real.sqrt_ne_zero'.mpr
        (lt_of_le_of_ne hsq1 fun h => h1 ((sq_eq_one_iff.mp (by linarith)).resolve_right
          (by linarith)))
      have hss : (s : ℂ) ^ 2 = 1 - (σ : ℂ) ^ 2 := by exact_mod_cast Real.sq_sqrt hsq1
      set w₀ := ((σ⁻¹ : ℝ) : ℂ) • (P₀.toMatrix *ᵥ (U *ᵥ v))
      set w₁ := ((s⁻¹ : ℝ) : ℂ) • (P₀.comp.toMatrix *ᵥ (U *ᵥ v))
      have hP₁Uw₀ : P₁.toMatrix *ᵥ (Uᴴ *ᵥ w₀) = (σ : ℂ) • v := by
        have hAeq : P₁.toMatrix *ᵥ (Uᴴ *ᵥ (P₀.toMatrix *ᵥ (U *ᵥ v))) =
            ((P₀.toMatrix * U * P₁.toMatrix)ᴴ * (P₀.toMatrix * U * P₁.toMatrix)) *ᵥ v := by
          conv_lhs => rw [← hvP]
          simp only [conjTranspose_mul, P₀.hermitian.eq, P₁.hermitian.eq, Matrix.mulVec_mulVec,
            Matrix.mul_assoc, ← Matrix.mul_assoc P₀.toMatrix P₀.toMatrix, P₀.idem]
        dsimp only [w₀]
        rw [mulVec_smul, mulVec_smul, hAeq, hvEig, smul_smul, ← Complex.ofReal_mul, sq, ← mul_assoc,
          inv_mul_cancel₀ h0, one_mul]
      set v₁ := ((s⁻¹ : ℝ) : ℂ) • (Uᴴ *ᵥ w₀ - (σ : ℂ) • v)
      have hv_eq : U *ᵥ v = (σ : ℂ) • w₀ + (s : ℂ) • w₁ := by
        dsimp only [w₀, w₁]
        rw [smul_smul, smul_smul, ← Complex.ofReal_mul, ← Complex.ofReal_mul, mul_inv_cancel₀ h0,
          mul_inv_cancel₀ hs0, Complex.ofReal_one, one_smul, one_smul,
          OrthogonalProj.comp_toMatrix, sub_mulVec, one_mulVec, add_sub_cancel]
      have hw₀_eq : Uᴴ *ᵥ w₀ = (σ : ℂ) • v + (s : ℂ) • v₁ := by
        dsimp only [v₁]
        rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hs0, Complex.ofReal_one, one_smul,
          add_sub_cancel]
      have hUv₁ := jordan_compl_mulVec hUUh hs0 hss hv_eq hw₀_eq
      have hUhw₁ := jordan_compl_mulVec (by simpa [conjTranspose_conjTranspose] using hUhU) hs0 hss
        hw₀_eq (by simpa [conjTranspose_conjTranspose] using hv_eq)
      refine ⟨w₀, w₁, v₁, fun h => absurd h h0,
        by simp only [w₀, mulVec_smul, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, P₀.idem],
        by simp only [w₁, mulVec_smul, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, P₀.comp.idem], ?_,
        hv_eq, hUv₁, hw₀_eq, hUhw₁⟩
      rw [OrthogonalProj.comp_toMatrix, sub_mulVec, one_mulVec,
        show P₁.toMatrix *ᵥ v₁ = 0 by
          rw [show v₁ = ((s⁻¹ : ℝ) : ℂ) • (Uᴴ *ᵥ w₀ - (σ : ℂ) • v) from rfl,
            mulVec_smul, mulVec_sub, hP₁Uw₀, mulVec_smul, hvP, sub_self, smul_zero],
        sub_zero]

private lemma jordan_step_mulVec {W : Matrix ι ι ℂ} {Q : OrthogonalProj ι} {φ σ : ℝ}
    {a b a' b' : ι → ℂ} {α β : ℂ}
    (ha : Q.toMatrix *ᵥ a = a) (hb : Q.comp.toMatrix *ᵥ b = b)
    (hWa' : W *ᵥ a' = (σ : ℂ) • a + (Real.sqrt (1 - σ ^ 2) : ℂ) • b)
    (hWb' : W *ᵥ b' = (Real.sqrt (1 - σ ^ 2) : ℂ) • a - (σ : ℂ) • b) :
    (phaseOp Q φ * W) *ᵥ (α • a' + β • b') =
      (Complex.exp (Complex.I * φ) * ((σ : ℂ) * α + (Real.sqrt (1 - σ ^ 2) : ℂ) * β)) • a +
        (Complex.exp (-Complex.I * φ) *
          ((Real.sqrt (1 - σ ^ 2) : ℂ) * α - (σ : ℂ) * β)) • b := by
  have hp : phaseOp Q φ *ᵥ a = Complex.exp (Complex.I * φ) • a := by
    rw [← ha, Matrix.mulVec_mulVec, phaseOp_mul_proj, smul_mulVec]
  have hpc : phaseOp Q φ *ᵥ b = Complex.exp (-Complex.I * φ) • b := by
    rw [← hb, Matrix.mulVec_mulVec, phaseOp_mul_comp, smul_mulVec]
  rw [← Matrix.mulVec_mulVec]
  simp only [mulVec_add, mulVec_sub, mulVec_smul, hWa', hWb', hp, hpc]
  module

private lemma jordan_altPhaseSeq {U : Matrix ι ι ℂ} (P₀ P₁ : OrthogonalProj ι) {v w₀ w₁ v₁ : ι → ℂ}
    {σ : ℝ} (hw₀ : P₀.toMatrix *ᵥ w₀ = w₀) (hw₁ : P₀.comp.toMatrix *ᵥ w₁ = w₁)
    (hv : P₁.toMatrix *ᵥ v = v) (hv₁ : P₁.comp.toMatrix *ᵥ v₁ = v₁)
    (hUv : U *ᵥ v = (σ : ℂ) • w₀ + (Real.sqrt (1 - σ ^ 2) : ℂ) • w₁)
    (hUv₁ : U *ᵥ v₁ = (Real.sqrt (1 - σ ^ 2) : ℂ) • w₀ - (σ : ℂ) • w₁)
    (hUhw₀ : Uᴴ *ᵥ w₀ = (σ : ℂ) • v + (Real.sqrt (1 - σ ^ 2) : ℂ) • v₁)
    (hUhw₁ : Uᴴ *ᵥ w₁ = (Real.sqrt (1 - σ ^ 2) : ℂ) • v - (σ : ℂ) • v₁) :
    ∀ {d : ℕ} (Φ : Fin d → ℝ),
      (Even d → altPhaseSeq U P₀ P₁ Φ *ᵥ v =
        qspReflect Φ σ false false • v + qspReflect Φ σ true false • v₁) ∧
      (¬Even d → altPhaseSeq U P₀ P₁ Φ *ᵥ v =
        qspReflect Φ σ false false • w₀ + qspReflect Φ σ true false • w₁)
  | 0, _ => ⟨fun _ => by simp, fun h => absurd Even.zero h⟩
  | k + 1, Φ => by
      have hIH := jordan_altPhaseSeq P₀ P₁ hw₀ hw₁ hv hv₁ hUv hUv₁ hUhw₀ hUhw₁ (Fin.tail Φ)
      have hq : qspReflect Φ σ = expIZ (Φ 0) * qspR σ * qspReflect (Fin.tail Φ) σ :=
        qspReflect_succ Φ σ
      have hq_ff : qspReflect Φ σ false false = Complex.exp (Complex.I * Φ 0) *
          ((σ : ℂ) * qspReflect (Fin.tail Φ) σ false false +
            (Real.sqrt (1 - σ ^ 2) : ℂ) * qspReflect (Fin.tail Φ) σ true false) := by
        rw [hq, Matrix.mul_assoc]
        simp only [Matrix.mul_apply, Fintype.sum_bool, expIZ_apply, ↓reduceIte,
          Bool.false_eq_true, zero_mul, qspR_apply]
        ring
      have hq_tf : qspReflect Φ σ true false = Complex.exp (-Complex.I * Φ 0) *
          ((Real.sqrt (1 - σ ^ 2) : ℂ) * qspReflect (Fin.tail Φ) σ false false -
            (σ : ℂ) * qspReflect (Fin.tail Φ) σ true false) := by
        rw [hq, Matrix.mul_assoc]
        simp only [Matrix.mul_apply, Fintype.sum_bool, expIZ_apply, Bool.true_eq_false, ↓reduceIte,
          zero_mul, qspR_apply]; ring
      constructor
      · intro hev
        have hodd : ¬Even k := by simpa [Nat.even_add_one] using hev
        simp only [altPhaseSeq_succ, hev, ↓reduceIte]
        rw [← Matrix.mulVec_mulVec, hIH.2 hodd, hq_ff, hq_tf]
        exact jordan_step_mulVec hv hv₁ hUhw₀ hUhw₁
      · intro hodd
        have hev : Even k := by simpa [Nat.even_add_one] using hodd
        simp only [altPhaseSeq_succ, hodd, ↓reduceIte]
        rw [← Matrix.mulVec_mulVec, hIH.1 hev, hq_ff, hq_tf]
        exact jordan_step_mulVec hw₀ hw₁ hUv hUv₁

private lemma svTransform_basis_eq_diagonal {U : Matrix ι ι ℂ} (hU : U ∈ unitaryGroup ι ℂ)
    (P₀ P₁ : OrthogonalProj ι) (i : ι) :
    let A := P₀.toMatrix * U * P₁.toMatrix
    let hH := isHermitian_conjTranspose_mul_self A
    let v : ι → ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ) *ᵥ Pi.single i 1
    let w : ι → ℂ := P₁.toMatrix *ᵥ v
    (Aᴴ * A) *ᵥ v = ((singularValue A i ^ 2 : ℝ) : ℂ) • v ∧
      (Aᴴ * A) *ᵥ w = ((singularValue A i ^ 2 : ℝ) : ℂ) • w ∧
      (singularValue A i ≠ 0 → w = v) ∧ ‖A‖ ≤ 1 := by
  let A := P₀.toMatrix * U * P₁.toMatrix
  let hH := isHermitian_conjTranspose_mul_self A
  let v : ι → ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ) *ᵥ Pi.single i 1
  have hvEig : (Aᴴ * A) *ᵥ v = ((singularValue A i ^ 2 : ℝ) : ℂ) • v :=
    singularValue_eigenvector_mulVec A i
  have hAP₁ : A * P₁.toMatrix = A := by simp only [A, Matrix.mul_assoc, P₁.idem]
  have hAA_P₁ : (Aᴴ * A) * P₁.toMatrix = Aᴴ * A := by rw [Matrix.mul_assoc, hAP₁]
  have hwEig : (Aᴴ * A) *ᵥ (P₁.toMatrix *ᵥ v) =
      ((singularValue A i ^ 2 : ℝ) : ℂ) • (P₁.toMatrix *ᵥ v) := by
    have hP₁_AA : P₁.toMatrix * (Aᴴ * A) = Aᴴ * A := by
      simp only [A, conjTranspose_mul, P₁.hermitian.eq, ← Matrix.mul_assoc, P₁.idem]
    calc (Aᴴ * A) *ᵥ (P₁.toMatrix *ᵥ v) = ((Aᴴ * A) * P₁.toMatrix) *ᵥ v := by
          rw [Matrix.mulVec_mulVec]
      _ = (P₁.toMatrix * (Aᴴ * A)) *ᵥ v := by rw [hAA_P₁, hP₁_AA]
      _ = P₁.toMatrix *ᵥ ((Aᴴ * A) *ᵥ v) := by rw [← Matrix.mulVec_mulVec]
      _ = _ := by rw [hvEig, mulVec_smul]
  have hA1 : ‖A‖ ≤ 1 := by
    have hU1 := Cslib.ForMathlib.Matrix.l2_opNorm_le_one_of_mem_unitaryGroup hU
    calc ‖A‖ ≤ ‖P₀.toMatrix * U‖ * ‖P₁.toMatrix‖ := l2_opNorm_mul _ _
      _ ≤ (‖P₀.toMatrix‖ * ‖U‖) * ‖P₁.toMatrix‖ :=
          mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _)
      _ ≤ (1 * 1) * 1 := mul_le_mul (mul_le_mul P₀.l2_opNorm_le_one hU1 (norm_nonneg _) zero_le_one)
          P₁.l2_opNorm_le_one (norm_nonneg _) (by positivity)
      _ = 1 := by ring
  refine ⟨hvEig, hwEig, fun hσ => ?_, hA1⟩
  have hzero : ((singularValue A i ^ 2 : ℝ) : ℂ) • (P₁.toMatrix *ᵥ v) =
      ((singularValue A i ^ 2 : ℝ) : ℂ) • v := by
    calc ((singularValue A i ^ 2 : ℝ) : ℂ) • (P₁.toMatrix *ᵥ v)
        = (Aᴴ * A) *ᵥ (P₁.toMatrix *ᵥ v) := hwEig.symm
      _ = ((Aᴴ * A) * P₁.toMatrix) *ᵥ v := by rw [Matrix.mulVec_mulVec]
      _ = (Aᴴ * A) *ᵥ v := by rw [hAA_P₁]
      _ = _ := hvEig
  exact smul_right_injective (ι → ℂ) (Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 hσ)) hzero

private lemma jordan_altPhaseSeq_of_eigenvector {U : Matrix ι ι ℂ} (hU : U ∈ unitaryGroup ι ℂ)
    (P₀ P₁ : OrthogonalProj ι) {d : ℕ} (Φ : Fin d → ℝ) (i : ι) :
    let A := P₀.toMatrix * U * P₁.toMatrix
    let v := ((isHermitian_conjTranspose_mul_self A).eigenvectorUnitary : Matrix ι ι ℂ) *ᵥ
      Pi.single i 1
    let σ := singularValue A i
    0 ≤ σ ∧ σ ≤ 1 ∧
      ((Aᴴ * A) *ᵥ v = ((σ ^ 2 : ℝ) : ℂ) • v) ∧ (σ ≠ 0 → P₁.toMatrix *ᵥ v = v) ∧
      ∃ w₀ w₁ v₁, (σ = 0 → w₀ = 0) ∧ P₀.toMatrix *ᵥ w₀ = w₀ ∧ P₀.comp.toMatrix *ᵥ w₁ = w₁ ∧
        P₁.comp.toMatrix *ᵥ v₁ = v₁ ∧
        U *ᵥ (P₁.toMatrix *ᵥ v) = (σ : ℂ) • w₀ + (Real.sqrt (1 - σ ^ 2) : ℂ) • w₁ ∧
        (Even d → altPhaseSeq U P₀ P₁ Φ *ᵥ (P₁.toMatrix *ᵥ v) =
          qspReflect Φ σ false false • (P₁.toMatrix *ᵥ v) + qspReflect Φ σ true false • v₁) ∧
        (¬Even d → altPhaseSeq U P₀ P₁ Φ *ᵥ (P₁.toMatrix *ᵥ v) =
          qspReflect Φ σ false false • w₀ + qspReflect Φ σ true false • w₁) := by
  let A := P₀.toMatrix * U * P₁.toMatrix
  let v := ((isHermitian_conjTranspose_mul_self A).eigenvectorUnitary : Matrix ι ι ℂ) *ᵥ
    Pi.single i 1
  obtain ⟨hvEig, hwEig, hweq, hA1⟩ := svTransform_basis_eq_diagonal hU P₀ P₁ i
  have hσ_mem := singularValue_mem_Icc hA1 i
  have hPw : P₁.toMatrix *ᵥ (P₁.toMatrix *ᵥ v) = P₁.toMatrix *ᵥ v := by
    rw [Matrix.mulVec_mulVec, P₁.idem]
  obtain ⟨w₀, w₁, v₁, hw₀_z, hw₀, hw₁, hv₁, hUv, hUv₁, hUhw₀, hUhw₁⟩ :=
    exists_jordan_quadruple hU P₀ P₁ hσ_mem.1 hσ_mem.2 hPw hwEig
  have hj := jordan_altPhaseSeq P₀ P₁ hw₀ hw₁ hPw hv₁ hUv hUv₁ hUhw₀ hUhw₁ Φ
  exact ⟨hσ_mem.1, hσ_mem.2, hvEig, hweq, w₀, w₁, v₁, hw₀_z, hw₀, hw₁, hv₁, hUv, hj.1, hj.2⟩

/-- Jordan reduction for odd-degree QSP polynomials ([GilyenSuLowWiebe2019], Theorem 17, p. 18). -/
theorem proj_altPhaseSeq_odd_of_qspReflect {U : Matrix ι ι ℂ} (hU : U ∈ unitaryGroup ι ℂ)
    (P₀ P₁ : OrthogonalProj ι) {d : ℕ} (hd : Odd d) (P : Polynomial ℂ) (Φ : Fin d → ℝ)
    (hΦ : ∀ x ∈ Set.Icc (-1 : ℝ) 1, qspReflect Φ x false false = P.eval (x : ℂ)) :
    P₀.toMatrix * altPhaseSeq U P₀ P₁ Φ * P₁.toMatrix =
      svTransformOdd (fun x => P.eval (x : ℂ)) (P₀.toMatrix * U * P₁.toMatrix) := by
  let A := P₀.toMatrix * U * P₁.toMatrix
  refine eq_of_eigenvector_cols (A := A) fun i => ?_
  let v := ((isHermitian_conjTranspose_mul_self A).eigenvectorUnitary : Matrix ι ι ℂ) *ᵥ
    Pi.single i 1
  obtain ⟨hσ0, hσ1, hvEig, hweq, w₀, w₁, _, hw₀_z, hw₀, hw₁, _, hUv, _, hjo⟩ :=
    jordan_altPhaseSeq_of_eigenvector hU P₀ P₁ Φ i
  have hj := hjo (Nat.not_even_iff_odd.mpr hd)
  change (P₀.toMatrix * altPhaseSeq U P₀ P₁ Φ * P₁.toMatrix) *ᵥ v =
    (A * svTransformEven (fun x => if x = 0 then 0 else P.eval (x : ℂ) / (x : ℂ)) A) *ᵥ v
  calc (P₀.toMatrix * altPhaseSeq U P₀ P₁ Φ * P₁.toMatrix) *ᵥ v
      = P₀.toMatrix *ᵥ (altPhaseSeq U P₀ P₁ Φ *ᵥ (P₁.toMatrix *ᵥ v)) := by
        simp only [← Matrix.mulVec_mulVec]
    _ = qspReflect Φ (singularValue A i) false false • w₀ := by
        rw [hj, mulVec_add, mulVec_smul, mulVec_smul, hw₀,
          show P₀.toMatrix *ᵥ w₁ = 0 by
            rw [← hw₁, Matrix.mulVec_mulVec, OrthogonalProj.mul_comp, zero_mulVec],
          smul_zero, add_zero]
    _ = (A * svTransformEven (fun x => if x = 0 then 0 else P.eval (x : ℂ) / (x : ℂ)) A) *ᵥ v := by
        rw [hΦ _ ⟨by linarith, hσ1⟩, ← Matrix.mulVec_mulVec,
          svTransformEven_mulVec_of_eigenvector A _ v hσ0 hvEig]
        by_cases hσz : singularValue A i = 0
        · simp only [show singularValue (P₀.toMatrix * U * P₁.toMatrix) i = 0 from hσz,
            ite_true, zero_smul, mulVec_zero, hw₀_z hσz, smul_zero]
        · have hwv : P₁.toMatrix *ᵥ v = v := hweq hσz
          have hAv : A *ᵥ v = (singularValue A i : ℂ) • w₀ := by
            have hu := congrArg (P₀.toMatrix *ᵥ ·) hUv
            rw [mulVec_add, mulVec_smul, mulVec_smul, hw₀, show P₀.toMatrix *ᵥ w₁ = 0 by
                rw [← hw₁, Matrix.mulVec_mulVec, OrthogonalProj.mul_comp, zero_mulVec],
              smul_zero, add_zero, hwv] at hu
            calc A *ᵥ v = P₀.toMatrix *ᵥ (U *ᵥ v) := by
                  simp only [A, ← Matrix.mulVec_mulVec, hwv]
              _ = _ := hu
          have hσc : (singularValue A i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσz
          dsimp only [A] at hσz hσc hAv ⊢
          simp only [hσz, ite_false, mulVec_smul, hAv, smul_smul]
          rw [div_mul_cancel₀ _ hσc]

/-- Jordan reduction for even-degree QSP polynomials ([GilyenSuLowWiebe2019], Theorem 17, p. 18). -/
theorem proj_altPhaseSeq_even_of_qspReflect {U : Matrix ι ι ℂ} (hU : U ∈ unitaryGroup ι ℂ)
    (P₀ P₁ : OrthogonalProj ι) {d : ℕ} (hd : Even d) (P : Polynomial ℂ) (Φ : Fin d → ℝ)
    (hΦ : ∀ x ∈ Set.Icc (-1 : ℝ) 1, qspReflect Φ x false false = P.eval (x : ℂ)) :
    P₁.toMatrix * altPhaseSeq U P₀ P₁ Φ * P₁.toMatrix =
      P₁.toMatrix *
        svTransformEven (fun x => P.eval (x : ℂ)) (P₀.toMatrix * U * P₁.toMatrix) *
        P₁.toMatrix := by
  let A := P₀.toMatrix * U * P₁.toMatrix
  refine eq_of_eigenvector_cols (A := A) fun i => ?_
  let v := ((isHermitian_conjTranspose_mul_self A).eigenvectorUnitary : Matrix ι ι ℂ) *ᵥ
    Pi.single i 1
  obtain ⟨hσ0, hσ1, _, _, _, _, v₁, _, _, _, hv₁, _, hje, _⟩ :=
    jordan_altPhaseSeq_of_eigenvector hU P₀ P₁ Φ i
  have hj := hje hd
  have hPw : P₁.toMatrix *ᵥ (P₁.toMatrix *ᵥ v) = P₁.toMatrix *ᵥ v := by
    rw [Matrix.mulVec_mulVec, P₁.idem]
  change (P₁.toMatrix * altPhaseSeq U P₀ P₁ Φ * P₁.toMatrix) *ᵥ v =
    (P₁.toMatrix * svTransformEven (fun x => P.eval (x : ℂ)) A * P₁.toMatrix) *ᵥ v
  calc (P₁.toMatrix * altPhaseSeq U P₀ P₁ Φ * P₁.toMatrix) *ᵥ v
      = P₁.toMatrix *ᵥ (altPhaseSeq U P₀ P₁ Φ *ᵥ (P₁.toMatrix *ᵥ v)) := by
        simp only [← Matrix.mulVec_mulVec]
    _ = P.eval (singularValue A i : ℂ) • (P₁.toMatrix *ᵥ v) := by
        rw [hj, mulVec_add, mulVec_smul, mulVec_smul, hPw, show P₁.toMatrix *ᵥ v₁ = 0 by
            rw [← hv₁, Matrix.mulVec_mulVec, OrthogonalProj.mul_comp, zero_mulVec],
          smul_zero, add_zero, hΦ _ ⟨by linarith, hσ1⟩]
    _ = (P₁.toMatrix * svTransformEven (fun x => P.eval (x : ℂ)) A * P₁.toMatrix) *ᵥ v := by
        have hwEig := (svTransform_basis_eq_diagonal hU P₀ P₁ i).2.1
        simp only [← Matrix.mulVec_mulVec]
        rw [svTransformEven_mulVec_of_eigenvector A _ (P₁.toMatrix *ᵥ v) hσ0 hwEig, mulVec_smul,
          hPw]

end Theorem17

/-! ### Phase Existence and Real-Polynomial LCU QSVT (Theorem 17 & Corollary 18) -/

section Existence

/-- Uniform phase existence for odd QSP polynomials ([GilyenSuLowWiebe2019], Theorem 17, p. 18). -/
theorem exists_altPhaseSeq_odd {d : ℕ} (hd : Odd d) (P : Polynomial ℂ)
    (hP_deg : P.natDegree ≤ d) (hP_par : HasParity P d)
    (hP_le : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ‖P.eval (x : ℂ)‖ ≤ 1)
    (hP_ge : ∀ x : ℝ, 1 ≤ |x| → 1 ≤ ‖P.eval (x : ℂ)‖) :
    ∃ Φ : Fin d → ℝ, ∀ {ι : Type*} [Fintype ι] [DecidableEq ι]
      {U : Matrix ι ι ℂ} (_ : U ∈ unitaryGroup ι ℂ) (P₀ P₁ : OrthogonalProj ι),
      P₀.toMatrix * altPhaseSeq U P₀ P₁ Φ * P₁.toMatrix =
        svTransformOdd (fun x => P.eval (x : ℂ)) (P₀.toMatrix * U * P₁.toMatrix) := by
  have hd1 : 1 ≤ d := Nat.pos_of_ne_zero fun h => by subst h; simp at hd
  obtain ⟨Φ, hΦ, _, _⟩ := exists_qspReflect_of_P hd1 P hP_deg hP_par hP_le hP_ge
    fun hev => absurd hev (Nat.not_even_iff_odd.mpr hd)
  exact ⟨Φ, fun hU P₀ P₁ => proj_altPhaseSeq_odd_of_qspReflect hU P₀ P₁ hd P Φ hΦ⟩

/-- Uniform phase existence for even QSP polynomials ([GilyenSuLowWiebe2019], Theorem 17, p. 18). -/
theorem exists_altPhaseSeq_even {d : ℕ} (hd1 : 1 ≤ d) (hd : Even d) (P : Polynomial ℂ)
    (hP_deg : P.natDegree ≤ d) (hP_par : HasParity P d)
    (hP_le : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ‖P.eval (x : ℂ)‖ ≤ 1)
    (hP_ge : ∀ x : ℝ, 1 ≤ |x| → 1 ≤ ‖P.eval (x : ℂ)‖)
    (hP_imag : ∀ x : ℝ, 1 ≤ ‖P.eval (Complex.I * (x : ℂ))‖) :
    ∃ Φ : Fin d → ℝ, ∀ {ι : Type*} [Fintype ι] [DecidableEq ι]
      {U : Matrix ι ι ℂ} (_ : U ∈ unitaryGroup ι ℂ) (P₀ P₁ : OrthogonalProj ι),
      P₁.toMatrix * altPhaseSeq U P₀ P₁ Φ * P₁.toMatrix =
        P₁.toMatrix *
          svTransformEven (fun x => P.eval (x : ℂ)) (P₀.toMatrix * U * P₁.toMatrix) *
          P₁.toMatrix := by
  obtain ⟨Φ, hΦ, _, _⟩ := exists_qspReflect_of_P hd1 P hP_deg hP_par hP_le hP_ge fun _ => hP_imag
  exact ⟨Φ, fun hU P₀ P₁ => proj_altPhaseSeq_even_of_qspReflect hU P₀ P₁ hd P Φ hΦ⟩

/-- Controlled alternating phase sequence `|0⟩⟨0| ⊗ U_Φ + |1⟩⟨1| ⊗ U_{-Φ}`
([GilyenSuLowWiebe2019], Corollary 18, p. 19). -/
noncomputable def qspRealCtrlU {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℂ) (P₀ P₁ : OrthogonalProj ι) {d : ℕ} (Φ : Fin d → ℝ) :
    Matrix (Bool × ι) (Bool × ι) ℂ :=
  lcuSelect (fun b : Bool => altPhaseSeq U P₀ P₁ (if b then -Φ else Φ))

theorem qspRealCtrlU_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ unitaryGroup ι ℂ) (P₀ P₁ : OrthogonalProj ι)
    {d : ℕ} (Φ : Fin d → ℝ) :
    qspRealCtrlU U P₀ P₁ Φ ∈ unitaryGroup (Bool × ι) ℂ :=
  lcuSelect_mem_unitaryGroup fun b => by split_ifs <;> exact altPhaseSeq_mem_unitaryGroup hU P₀ P₁ _

theorem blockExtract_hadamard_qspRealCtrlU {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℂ) (P₀ P₁ : OrthogonalProj ι) {d : ℕ} (Φ : Fin d → ℝ) :
    blockExtract false ((Cslib.Quantum.Gate.hadamardMatrix ⊗ₖ (1 : Matrix ι ι ℂ)) *
      qspRealCtrlU U P₀ P₁ Φ * (Cslib.Quantum.Gate.hadamardMatrix ⊗ₖ (1 : Matrix ι ι ℂ))) =
      (1 / 2 : ℂ) • (altPhaseSeq U P₀ P₁ Φ + altPhaseSeq U P₀ P₁ (-Φ)) := by
  have hsqrt : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 / 2 := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hsumL : ∀ (f : ι → ℂ) (k : ι), (∑ x : ι, if x = k then f x else 0) = f k := fun f k => by
    simp
  have hsumR : ∀ (f : ι → ℂ) (k : ι), (∑ x : ι, if k = x then f x else 0) = f k := fun f k => by
    simp
  ext i j
  simp only [blockExtract_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool,
    kroneckerMap_apply, Matrix.one_apply, qspRealCtrlU, lcuSelect,
    Cslib.Quantum.Gate.hadamardMatrix, Bool.false_and, ↓reduceIte, one_mul, mul_one, mul_ite,
    ite_mul, zero_mul, mul_zero, add_zero, zero_add, Finset.sum_const_zero, hsumL, hsumR,
    Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, Bool.true_eq_false, Bool.false_eq_true,
    Bool.and_false]
  calc (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * altPhaseSeq U P₀ P₁ (-Φ) i j * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) +
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * altPhaseSeq U P₀ P₁ Φ i j * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
      = ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) *
          (altPhaseSeq U P₀ P₁ Φ i j + altPhaseSeq U P₀ P₁ (-Φ) i j) := by ring
    _ = 1 / 2 * (altPhaseSeq U P₀ P₁ Φ i j + altPhaseSeq U P₀ P₁ (-Φ) i j) := by rw [hsqrt]

/-- Uniform real-polynomial QSVT via LCU of `Φ` and `-Φ` ([GilyenSuLowWiebe2019], Corollary 18,
p. 19). -/
theorem exists_altPhaseSeq_of_real {d : ℕ} (hd1 : 1 ≤ d) (P_R : Polynomial ℝ)
    (hP_deg : P_R.natDegree ≤ d) (hP_par : HasParity P_R d)
    (hP_le : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |P_R.eval x| ≤ 1) :
    ∃ Φ : Fin d → ℝ, ∀ {ι : Type*} [Fintype ι] [DecidableEq ι]
      {U : Matrix ι ι ℂ} (_ : U ∈ unitaryGroup ι ℂ) (P₀ P₁ : OrthogonalProj ι),
      let W := (Cslib.Quantum.Gate.hadamardMatrix ⊗ₖ (1 : Matrix ι ι ℂ)) *
        qspRealCtrlU U P₀ P₁ Φ * (Cslib.Quantum.Gate.hadamardMatrix ⊗ₖ (1 : Matrix ι ι ℂ))
      (Odd d → P₀.toMatrix * blockExtract false W * P₁.toMatrix =
        svTransformOdd (fun x => Complex.ofReal (P_R.eval x)) (P₀.toMatrix * U * P₁.toMatrix)) ∧
      (Even d → P₁.toMatrix * blockExtract false W * P₁.toMatrix =
        P₁.toMatrix *
          svTransformEven (fun x => Complex.ofReal (P_R.eval x)) (P₀.toMatrix * U * P₁.toMatrix) *
          P₁.toMatrix) := by
  obtain ⟨P, Φ, _, _, hreP, hΦ, _⟩ := exists_qspReflect_of_real hd1 P_R hP_deg hP_par hP_le
  have hΦs : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      qspReflect (-Φ) x false false = (starPoly P).eval (x : ℂ) := fun x hx => by
    rw [qspReflect_neg, hΦ x hx, starPoly_eval_ofReal]
  have hre : (fun x : ℝ => (1 / 2 : ℂ) * (P.eval (x : ℂ) + (starPoly P).eval (x : ℂ))) =
      fun x => Complex.ofReal (P_R.eval x) := by
    ext x; exact half_eval_add_starPoly_eq_rePoly hreP x
  refine ⟨Φ, fun {ι} _ _ {U} hU P₀ P₁ => ?_⟩
  dsimp only
  rw [blockExtract_hadamard_qspRealCtrlU]
  constructor
  · intro hodd
    have h1 := proj_altPhaseSeq_odd_of_qspReflect hU P₀ P₁ hodd P Φ hΦ
    have h2 := proj_altPhaseSeq_odd_of_qspReflect hU P₀ P₁ hodd (starPoly P) (-Φ) hΦs
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, h1, h2]
    rw [← svTransformOdd_add, ← svTransformOdd_smul, hre]
  · intro hev
    have h1 := proj_altPhaseSeq_even_of_qspReflect hU P₀ P₁ hev P Φ hΦ
    have h2 := proj_altPhaseSeq_even_of_qspReflect hU P₀ P₁ hev (starPoly P) (-Φ) hΦs
    calc P₁.toMatrix *
          ((1 / 2 : ℂ) • (altPhaseSeq U P₀ P₁ Φ + altPhaseSeq U P₀ P₁ (-Φ))) * P₁.toMatrix
        = (1 / 2 : ℂ) • (P₁.toMatrix * altPhaseSeq U P₀ P₁ Φ * P₁.toMatrix +
            P₁.toMatrix * altPhaseSeq U P₀ P₁ (-Φ) * P₁.toMatrix) := by
          simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul]
      _ = (1 / 2 : ℂ) • (P₁.toMatrix * (svTransformEven (fun x => P.eval (x : ℂ))
              (P₀.toMatrix * U * P₁.toMatrix) +
            svTransformEven (fun x => (starPoly P).eval (x : ℂ)) (P₀.toMatrix * U * P₁.toMatrix)) *
            P₁.toMatrix) := by
          rw [h1, h2]; simp only [Matrix.mul_add, Matrix.add_mul]
      _ = P₁.toMatrix * svTransformEven
            (fun x => (1 / 2 : ℂ) * (P.eval (x : ℂ) + (starPoly P).eval (x : ℂ)))
            (P₀.toMatrix * U * P₁.toMatrix) * P₁.toMatrix := by
          rw [← svTransformEven_add, ← Matrix.smul_mul, ← Matrix.mul_smul, ← svTransformEven_smul]
      _ = _ := by rw [hre]

end Existence

/-! ### Ancilla Block Extraction (`blockExtract_altPhaseSeq_odd`, `_even`) -/

section AncillaBlock

variable {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]

private lemma blockExtract_ancillaProj_conj (k₀ : κ) (X : Matrix (κ × ι) (κ × ι) ℂ) :
    blockExtract k₀ (ancillaProj k₀ * X * ancillaProj k₀) = blockExtract k₀ X := by
  let K := ancillaKet (ι := ι) k₀
  have hKK : Kᴴ * K = 1 := conjTranspose_ancillaKet_mul_ancillaKet k₀
  calc blockExtract k₀ (ancillaProj k₀ * X * ancillaProj k₀)
      = Kᴴ * ((K * Kᴴ) * X * (K * Kᴴ)) * K := by
        rw [blockExtract_eq_conjTranspose_mul k₀, ancillaKet_mul_conjTranspose]
    _ = (Kᴴ * K) * (Kᴴ * X * K) * (Kᴴ * K) := by simp only [Matrix.mul_assoc]
    _ = blockExtract k₀ X := by
        rw [hKK, one_mul, mul_one, ← blockExtract_eq_conjTranspose_mul]

private lemma ancillaProj_conj_ancillaProj (k₀ : κ) (U : Matrix (κ × ι) (κ × ι) ℂ) :
    ancillaProj k₀ * U * ancillaProj k₀ = ancillaKet k₀ * blockExtract k₀ U * (ancillaKet k₀)ᴴ := by
  calc ancillaProj k₀ * U * ancillaProj k₀
      = (ancillaKet k₀ * (ancillaKet k₀)ᴴ) * U * (ancillaKet k₀ * (ancillaKet k₀)ᴴ) := by
        rw [ancillaKet_mul_conjTranspose]
    _ = ancillaKet k₀ * ((ancillaKet k₀)ᴴ * U * ancillaKet k₀) * (ancillaKet k₀)ᴴ := by
        simp only [Matrix.mul_assoc]
    _ = ancillaKet k₀ * blockExtract k₀ U * (ancillaKet k₀)ᴴ := by
        rw [← blockExtract_eq_conjTranspose_mul]

private lemma blockExtract_svTransformEven_ancillaProj (k₀ : κ)
    (U : Matrix (κ × ι) (κ × ι) ℂ) (f : ℝ → ℂ) :
    blockExtract k₀ (svTransformEven f (ancillaProj k₀ * U * ancillaProj k₀)) =
      svTransformEven f (blockExtract k₀ U) := by
  rw [blockExtract_eq_conjTranspose_mul k₀, ancillaProj_conj_ancillaProj k₀ U]
  exact svTransformEven_isometry_conj (conjTranspose_ancillaKet_mul_ancillaKet k₀)
    (conjTranspose_ancillaKet_mul_ancillaKet k₀) _ f

theorem blockExtract_altPhaseSeq_odd {U : Matrix (κ × ι) (κ × ι) ℂ}
    (hU : U ∈ unitaryGroup (κ × ι) ℂ) (k₀ : κ) {d : ℕ} (hd : Odd d) (P : Polynomial ℂ)
    (Φ : Fin d → ℝ) (hΦ : ∀ x ∈ Set.Icc (-1 : ℝ) 1, qspReflect Φ x false false = P.eval (x : ℂ)) :
    blockExtract k₀ (altPhaseSeq U (OrthogonalProj.ancilla k₀) (OrthogonalProj.ancilla k₀) Φ) =
      svTransformOdd (fun x => P.eval (x : ℂ)) (blockExtract k₀ U) := by
  let P₀ := OrthogonalProj.ancilla (ι := ι) k₀
  have hblk := blockExtract_ancillaProj_conj k₀ (altPhaseSeq U P₀ P₀ Φ)
  change blockExtract k₀ (P₀.toMatrix * altPhaseSeq U P₀ P₀ Φ * P₀.toMatrix) =
    blockExtract k₀ (altPhaseSeq U P₀ P₀ Φ) at hblk
  rw [← hblk, proj_altPhaseSeq_odd_of_qspReflect hU P₀ P₀ hd P Φ hΦ,
    blockExtract_eq_conjTranspose_mul k₀]
  change (ancillaKet k₀)ᴴ * svTransformOdd (fun x => P.eval (x : ℂ))
    (ancillaProj k₀ * U * ancillaProj k₀) * ancillaKet k₀ = _
  rw [ancillaProj_conj_ancillaProj k₀ U]
  exact svTransformOdd_isometry_conj (conjTranspose_ancillaKet_mul_ancillaKet k₀)
    (conjTranspose_ancillaKet_mul_ancillaKet k₀) _ _

theorem blockExtract_altPhaseSeq_even {U : Matrix (κ × ι) (κ × ι) ℂ}
    (hU : U ∈ unitaryGroup (κ × ι) ℂ) (k₀ : κ) {d : ℕ} (hd : Even d) (P : Polynomial ℂ)
    (Φ : Fin d → ℝ) (hΦ : ∀ x ∈ Set.Icc (-1 : ℝ) 1, qspReflect Φ x false false = P.eval (x : ℂ)) :
    blockExtract k₀ (altPhaseSeq U (OrthogonalProj.ancilla k₀) (OrthogonalProj.ancilla k₀) Φ) =
      svTransformEven (fun x => P.eval (x : ℂ)) (blockExtract k₀ U) := by
  let P₀ := OrthogonalProj.ancilla (ι := ι) k₀
  rw [← blockExtract_ancillaProj_conj k₀ (altPhaseSeq U P₀ P₀ Φ)]
  change blockExtract k₀ (P₀.toMatrix * altPhaseSeq U P₀ P₀ Φ * P₀.toMatrix) = _
  rw [proj_altPhaseSeq_even_of_qspReflect hU P₀ P₀ hd P Φ hΦ]
  change blockExtract k₀ (ancillaProj k₀ *
    svTransformEven (fun x => P.eval (x : ℂ)) (ancillaProj k₀ * U * ancillaProj k₀) *
    ancillaProj k₀) = _
  rw [blockExtract_ancillaProj_conj k₀]
  exact blockExtract_svTransformEven_ancillaProj k₀ U _

end AncillaBlock

end Cslib.Quantum.QSVT
