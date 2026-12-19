/-
Copyright (c) 2026 Karn Seth, Davide Paglieri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Davide Paglieri
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Quantum.Clifford
public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import CslibFrontier.Foundations.Quantum.Pauli

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Single-Qubit Pauli Bases, Shadow Channel, and Traceless Decomposition

Single-qubit foundations for [Huang, Kueng, and Preskill][HuangKuengPreskill2020] randomized Pauli
classical shadows: the three Pauli measurement bases, six stabilizer eigenstates, exact
depolarizing shadow channel and inverse, and traceless Hermitian decomposition.

## Main definitions

* `Cslib.Quantum.PauliBasis`, `Cslib.Quantum.pauliBasisMatrix`, `Cslib.Quantum.pauliEigenvec`:
  single-qubit Pauli bases, matrices, and six unit stabilizer eigenstates.
* `Cslib.Quantum.singleQubitShadowChannel`, `Cslib.Quantum.singleQubitShadowChannelInv`,
  `Cslib.Quantum.singleQubitSnapshot`: single-qubit depolarizing channel, inverse, and snapshot.
* `Cslib.Quantum.tracelessPart`: traceless component `O - (tr(O) / d) I`.

## Main results

* `Cslib.Quantum.pureState_pauliEigenvec`: `|ψ_{b,s}⟩⟨ψ_{b,s}| = (I + (-1)^s P_b) / 2`.
* `Cslib.Quantum.singleQubitShadowChannel_eq`: `M₁(A) = (A + tr(A) I) / 3`.
* `Cslib.Quantum.singleQubitShadowChannelInv_comp`,
  `Cslib.Quantum.singleQubitShadowChannel_comp_inv`, `Cslib.Quantum.singleQubitSnapshot_eq`:
  channel inversion and explicit snapshot formula.

## References

* [H.-Y. Huang, R. Kueng, and J. Preskill, *Predicting many properties of a quantum system from
  very few measurements*][HuangKuengPreskill2020].
-/

set_option autoImplicit false

namespace Cslib.Quantum

public section

/-! ### Single-qubit Pauli bases and six stabilizer eigenstates -/

/-- The three single-qubit Pauli measurement bases (`X`, `Y`, `Z`). -/
inductive PauliBasis : Type
  | X
  | Y
  | Z
  deriving DecidableEq, Repr

/-- `PauliBasis` is finite with cardinality `3`. -/
instance : Fintype PauliBasis where
  elems := {.X, .Y, .Z}
  complete b := by cases b <;> simp

/-- `PauliBasis` has cardinality `3`. -/
@[simp]
theorem card_pauliBasis : Fintype.card PauliBasis = 3 := by rfl

/-- Sums over `PauliBasis` expand as `f .X + f .Y + f .Z`. -/
theorem sum_pauliBasis {M : Type*} [AddCommMonoid M] (f : PauliBasis → M) :
    ∑ b : PauliBasis, f b = f .X + f .Y + f .Z := by
  change ∑ b ∈ ({.X, .Y, .Z} : Finset PauliBasis), f b = _
  simp [add_assoc]

/-- Canonical `2 × 2` Pauli matrix for each `PauliBasis`, reusing `pauliX`, `pauliY`, `pauliZ`. -/
noncomputable def pauliBasisMatrix : PauliBasis → Matrix Bool Bool ℂ
  | .X => pauliX
  | .Y => pauliY
  | .Z => pauliZ

/-- `pauliBasisMatrix .X` is `pauliX`. -/
@[simp]
theorem pauliBasisMatrix_X : pauliBasisMatrix .X = pauliX := by rfl

/-- `pauliBasisMatrix .Y` is `pauliY`. -/
@[simp]
theorem pauliBasisMatrix_Y : pauliBasisMatrix .Y = pauliY := by rfl

/-- `pauliBasisMatrix .Z` is `pauliZ`. -/
@[simp]
theorem pauliBasisMatrix_Z : pauliBasisMatrix .Z = pauliZ := by rfl

/-- Every single-qubit Pauli basis matrix is Hermitian. -/
theorem pauliBasisMatrix_isHermitian : ∀ b : PauliBasis, (pauliBasisMatrix b).IsHermitian
  | .X => pauliX_isHermitian
  | .Y => pauliY_isHermitian
  | .Z => pauliZ_isHermitian

/-- Every single-qubit Pauli basis matrix squares to `1`. -/
@[simp]
theorem pauliBasisMatrix_mul_self : ∀ b : PauliBasis, pauliBasisMatrix b * pauliBasisMatrix b = 1
  | .X => pauliX_mul_self
  | .Y => pauliY_mul_self
  | .Z => pauliZ_mul_self

/-- Every single-qubit Pauli basis matrix is traceless. -/
@[simp]
theorem trace_pauliBasisMatrix (b : PauliBasis) : (pauliBasisMatrix b).trace = 0 := by
  cases b <;> simp [Matrix.trace, pauliBasisMatrix]

/-- Hilbert–Schmidt orthogonality of the single-qubit Pauli matrices. -/
theorem trace_pauliBasisMatrix_mul (b b' : PauliBasis) :
    (pauliBasisMatrix b * pauliBasisMatrix b').trace = if b = b' then 2 else 0 := by
  cases b <;> cases b' <;>
    simp [Matrix.trace, Matrix.mul_apply, pauliBasisMatrix] <;> ring

private theorem pauli_expansion_singleQubit (A : Matrix Bool Bool ℂ) :
    A = (2 : ℂ)⁻¹ • (A.trace • (1 : Matrix Bool Bool ℂ) +
      ∑ b : PauliBasis, (pauliBasisMatrix b * A).trace • pauliBasisMatrix b) := by
  ext i j
  rw [sum_pauliBasis]
  cases i <;> cases j <;>
    simp [Matrix.trace, Matrix.mul_apply, pauliBasisMatrix]
  · ring
  · linear_combination (2 : ℂ)⁻¹ * (A false true - A true false) * Complex.I_sq
  · linear_combination (2 : ℂ)⁻¹ * (A true false - A false true) * Complex.I_sq
  · ring

/-- The six single-qubit Pauli stabilizer unit eigenstates: `s = false` is the `+1` eigenstate
and `s = true` is the `-1` eigenstate of `pauliBasisMatrix b`. -/
noncomputable def pauliEigenvec (b : PauliBasis) (s : Bool) : EuclideanSpace ℂ Bool :=
  WithLp.toLp 2 fun c : Bool =>
    let r : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
    match b with
    | .Z => if s = c then 1 else 0
    | .X => (if s && c then -1 else 1) * r
    | .Y => (if c then (if s then -Complex.I else Complex.I) else 1) * r

/-- Every single-qubit Pauli stabilizer eigenstate has unit Euclidean norm. -/
theorem norm_pauliEigenvec (b : PauliBasis) (s : Bool) : ‖pauliEigenvec b s‖ = 1 := by
  have hsq : ‖pauliEigenvec b s‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_bool]
    cases b <;> cases s <;>
      simp [pauliEigenvec, norm_inv, Complex.norm_real, Complex.norm_I] <;> ring
  nlinarith [norm_nonneg (pauliEigenvec b s)]

/-- Closed-form eigenprojector identity `|ψ_{b,s}⟩⟨ψ_{b,s}| = (I + (-1)^s P_b) / 2`. -/
theorem pureState_pauliEigenvec (b : PauliBasis) (s : Bool) :
    pureState (pauliEigenvec b s) =
      (2 : ℂ)⁻¹ • (1 + (if s then (-1 : ℂ) else 1) • pauliBasisMatrix b) := by
  ext i j
  have hconj : star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
  have hsq : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  cases b <;> cases s <;> cases i <;> cases j <;>
    simp only [pureState_apply, pauliEigenvec, pauliBasisMatrix, pauliX_apply, pauliY_apply,
      pauliZ_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul,
      Bool.false_eq_true, Bool.true_eq_false, Bool.not_false, Bool.not_true, Bool.and_false,
      Bool.false_and, Bool.and_true, ↓reduceIte, star_zero, star_one, star_neg, star_mul', hconj,
      Complex.star_def, Complex.conj_I, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul,
      mul_neg, neg_mul, neg_neg, mul_comm, mul_left_comm, hsq] <;>
    first | ring1 | linear_combination (-1 / 2 : ℂ) * Complex.I_sq

/-- Completeness relation `∑ s, |ψ_{b,s}⟩⟨ψ_{b,s}| = I` for each single-qubit Pauli basis. -/
theorem sum_pureState_pauliEigenvec (b : PauliBasis) :
    ∑ s : Bool, pureState (pauliEigenvec b s) = (1 : Matrix Bool Bool ℂ) := by
  ext i j
  simp [pureState_pauliEigenvec]
  ring

/-- Spectral decomposition `∑ s, (-1)^s |ψ_{b,s}⟩⟨ψ_{b,s}| = P_b` for each Pauli basis. -/
theorem sum_sign_smul_pureState_pauliEigenvec (b : PauliBasis) :
    ∑ s : Bool, (if s then (-1 : ℂ) else 1) • pureState (pauliEigenvec b s) =
      pauliBasisMatrix b := by
  ext i j
  simp [pureState_pauliEigenvec]
  ring

/-! ### Single-qubit randomized Pauli measurement channel and exact inverse -/

/-- The single-qubit randomized Pauli measurement channel
`M₁(A) = (1 / 3) ∑_{b ∈ {X,Y,Z}} ∑_{s ∈ Bool} tr(|ψ_{b,s}⟩⟨ψ_{b,s}| A) |ψ_{b,s}⟩⟨ψ_{b,s}|`. -/
noncomputable def singleQubitShadowChannel (A : Matrix Bool Bool ℂ) : Matrix Bool Bool ℂ :=
  (3 : ℂ)⁻¹ • ∑ b : PauliBasis, ∑ s : Bool,
    (pureState (pauliEigenvec b s) * A).trace • pureState (pauliEigenvec b s)

/-- Exact depolarizing formula `M₁(A) = (A + tr(A) I) / 3` for the single-qubit randomized
Pauli measurement channel. -/
theorem singleQubitShadowChannel_eq (A : Matrix Bool Bool ℂ) :
    singleQubitShadowChannel A = (3 : ℂ)⁻¹ • (A + A.trace • (1 : Matrix Bool Bool ℂ)) := by
  have hinner (b : PauliBasis) :
      (∑ s : Bool, (pureState (pauliEigenvec b s) * A).trace • pureState (pauliEigenvec b s)) =
        (2 : ℂ)⁻¹ • (A.trace • (1 : Matrix Bool Bool ℂ) +
          (pauliBasisMatrix b * A).trace • pauliBasisMatrix b) := by
    ext i j
    simp [pureState_pauliEigenvec, add_mul, Matrix.trace_smul, Matrix.trace_add]
    ring
  rw [singleQubitShadowChannel]
  simp_rw [hinner]
  rw [← Finset.smul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    card_pauliBasis, ← Nat.cast_smul_eq_nsmul ℂ]
  conv_rhs =>
    arg 2
    lhs
    rw [pauli_expansion_singleQubit A]
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul, Nat.cast_ofNat]
  ring

/-- The exact inverse `M₁⁻¹(B) = 3 B - tr(B) I` of the single-qubit randomized Pauli channel. -/
noncomputable def singleQubitShadowChannelInv (B : Matrix Bool Bool ℂ) : Matrix Bool Bool ℂ :=
  (3 : ℂ) • B - B.trace • (1 : Matrix Bool Bool ℂ)

/-- Formula specification for `singleQubitShadowChannelInv`. -/
theorem singleQubitShadowChannelInv_eq (B : Matrix Bool Bool ℂ) :
    singleQubitShadowChannelInv B = (3 : ℂ) • B - B.trace • (1 : Matrix Bool Bool ℂ) := by rfl

private theorem trace_singleQubitShadowChannelInv (B : Matrix Bool Bool ℂ) :
    (singleQubitShadowChannelInv B).trace = B.trace := by
  simp [singleQubitShadowChannelInv, Matrix.trace_sub, Matrix.trace_smul]
  ring

/-- Left inverse identity `M₁⁻¹(M₁(A)) = A`. -/
@[simp]
theorem singleQubitShadowChannelInv_comp (A : Matrix Bool Bool ℂ) :
    singleQubitShadowChannelInv (singleQubitShadowChannel A) = A := by
  rw [singleQubitShadowChannelInv, singleQubitShadowChannel_eq]
  have htr : ((3 : ℂ)⁻¹ • (A + A.trace • (1 : Matrix Bool Bool ℂ))).trace = A.trace := by
    simp [Matrix.trace_smul, Matrix.trace_add]
    ring
  rw [htr, smul_smul]
  norm_num

/-- Right inverse identity `M₁(M₁⁻¹(B)) = B`. -/
@[simp]
theorem singleQubitShadowChannel_comp_inv (B : Matrix Bool Bool ℂ) :
    singleQubitShadowChannel (singleQubitShadowChannelInv B) = B := by
  rw [singleQubitShadowChannel_eq, trace_singleQubitShadowChannelInv, singleQubitShadowChannelInv,
    sub_add_cancel, smul_smul]
  norm_num

/-- The single-qubit Pauli classical shadow snapshot `ρ̂_{b,s} = M₁⁻¹(|ψ_{b,s}⟩⟨ψ_{b,s}|)`. -/
noncomputable def singleQubitSnapshot (b : PauliBasis) (s : Bool) : Matrix Bool Bool ℂ :=
  singleQubitShadowChannelInv (pureState (pauliEigenvec b s))

/-- Explicit projector formula `singleQubitSnapshot b s = 3 |ψ_{b,s}⟩⟨ψ_{b,s}| - I`. -/
theorem singleQubitSnapshot_eq (b : PauliBasis) (s : Bool) :
    singleQubitSnapshot b s = (3 : ℂ) • pureState (pauliEigenvec b s) - 1 := by
  rw [singleQubitSnapshot, singleQubitShadowChannelInv,
    (isDensityMatrix_pureState (norm_pauliEigenvec b s)).trace_eq_one, one_smul]

/-- Pauli expansion `singleQubitSnapshot b s = (I + 3 (-1)^s P_b) / 2`. -/
theorem singleQubitSnapshot_pauli (b : PauliBasis) (s : Bool) :
    singleQubitSnapshot b s =
      (2 : ℂ)⁻¹ • (1 + (3 : ℂ) • (if s then (-1 : ℂ) else 1) • pauliBasisMatrix b) := by
  rw [singleQubitSnapshot_eq, pureState_pauliEigenvec]
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul]
  ring

/-- Every single-qubit Pauli shadow snapshot has trace `1`. -/
@[simp]
theorem trace_singleQubitSnapshot (b : PauliBasis) (s : Bool) :
    (singleQubitSnapshot b s).trace = 1 := by
  rw [singleQubitSnapshot, trace_singleQubitShadowChannelInv,
    (isDensityMatrix_pureState (norm_pauliEigenvec b s)).trace_eq_one]

/-! ### Traceless component -/

/-- The traceless component `O₀ = O - (tr(O) / d) I` of a matrix on `ℂ^ι`. -/
noncomputable def tracelessPart {ι : Type*} [Fintype ι] [DecidableEq ι]
    (O : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  O - ((Fintype.card ι : ℂ)⁻¹ * O.trace) • (1 : Matrix ι ι ℂ)

/-- Formula specification for `tracelessPart`. -/
theorem tracelessPart_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (O : Matrix ι ι ℂ) :
    tracelessPart O = O - ((Fintype.card ι : ℂ)⁻¹ * O.trace) • (1 : Matrix ι ι ℂ) := by rfl

/-- The traceless component of any matrix on a nonempty register has trace `0`. -/
@[simp]
theorem trace_tracelessPart {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (O : Matrix ι ι ℂ) : (tracelessPart O).trace = 0 := by
  have hd : (Fintype.card ι : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [tracelessPart, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul]
  field_simp [hd]
  ring

/-- The traceless component of a Hermitian matrix is Hermitian. -/
theorem isHermitian_tracelessPart {ι : Type*} [Fintype ι] [DecidableEq ι]
    {O : Matrix ι ι ℂ} (hO : O.IsHermitian) : (tracelessPart O).IsHermitian := by
  have htr : star O.trace = O.trace := by rw [← Matrix.trace_conjTranspose, hO.eq]
  simp [tracelessPart, Matrix.IsHermitian, hO.eq, htr, mul_comm]

end

end Cslib.Quantum
