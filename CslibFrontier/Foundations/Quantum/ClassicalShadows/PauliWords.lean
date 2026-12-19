/-
Copyright (c) 2026 Karn Seth, Davide Paglieri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Davide Paglieri
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Quantum.ClassicalShadows.Protocol
public import CslibFrontier.Foundations.Quantum.PauliTwirl

import CslibFrontier.Foundations.Data.BitString.Sign.BigOperators
import Mathlib.Tactic.Ring

/-!
# Hermitian Multi-Qubit Pauli Strings and Completeness

Hermitian `n`-qubit Pauli strings (`pauliOpMatrix`, `pauliWordMatrix`), their support/weight
metadata, the exact phase bridge to `Cslib.Quantum.pauliString`, Hilbert–Schmidt orthogonality,
and Pauli basis completeness.

## Main definitions

* `Cslib.Quantum.pauliOpMatrix`, `Cslib.Quantum.pauliWordMatrix`, `Cslib.Quantum.pauliSupport`,
  `Cslib.Quantum.pauliWeight`, `Cslib.Quantum.pauliWordXBits`, `Cslib.Quantum.pauliWordZBits`,
  `Cslib.Quantum.pauliWordYCount`: Hermitian multi-qubit Pauli strings and weight metadata.

## Main results

* `Cslib.Quantum.pauliWordMatrix_eq_smul_pauliString`: exact phase bridge to
  `Cslib.Quantum.pauliString`.
* `Cslib.Quantum.isHermitian_pauliWordMatrix`, `Cslib.Quantum.trace_pauliWordMatrix_mul`,
  `Cslib.Quantum.eq_sum_pauliWordMatrix`: Hermiticity, Hilbert–Schmidt orthogonality, and Pauli
  basis completeness.

## References

* [H.-Y. Huang, R. Kueng, and J. Preskill, *Predicting many properties of a quantum system from
  very few measurements*][HuangKuengPreskill2020].
-/

set_option autoImplicit false

namespace Cslib.Quantum

public section

/-! ### `n`-qubit Hermitian Pauli strings and `PauliTwirl` bridge -/

section PauliWords

/-- Single-qubit Pauli operator indexed by `Option PauliBasis` (`none ↦ I`, `some b ↦ σ_b`). -/
noncomputable def pauliOpMatrix : Option PauliBasis → Matrix Bool Bool ℂ
  | none => 1
  | some b => pauliBasisMatrix b

/-- `pauliOpMatrix none` is the `2 × 2` identity matrix. -/
@[simp]
theorem pauliOpMatrix_none : pauliOpMatrix none = 1 := by rfl

/-- `pauliOpMatrix (some b)` is `pauliBasisMatrix b`. -/
@[simp]
theorem pauliOpMatrix_some (b : PauliBasis) :
    pauliOpMatrix (some b) = pauliBasisMatrix b := by rfl

/-- Every single-qubit Pauli operator (`I, X, Y, Z`) is Hermitian. -/
theorem isHermitian_pauliOpMatrix : ∀ p : Option PauliBasis, (pauliOpMatrix p).IsHermitian
  | none => Matrix.isHermitian_one
  | some b => pauliBasisMatrix_isHermitian b

/-- Every single-qubit Pauli operator squares to `1`. -/
@[simp]
theorem pauliOpMatrix_mul_self : ∀ p : Option PauliBasis,
    pauliOpMatrix p * pauliOpMatrix p = 1
  | none => Matrix.mul_one 1
  | some b => pauliBasisMatrix_mul_self b

private theorem trace_pauliOpMatrix_mul (p q : Option PauliBasis) :
    (pauliOpMatrix p * pauliOpMatrix q).trace = if p = q then 2 else 0 := by
  cases p <;> cases q <;> simp [trace_pauliBasisMatrix_mul, Matrix.trace_one]

/-- Binary `X`-exponent vector of a Pauli word (`X` and `Y` sites carry `true`). -/
def pauliWordXBits {ι : Type*} (w : ι → Option PauliBasis) : ι → Bool :=
  fun i => match w i with
    | some .X => true
    | some .Y => true
    | _ => false

/-- Entrywise specification of `pauliWordXBits`. -/
@[simp]
theorem pauliWordXBits_apply {ι : Type*} (w : ι → Option PauliBasis) (i : ι) :
    pauliWordXBits w i =
      match w i with | some .X => true | some .Y => true | _ => false := by rfl

/-- Binary `Z`-exponent vector of a Pauli word (`Z` and `Y` sites carry `true`). -/
def pauliWordZBits {ι : Type*} (w : ι → Option PauliBasis) : ι → Bool :=
  fun i => match w i with
    | some .Z => true
    | some .Y => true
    | _ => false

/-- Entrywise specification of `pauliWordZBits`. -/
@[simp]
theorem pauliWordZBits_apply {ι : Type*} (w : ι → Option PauliBasis) (i : ι) :
    pauliWordZBits w i =
      match w i with | some .Z => true | some .Y => true | _ => false := by rfl

private theorem singleQubit_pauliOpMatrix_eq (p : Option PauliBasis) (y z : Bool) :
    pauliOpMatrix p y z =
      if z = y + (match p with | some .X => true | some .Y => true | _ => false) then
        (if p = some .Y then Complex.I else 1) *
          (Cslib.BitString.signVal
            ((match p with | some .Z => true | some .Y => true | _ => false) * z) : ℂ)
      else 0 := by
  have hadd : ∀ a b : Bool, a + b = xor a b := by decide
  have hmul : ∀ a b : Bool, a * b = (a && b) := by decide
  cases p with
  | none => cases y <;> cases z <;> simp [pauliOpMatrix, Cslib.BitString.signVal, hadd, hmul]
  | some b =>
    cases b <;> cases y <;> cases z <;> simp [pauliOpMatrix, Cslib.BitString.signVal, hadd, hmul]

variable {ι : Type*} [Fintype ι]

/-- Hermitian `n`-qubit Pauli string `P_w = ⨂_i pauliOpMatrix (w i)`. -/
noncomputable def pauliWordMatrix (w : ι → Option PauliBasis) :
    Matrix (ι → Bool) (ι → Bool) ℂ :=
  qubitTensor fun i => pauliOpMatrix (w i)

/-- Specification equation for `pauliWordMatrix`. -/
theorem pauliWordMatrix_def (w : ι → Option PauliBasis) :
    pauliWordMatrix w = qubitTensor fun i => pauliOpMatrix (w i) := by rfl

/-- Support of a Pauli word: the qubits on which it acts nontrivially. -/
def pauliSupport (w : ι → Option PauliBasis) : Finset ι :=
  Finset.univ.filter fun i => (w i).isSome

/-- Specification equation for `pauliSupport`. -/
theorem mem_pauliSupport {w : ι → Option PauliBasis} {i : ι} :
    i ∈ pauliSupport w ↔ (w i).isSome = true := by
  simp only [pauliSupport, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Pauli weight `|w|`: number of non-identity tensor factors in `w`. -/
def pauliWeight (w : ι → Option PauliBasis) : ℕ :=
  (pauliSupport w).card

/-- Specification equation for `pauliWeight`. -/
theorem pauliWeight_def (w : ι → Option PauliBasis) :
    pauliWeight w = (pauliSupport w).card := by rfl

/-- Number of `Y` factors in a Pauli word `w`. -/
def pauliWordYCount (w : ι → Option PauliBasis) : ℕ :=
  (Finset.univ.filter fun i => w i = some .Y).card

/-- Specification equation for `pauliWordYCount`. -/
theorem pauliWordYCount_def (w : ι → Option PauliBasis) :
    pauliWordYCount w = (Finset.univ.filter fun i => w i = some .Y).card := by rfl

/-- Exact bridge between Hermitian `pauliWordMatrix w` and `Cslib.Quantum.pauliString` from
`PauliTwirl`: `P_w = i^{y(w)} • pauliString a_w b_w`. -/
theorem pauliWordMatrix_eq_smul_pauliString [DecidableEq ι] (w : ι → Option PauliBasis) :
    pauliWordMatrix w =
      (Complex.I ^ pauliWordYCount w) • pauliString (pauliWordXBits w) (pauliWordZBits w) := by
  ext y z
  rw [pauliWordMatrix_def, qubitTensor_apply, Matrix.smul_apply, smul_eq_mul, pauliString_apply]
  have hI : Complex.I ^ pauliWordYCount w = ∏ i : ι, if w i = some .Y then Complex.I else 1 := by
    rw [pauliWordYCount_def, ← Finset.prod_const, ← Finset.prod_filter]
  have hsign : (Cslib.BitString.signVal (pauliWordZBits w ⬝ᵥ z) : ℂ) =
      ∏ i : ι, (Cslib.BitString.signVal (pauliWordZBits w i * z i) : ℂ) := by
    change (Cslib.BitString.signVal (∑ i : ι, pauliWordZBits w i * z i) : ℂ) = _
    rw [Cslib.BitString.signVal_sum, Complex.ofReal_prod]
  by_cases h : z = y + pauliWordXBits w
  · rw [ite_eq_left h, hI, hsign, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [singleQubit_pauliOpMatrix_eq (w i) (y i) (z i)]
    exact ite_eq_left (congr_fun h i)
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    rw [ite_eq_right h, mul_zero]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    rw [singleQubit_pauliOpMatrix_eq (w i) (y i) (z i)]
    exact ite_eq_right hi

/-- Every Hermitian `n`-qubit Pauli string is Hermitian. -/
theorem isHermitian_pauliWordMatrix (w : ι → Option PauliBasis) :
    (pauliWordMatrix w).IsHermitian :=
  isHermitian_qubitTensor fun i => isHermitian_pauliOpMatrix (w i)

/-- Every Hermitian `n`-qubit Pauli string squares to `1`. -/
@[simp]
theorem pauliWordMatrix_mul_self [DecidableEq ι] (w : ι → Option PauliBasis) :
    pauliWordMatrix w * pauliWordMatrix w = 1 := by
  rw [pauliWordMatrix_def, qubitTensor_mul]
  simp only [pauliOpMatrix_mul_self, qubitTensor_one]

/-- Hilbert–Schmidt orthogonality of the `4^{|ι|}` Hermitian `n`-qubit Pauli strings. -/
theorem trace_pauliWordMatrix_mul [DecidableEq ι] (w w' : ι → Option PauliBasis) :
    (pauliWordMatrix w * pauliWordMatrix w').trace =
      if w = w' then (2 : ℂ) ^ Fintype.card ι else 0 := by
  rw [pauliWordMatrix_def, pauliWordMatrix_def, trace_qubitTensor_mul]
  simp_rw [trace_pauliOpMatrix_mul]
  by_cases h : w = w'
  · simp [h]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    rw [ite_eq_right h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

private theorem sum_pauliOpMatrix_entry (u v x y : Bool) :
    (2 : ℂ)⁻¹ * ∑ p : Option PauliBasis, pauliOpMatrix p u v * pauliOpMatrix p x y =
      if v = x ∧ u = y then 1 else 0 := by
  rw [Fintype.sum_option, sum_pauliBasis]
  cases u <;> cases v <;> cases x <;> cases y <;>
    simp only [pauliOpMatrix_none, pauliOpMatrix_some,
      pauliBasisMatrix_X, pauliBasisMatrix_Y, pauliBasisMatrix_Z,
      Matrix.one_apply, pauliX_apply, pauliY_apply, pauliZ_apply,
      Bool.false_eq_true, Bool.true_eq_false, Bool.not_false, Bool.not_true,
      ↓reduceIte, and_self, and_false, false_and] <;>
    first | ring1 | linear_combination (-1 / 2 : ℂ) * Complex.I_sq |
      linear_combination (1 / 2 : ℂ) * Complex.I_sq

/-- Pauli basis completeness: every `ι`-qubit matrix equals `2^{-|ι|} ∑_w tr(P_w A) P_w`. -/
theorem eq_sum_pauliWordMatrix [DecidableEq ι] (A : Matrix (ι → Bool) (ι → Bool) ℂ) :
    A = ((2 : ℂ) ^ Fintype.card ι)⁻¹ •
      ∑ w : ι → Option PauliBasis, (pauliWordMatrix w * A).trace • pauliWordMatrix w := by
  symm
  rw [Finset.smul_sum]
  simp_rw [smul_smul, ← inv_pow]
  exact sum_qubitTensor_trace_mul_smul_eq (2 : ℂ)⁻¹ pauliOpMatrix pauliOpMatrix
    sum_pauliOpMatrix_entry A

end PauliWords

end

end Cslib.Quantum
