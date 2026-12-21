/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Foundations.Data.BitString.Sign
public import CslibFrontier.Foundations.Quantum.DensityMatrix
import CslibFrontier.Foundations.BooleanAnalysis.HadamardRectangles
import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
import CslibFrontier.Tactic.SumRing

/-!
# Pauli strings and the Pauli twirl

On `n` qubits, with computational basis the bit strings `ι → Bool`, the bit flip
`X^a |z⟩ = |z + a⟩` (`Cslib.Quantum.pauliXPow`) and the phase flip `Z^b |z⟩ = (-1)^{b · z} |z⟩`
(`Cslib.Quantum.pauliZPow`) are the tensor products of the single-qubit Pauli matrices `X` and `Z`
on the qubits where `a`, respectively `b`, is one. Their product `X^a Z^b`
(`Cslib.Quantum.pauliString`) runs over the `4ⁿ` Pauli strings up to phases.

The **Pauli twirl**, averaging `P ρ Pᴴ` over the `4ⁿ` strings `P = X^a Z^b`, is the completely
depolarizing map: `∑_{a, b} X^a Z^b ρ (X^a Z^b)ᴴ = 2ⁿ tr ρ • 1` (`Cslib.Quantum.sum_pauliTwirl`).
Summing over `b` first kills the off-diagonal entries, by orthogonality of the characters
`b ↦ (-1)^{b · z}` (`Cslib.BitString.sum_signVal_dotProduct_mul_signVal_dotProduct`), and summing
over `a` then averages the diagonal. With a reference system the twirl gives
`2ⁿ 1 ⊗ Tr_A ρ` (`Cslib.Quantum.sum_pauliTwirl_kronecker_one`), so it also erases every
correlation with the reference. For one qubit this is [de Wolf][deWolf2019], Chapter 18,
Exercise 5(a); it is the heart of the quantum one-time pad
(`CslibFrontier.Crypto.Protocols.Quantum.OneTimePad`).

## Main definitions

* `Cslib.Quantum.pauliXPow`, `Cslib.Quantum.pauliZPow`: `X^a` and `Z^b`.
* `Cslib.Quantum.pauliString`: `X^a Z^b`.

## Main results

* `Cslib.Quantum.pauliXPow_mul`, `Cslib.Quantum.pauliZPow_mul`,
  `Cslib.Quantum.pauliZPow_mul_pauliXPow`: `X^a X^{a'} = X^{a+a'}`, `Z^b Z^{b'} = Z^{b+b'}` and
  `Z^b X^a = (-1)^{a·b} X^a Z^b`.
* `Cslib.Quantum.pauliString_mem_unitaryGroup`: Pauli strings are unitary.
* `Cslib.Quantum.sum_pauliTwirl`: `∑_{a, b} X^a Z^b ρ (X^a Z^b)ᴴ = 2ⁿ tr ρ • 1`.
* `Cslib.Quantum.sum_pauliTwirl_kronecker_one`: with a reference system,
  `∑_{a, b} (X^a Z^b ⊗ 1) ρ (X^a Z^b ⊗ 1)ᴴ = 2ⁿ 1 ⊗ Tr_A ρ`.

## References

* [R. de Wolf, *Quantum Computing: Lecture Notes*][deWolf2019]
-/

public section

namespace Cslib.Quantum

open Matrix Finset BitString
open scoped Kronecker

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Pauli strings -/

/-- The **bit flip** `X^a |z⟩ = |z + a⟩`, the tensor product of `X` on the qubits where `a` is
one. -/
def pauliXPow (a : ι → Bool) : Matrix (ι → Bool) (ι → Bool) ℂ :=
  fun y z => if z = y + a then 1 else 0

/-- The **phase flip** `Z^b |z⟩ = (-1)^{b · z} |z⟩`, the tensor product of `Z` on the qubits where
`b` is one. -/
noncomputable def pauliZPow (b : ι → Bool) : Matrix (ι → Bool) (ι → Bool) ℂ :=
  diagonal fun z => (signVal (b ⬝ᵥ z) : ℂ)

/-- The **Pauli string** `X^a Z^b`. -/
@[expose] noncomputable def pauliString (a b : ι → Bool) : Matrix (ι → Bool) (ι → Bool) ℂ :=
  pauliXPow a * pauliZPow b

omit [DecidableEq ι] in
theorem pauliXPow_apply (a y z : ι → Bool) : pauliXPow a y z = if z = y + a then 1 else 0 := by
  rfl

omit [DecidableEq ι] in
theorem pauliZPow_apply (b y z : ι → Bool) :
    pauliZPow b y z = if y = z then (signVal (b ⬝ᵥ z) : ℂ) else 0 := by
  rw [pauliZPow, diagonal_apply]
  split_ifs with h <;> simp [h]

theorem pauliString_apply (a b y z : ι → Bool) :
    pauliString a b y z = if z = y + a then (signVal (b ⬝ᵥ z) : ℂ) else 0 := by
  simp [pauliString, pauliZPow, Matrix.mul_diagonal, pauliXPow_apply]

theorem conjTranspose_pauliString_apply (a b y z : ι → Bool) :
    (pauliString a b)ᴴ y z = if y = z + a then (signVal (b ⬝ᵥ y) : ℂ) else 0 := by
  rw [conjTranspose_apply, pauliString_apply]
  split_ifs <;> simp [Complex.conj_ofReal]

omit [DecidableEq ι] in
theorem pauliXPow_isHermitian (a : ι → Bool) : (pauliXPow a).IsHermitian := by
  ext y z
  have h : (y = z + a) ↔ (z = y + a) := ⟨fun h => by simp [h], fun h => by simp [h]⟩
  simp [conjTranspose_apply, pauliXPow_apply, h]

omit [DecidableEq ι] in
theorem pauliZPow_isHermitian (b : ι → Bool) : (pauliZPow b).IsHermitian :=
  isHermitian_diagonal_of_self_adjoint _ (funext fun z => by simp [Complex.conj_ofReal])

theorem pauliXPow_mul (a a' : ι → Bool) : pauliXPow a * pauliXPow a' = pauliXPow (a + a') := by
  ext y z
  simp only [Matrix.mul_apply, pauliXPow_apply, ite_mul, one_mul, zero_mul, sum_ite_eq',
    mem_univ, ite_true, add_assoc]

theorem pauliZPow_mul (b b' : ι → Bool) : pauliZPow b * pauliZPow b' = pauliZPow (b + b') := by
  simp only [pauliZPow, diagonal_mul_diagonal]
  congr 1 with z : 1
  rw [add_dotProduct]
  exact_mod_cast (signVal_xor _ _).symm

omit [DecidableEq ι] in
theorem pauliXPow_zero : pauliXPow (0 : ι → Bool) = 1 := by
  classical
  ext y z
  simp [pauliXPow_apply, Matrix.one_apply, eq_comm]

omit [DecidableEq ι] in
theorem pauliZPow_zero : pauliZPow (0 : ι → Bool) = 1 := by
  classical
  simp [pauliZPow, show signVal (0 : Bool) = 1 from signVal_false]

theorem pauliZPow_mul_pauliXPow (a b : ι → Bool) :
    pauliZPow b * pauliXPow a = (signVal (a ⬝ᵥ b) : ℂ) • (pauliXPow a * pauliZPow b) := by
  ext y z
  simp only [pauliZPow, diagonal_mul, mul_diagonal, Matrix.smul_apply, pauliXPow_apply,
    smul_eq_mul, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul]
  split_ifs with h
  · subst h
    have hs : signVal (b ⬝ᵥ (y + a)) = signVal (b ⬝ᵥ y) * signVal (a ⬝ᵥ b) := by
      rw [dotProduct_add, dotProduct_comm b a]
      exact signVal_xor _ _
    rw [hs, Complex.ofReal_mul, mul_left_comm, ← Complex.ofReal_mul,
      signVal_mul_self, Complex.ofReal_one, mul_one]
  · rfl

theorem pauliXPow_mul_self (a : ι → Bool) : pauliXPow a * pauliXPow a = 1 := by
  rw [pauliXPow_mul, BitString.add_self, pauliXPow_zero]

theorem pauliZPow_mul_self (b : ι → Bool) : pauliZPow b * pauliZPow b = 1 := by
  rw [pauliZPow_mul, BitString.add_self, pauliZPow_zero]

theorem pauliXPow_mem_unitaryGroup (a : ι → Bool) : pauliXPow a ∈ unitaryGroup (ι → Bool) ℂ :=
  (pauliXPow_isHermitian a).mem_unitaryGroup_of_mul_self (pauliXPow_mul_self a)

theorem pauliZPow_mem_unitaryGroup (b : ι → Bool) : pauliZPow b ∈ unitaryGroup (ι → Bool) ℂ :=
  (pauliZPow_isHermitian b).mem_unitaryGroup_of_mul_self (pauliZPow_mul_self b)

/-- Pauli strings are unitary. -/
theorem pauliString_mem_unitaryGroup (a b : ι → Bool) :
    pauliString a b ∈ unitaryGroup (ι → Bool) ℂ :=
  (unitaryGroup (ι → Bool) ℂ).mul_mem (pauliXPow_mem_unitaryGroup a) (pauliZPow_mem_unitaryGroup b)

/-! ### The Pauli twirl -/

/-- The entries of `X^a Z^b ρ (X^a Z^b)ᴴ`. -/
theorem pauliString_mul_mul_conjTranspose_apply (a b : ι → Bool)
    (ρ : Matrix (ι → Bool) (ι → Bool) ℂ) (y y' : ι → Bool) :
    (pauliString a b * ρ * (pauliString a b)ᴴ) y y' =
      (signVal (b ⬝ᵥ (y + a)) : ℂ) * ρ (y + a) (y' + a) * signVal (b ⬝ᵥ (y' + a)) := by
  simp only [Matrix.mul_apply, conjTranspose_pauliString_apply, pauliString_apply, ite_mul,
    zero_mul, mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true]

/-- Summing the Pauli twirl entries over `(a, b)` kills off-diagonal terms and averages the
diagonal. -/
private theorem sum_pauliTwirl_entry (f : (ι → Bool) → (ι → Bool) → ℂ) (y y' : ι → Bool) :
    ∑ a : ι → Bool, ∑ b : ι → Bool,
        (signVal (b ⬝ᵥ (y + a)) : ℂ) * f (y + a) (y' + a) * signVal (b ⬝ᵥ (y' + a)) =
      if y = y' then (2 : ℂ) ^ Fintype.card ι * ∑ u, f u u else 0 := by
  have hinner (u u' : ι → Bool) (c : ℂ) :
      ∑ b : ι → Bool, (signVal (b ⬝ᵥ u) : ℂ) * c * signVal (b ⬝ᵥ u') =
        if u = u' then (2 : ℂ) ^ Fintype.card ι * c else 0 := by
    have h := sum_signVal_dotProduct_mul_signVal_dotProduct u u'
    simp only [dotProduct_comm u, dotProduct_comm u'] at h
    calc _ = ((∑ b : ι → Bool, signVal (b ⬝ᵥ u) * signVal (b ⬝ᵥ u') : ℝ) : ℂ) * c := by
          sum_ring [Complex.ofReal_sum, Complex.ofReal_mul]
      _ = _ := by rw [h]; split_ifs <;> simp
  simp only [hinner, add_left_inj]
  rcases Decidable.eq_or_ne y y' with rfl | h
  · simp only [↓reduceIte, ← mul_sum]
    exact congrArg _ (Fintype.sum_equiv (Equiv.addRight y) _ _ fun a => by simp [add_comm])
  · simp [h]

/-- **The Pauli twirl** is completely depolarizing:
`∑_{a, b} X^a Z^b ρ (X^a Z^b)ᴴ = 2ⁿ tr ρ • 1` on `n = |ι|` qubits. -/
theorem sum_pauliTwirl (ρ : Matrix (ι → Bool) (ι → Bool) ℂ) :
    ∑ a : ι → Bool, ∑ b : ι → Bool, pauliString a b * ρ * (pauliString a b)ᴴ =
      (2 ^ Fintype.card ι * ρ.trace) • (1 : Matrix (ι → Bool) (ι → Bool) ℂ) := by
  ext y y'
  simp only [Matrix.sum_apply, pauliString_mul_mul_conjTranspose_apply,
    sum_pauliTwirl_entry ρ, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero, trace, Matrix.diag]

/-- **The Pauli twirl with a reference system**: twirling the first system of `ρ` on
`ℂ^{(ι → Bool) × κ}` gives `2ⁿ 1 ⊗ Tr_A ρ`, a product state, so every correlation with the
reference system is erased. -/
theorem sum_pauliTwirl_kronecker_one [Fintype κ] [DecidableEq κ]
    (ρ : Matrix ((ι → Bool) × κ) ((ι → Bool) × κ) ℂ) :
    ∑ a : ι → Bool, ∑ b : ι → Bool,
        (pauliString a b ⊗ₖ (1 : Matrix κ κ ℂ)) * ρ * (pauliString a b ⊗ₖ (1 : Matrix κ κ ℂ))ᴴ =
      (2 ^ Fintype.card ι : ℂ) • ((1 : Matrix (ι → Bool) (ι → Bool) ℂ) ⊗ₖ partialTraceLeft ρ) := by
  ext ⟨y, k⟩ ⟨y', k'⟩
  simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_kronecker, conjTranspose_one,
    kroneckerMap_apply, conjTranspose_pauliString_apply, pauliString_apply,
    Fintype.sum_prod_type, Matrix.one_apply, ite_mul, zero_mul, mul_ite, mul_zero, mul_one,
    one_mul, sum_ite_eq', sum_ite_eq, mem_univ, ite_true,
    sum_pauliTwirl_entry (fun u u' => ρ (u, k) (u', k')),
    Matrix.smul_apply, partialTraceLeft_apply, smul_eq_mul]

end Cslib.Quantum
