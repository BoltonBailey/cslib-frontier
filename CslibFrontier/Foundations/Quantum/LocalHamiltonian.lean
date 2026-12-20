/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import CslibFrontier.Foundations.Quantum.PauliTwirl
public import CslibFrontier.Computability.Circuit.Quantum.Basic
import CslibFrontier.Foundations.Data.Nat.Div
import CslibFrontier.Tactic.SumRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Local check Hamiltonians, diagonal T-gate twists, and the 2D toric code

A **check Hamiltonian** on `n` qubits (`Cslib.Quantum.CheckHamiltonian`) is a finite family of `m`
Hermitian involution checks `S_j` (`S_jᴴ = S_j`, `S_j² = 1`), defining the normalized Hamiltonian
`H = (1 / m) ∑_j (1 - S_j) / 2` (`Cslib.Quantum.CheckHamiltonian.operator`) and state energy
`Tr(H ρ)` (`Cslib.Quantum.CheckHamiltonian.energy`). Each check contributes defect
`((1 - S_j) / 2 * ρ).trace.re ∈ [0, 1]` (`Cslib.Quantum.checkDefect`), and any pair of
anticommuting Hermitian involutions obeys the uncertainty bound
`(Tr(A ρ))² + (Tr(B ρ))² ≤ 1` (`Cslib.Quantum.involution_anticommute_expect_sq_le_one`).

Conjugating by a diagonal `T`-gate twist `U_T(S) = ∏_{q ∈ S} diag(1, e^{iπ/4})_q`
(`Cslib.Quantum.tTwistUnitary`) leaves every `Z`-type Pauli string invariant and maps an `X`-type
Pauli string intersecting `S` in a single qubit `v` to `(X^a + Y_v X^{a \ {v}}) / √2`
(`Cslib.Quantum.tTwistUnitary_conj_pauliXPow`), where the two Pauli terms are anticommuting
Hermitian involutions that both anticommute with `Z_v`.

Instantiating on Kitaev's `L × L` 2D toric code on `2 L²` qubits (Kitaev 2003) yields the commuting,
frustration-free Hamiltonian `Cslib.Quantum.toricHamiltonian` and its `T`-twisted counterpart
`Cslib.Quantum.toricTwistedHamiltonian`, together with `⌊L / 3⌋²` pairwise qubit-disjoint
`(B_{p₁}, B_{p₂}, A_v)` check triples (`Cslib.Quantum.toricDisjointTriples`) used by fermionic
Gaussian and stabilizer-nullity energy lower bounds.

## Main definitions

* `Cslib.Quantum.CheckHamiltonian`: a family of `m` Hermitian involution checks on `n` qubits.
* `Cslib.Quantum.checkDefect`, `Cslib.Quantum.CheckHamiltonian.operator`,
  `Cslib.Quantum.CheckHamiltonian.energy`: per-check defect, normalized Hamiltonian, and energy.
* `Cslib.Quantum.CheckHamiltonian.IsCommuting`, `Cslib.Quantum.CheckHamiltonian.IsFrustrationFree`,
  `Cslib.Quantum.CheckHamiltonian.conjugate`: commuting, frustration-free, and unitarily conjugated
  check Hamiltonians.
* `Cslib.Quantum.zeta8`, `Cslib.Quantum.tTwistDiag`, `Cslib.Quantum.tTwistUnitary`,
  `Cslib.Quantum.pauliXWithY`: the diagonal `T`-gate twist and its twisted `X`/`Y` Pauli string.
* `Cslib.Quantum.toricHamiltonian`, `Cslib.Quantum.toricDisjointTriples`,
  `Cslib.Quantum.toricTwistedHamiltonian`: Kitaev's `L × L` 2D toric code, its `⌊L / 3⌋²`
  qubit-disjoint check triples, and the `T`-twisted toric code.

## Main results

* `Cslib.Quantum.checkDefect_nonneg`, `Cslib.Quantum.checkDefect_le_one`,
  `Cslib.Quantum.abs_trace_mul_le_one`: bounds on per-check defects and `±1` expectations.
* `Cslib.Quantum.CheckHamiltonian.energy_nonneg`, `Cslib.Quantum.CheckHamiltonian.energy_le_one`,
  `Cslib.Quantum.CheckHamiltonian.energy_conj_unitary`,
  `Cslib.Quantum.CheckHamiltonian.IsFrustrationFree.exists_zero_energy_densityMatrix`:
  basic energy bounds, unitary invariance, and zero-energy ground states.
* `Cslib.Quantum.involution_anticommute_expect_sq_le_one`: anticommuting Hermitian involutions
  satisfy `(Tr(A ρ))² + (Tr(B ρ))² ≤ 1`.
* `Cslib.Quantum.tTwistUnitary_conj_pauliZPow`, `Cslib.Quantum.tTwistUnitary_conj_pauliXPow`:
  action of the diagonal `T`-gate twist on `Z`- and `X`-type Pauli strings.
* `Cslib.Quantum.toricHamiltonian_commuting`, `Cslib.Quantum.toricHamiltonian_frustrationFree`,
  `Cslib.Quantum.toricTwistedHamiltonian_commuting`,
  `Cslib.Quantum.toricTwistedHamiltonian_frustrationFree`: commuting and frustration-free
  properties of the 2D toric code and its `T`-twisted family.
-/

public section

namespace Cslib.Quantum

open Matrix Finset BitString
open scoped ComplexOrder

/-! ### Check Hamiltonians and energy bounds -/

/-- A family of `m` Hermitian involution checks `S_j` (`S_jᴴ = S_j`, `S_j² = 1`) on `n` qubits,
defining the normalized check Hamiltonian `(1 / m) ∑_j (1 - S_j) / 2`. -/
structure CheckHamiltonian (n m : ℕ) where
  /-- The `j`-th check operator. -/
  checks : Fin m → Matrix (Fin n → Bool) (Fin n → Bool) ℂ
  /-- Every check is Hermitian. -/
  isHermitian : ∀ j, (checks j).IsHermitian
  /-- Every check squares to the identity. -/
  sq_eq_one : ∀ j, checks j * checks j = 1

/-- The defect `Tr(((1 - S) / 2) ρ)` of a state `ρ` with respect to an operator `S`. -/
@[expose] noncomputable def checkDefect {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S ρ : Matrix ι ι ℂ) : ℝ :=
  (((1 / 2 : ℂ) • (1 - S)) * ρ).trace.re

/-- For a density matrix `ρ`, `checkDefect S ρ = (1 - (S * ρ).trace.re) / 2`. -/
theorem checkDefect_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    checkDefect S ρ = (1 - (S * ρ).trace.re) / 2 := by
  rw [checkDefect, Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.trace_smul,
    Matrix.trace_sub, hρ.trace_eq_one, smul_eq_mul, one_div, ← Complex.ofReal_ofNat,
    ← Complex.ofReal_inv, Complex.re_ofReal_mul]
  simp [div_eq_inv_mul]

/-- A Hermitian involution has nonnegative check defect on every density matrix. -/
theorem checkDefect_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S ρ : Matrix ι ι ℂ} (hS : S.IsHermitian) (hS2 : S * S = 1) (hρ : IsDensityMatrix ρ) :
    0 ≤ checkDefect S ρ := by
  let P : Matrix ι ι ℂ := (1 / 2 : ℂ) • (1 - S)
  have hPh : Pᴴ = P := by simp [P, hS.eq]
  have hP2 : P * P = P := by
    dsimp only [P]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, sub_mul, mul_sub, mul_sub,
      Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, hS2,
      show (1 : Matrix ι ι ℂ) - S - (S - 1) = (2 : ℂ) • (1 - S) by rw [two_smul]; abel, smul_smul]
    norm_num
  have htr : (P * ρ).trace = (P * ρ * Pᴴ).trace := by rw [Matrix.trace_mul_cycle, hPh, hP2]
  exact (Complex.nonneg_iff.mp (htr ▸ (hρ.posSemidef.mul_mul_conjTranspose_same P).trace_nonneg)).1

/-- A Hermitian involution has check defect at most `1` on every density matrix. -/
theorem checkDefect_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S ρ : Matrix ι ι ℂ} (hS : S.IsHermitian) (hS2 : S * S = 1) (hρ : IsDensityMatrix ρ) :
    checkDefect S ρ ≤ 1 := by
  have hnn := checkDefect_nonneg (S := -S) (by simpa [IsHermitian] using hS.eq)
    (by rw [neg_mul_neg, hS2]) hρ
  rw [checkDefect_eq hρ, Matrix.neg_mul, Matrix.trace_neg, Complex.neg_re] at hnn
  rw [checkDefect_eq hρ]
  linarith

/-- Every Hermitian involution has real expectation in `[-1, 1]` on every density matrix. -/
theorem abs_trace_mul_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S ρ : Matrix ι ι ℂ} (hS : S.IsHermitian) (hS2 : S * S = 1) (hρ : IsDensityMatrix ρ) :
    |(S * ρ).trace.re| ≤ 1 := by
  have h0 := checkDefect_eq hρ ▸ checkDefect_nonneg hS hS2 hρ
  have h1 := checkDefect_eq hρ ▸ checkDefect_le_one hS hS2 hρ
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **Uncertainty bound for anticommuting involutions**: if `A` and `B` are anticommuting Hermitian
involutions (`A B + B A = 0`), then `(Tr(A ρ))² + (Tr(B ρ))² ≤ 1` for every density matrix `ρ`. -/
theorem involution_anticommute_expect_sq_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B ρ : Matrix ι ι ℂ} (hA : A.IsHermitian) (hA2 : A * A = 1)
    (hB : B.IsHermitian) (hB2 : B * B = 1) (hAB : A * B + B * A = 0)
    (hρ : IsDensityMatrix ρ) :
    ((A * ρ).trace.re) ^ 2 + ((B * ρ).trace.re) ^ 2 ≤ 1 := by
  set x : ℝ := (A * ρ).trace.re
  set y : ℝ := (B * ρ).trace.re
  set r : ℝ := Real.sqrt (x ^ 2 + y ^ 2)
  have hsq : r ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt (by positivity)
  by_cases hr : r = 0
  · nlinarith
  · have hr_pos : 0 < r := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hr)
    let a : ℝ := x / r
    let b : ℝ := y / r
    let W : Matrix ι ι ℂ := (a : ℂ) • A + (b : ℂ) • B
    have hab : (a : ℂ) * a + (b : ℂ) * b = 1 := by
      exact_mod_cast (show a * a + b * b = 1 by dsimp only [a, b]; field_simp; linarith)
    have hWh : W.IsHermitian := by simp [W, IsHermitian, hA.eq, hB.eq]
    have hW2 : W * W = 1 := by
      simp only [W, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hA2, hB2]
      have hcross : ((b : ℂ) * a) • (A * B) + ((a : ℂ) * b) • (B * A) = 0 := by
        rw [mul_comm (b : ℂ) a, ← smul_add, hAB, smul_zero]
      calc _ = ((a : ℂ) * a + b * b) • (1 : Matrix ι ι ℂ) +
            (((b : ℂ) * a) • (A * B) + ((a : ℂ) * b) • (B * A)) := by rw [add_smul]; abel
        _ = 1 := by rw [hab, one_smul, hcross, add_zero]
    have hWtr : (W * ρ).trace.re = r := by
      have hlin : (W * ρ).trace.re = a * x + b * y := by
        simp [W, x, y, add_mul, Matrix.trace_add, Matrix.trace_smul]
      dsimp only [a, b] at hlin
      field_simp at hlin
      nlinarith
    have habs := abs_trace_mul_le_one hWh hW2 hρ
    rw [hWtr, abs_of_pos hr_pos] at habs
    nlinarith

namespace CheckHamiltonian

variable {n m : ℕ}

/-- The normalized Hamiltonian operator `(1 / m) ∑_j (1 - S_j) / 2`. -/
@[expose] noncomputable def operator (H : CheckHamiltonian n m) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  (1 / (m : ℂ)) • ∑ j : Fin m, (1 / 2 : ℂ) • (1 - H.checks j)

/-- The energy `Tr(H ρ)` of a state `ρ` under `H`. -/
@[expose] noncomputable def energy (H : CheckHamiltonian n m)
    (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) : ℝ :=
  (H.operator * ρ).trace.re

/-- A check Hamiltonian is **commuting** if all its check operators pairwise commute. -/
@[expose] def IsCommuting (H : CheckHamiltonian n m) : Prop :=
  ∀ i j : Fin m, H.checks i * H.checks j = H.checks j * H.checks i

/-- A check Hamiltonian is **frustration-free** if there is a unit state in the common `+1`
eigenspace of every check. -/
@[expose] def IsFrustrationFree (H : CheckHamiltonian n m) : Prop :=
  ∃ ψ : Qubits n, ‖ψ‖ = 1 ∧ ∀ j : Fin m, H.checks j *ᵥ ψ.ofLp = ψ.ofLp

/-- Conjugating every check of `H` by a unitary `U`: `S_j ↦ U S_j Uᴴ`. -/
@[expose] noncomputable def conjugate (H : CheckHamiltonian n m)
    (U : unitaryGroup (Fin n → Bool) ℂ) : CheckHamiltonian n m where
  checks j := U.val * H.checks j * U.valᴴ
  isHermitian j := by
    rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      (H.isHermitian j).eq, Matrix.mul_assoc]
  sq_eq_one j := by
    have hU1 : U.val * U.valᴴ = 1 := Unitary.coe_mul_star_self U
    have hU2 : U.valᴴ * U.val = 1 := Unitary.coe_star_mul_self U
    calc U.val * H.checks j * U.valᴴ * (U.val * H.checks j * U.valᴴ)
        = U.val * H.checks j * (U.valᴴ * U.val) * H.checks j * U.valᴴ := by noncomm_ring
      _ = U.val * (H.checks j * H.checks j) * U.valᴴ := by rw [hU2, Matrix.mul_one]; noncomm_ring
      _ = 1 := by rw [H.sq_eq_one j, Matrix.mul_one, hU1]

/-- The energy is the average of the per-check defects. -/
theorem energy_eq_avg_checkDefect (H : CheckHamiltonian n m)
    (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    H.energy ρ = (∑ j : Fin m, checkDefect (H.checks j) ρ) / (m : ℝ) := by
  rw [energy, operator, Matrix.smul_mul, Finset.sum_mul, Matrix.trace_smul, Matrix.trace_sum,
    smul_eq_mul, one_div, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.re_ofReal_mul,
    Complex.re_sum, ← div_eq_inv_mul]
  rfl

/-- Every density matrix has nonnegative energy under a check Hamiltonian. -/
theorem energy_nonneg (H : CheckHamiltonian n m)
    {ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hρ : IsDensityMatrix ρ) :
    0 ≤ H.energy ρ := by
  rw [H.energy_eq_avg_checkDefect]
  exact div_nonneg (Finset.sum_nonneg fun j _ =>
    checkDefect_nonneg (H.isHermitian j) (H.sq_eq_one j) hρ) (Nat.cast_nonneg m)

/-- Every density matrix has energy at most `1` under a check Hamiltonian. -/
theorem energy_le_one (H : CheckHamiltonian n m)
    {ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hρ : IsDensityMatrix ρ) :
    H.energy ρ ≤ 1 := by
  rw [H.energy_eq_avg_checkDefect]
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm))]
    simpa using Finset.sum_le_sum (s := Finset.univ) fun j _ =>
      checkDefect_le_one (H.isHermitian j) (H.sq_eq_one j) hρ

/-- Conjugating a check Hamiltonian conjugates its normalized operator. -/
theorem operator_conjugate (H : CheckHamiltonian n m) (U : unitaryGroup (Fin n → Bool) ℂ) :
    (H.conjugate U).operator = U.val * H.operator * U.valᴴ := by
  have hU1 : U.val * U.valᴴ = 1 := Unitary.coe_mul_star_self U
  simp only [operator, conjugate, Matrix.mul_smul, Matrix.smul_mul, Finset.mul_sum, Finset.sum_mul,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hU1]

/-- Unitary conjugation preserves check-Hamiltonian energy. -/
theorem energy_conj_unitary (H : CheckHamiltonian n m) (U : unitaryGroup (Fin n → Bool) ℂ)
    (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    (H.conjugate U).energy (U.val * ρ * U.valᴴ) = H.energy ρ := by
  have hU : U.valᴴ * U.val = 1 := Unitary.coe_star_mul_self U
  rw [energy, energy, operator_conjugate, Matrix.mul_assoc (U.val * H.operator),
    ← Matrix.mul_assoc U.valᴴ, ← Matrix.mul_assoc U.valᴴ, hU, Matrix.one_mul,
    ← Matrix.mul_assoc, Matrix.trace_mul_cycle, ← Matrix.mul_assoc, hU, Matrix.one_mul]

/-- Unitary conjugation preserves commutativity of checks. -/
theorem IsCommuting.conjugate {H : CheckHamiltonian n m} (hC : H.IsCommuting)
    (U : unitaryGroup (Fin n → Bool) ℂ) : (H.conjugate U).IsCommuting := fun i j => by
  have hU : U.valᴴ * U.val = 1 := Unitary.coe_star_mul_self U
  simp only [CheckHamiltonian.conjugate, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc U.valᴴ, hU, Matrix.one_mul, ← Matrix.mul_assoc U.valᴴ, hU, Matrix.one_mul,
    ← Matrix.mul_assoc (H.checks i), hC i j, Matrix.mul_assoc]

/-- Unitary conjugation preserves frustration-freeness. -/
theorem IsFrustrationFree.conjugate {H : CheckHamiltonian n m} (hFF : H.IsFrustrationFree)
    (U : unitaryGroup (Fin n → Bool) ℂ) : (H.conjugate U).IsFrustrationFree := by
  rcases hFF with ⟨ψ, hψ_norm, hψ_eig⟩
  have hU : U.valᴴ * U.val = 1 := Unitary.coe_star_mul_self U
  refine ⟨unitaryEquiv U ψ, by rw [(unitaryEquiv U).norm_map, hψ_norm], fun j => ?_⟩
  simp only [CheckHamiltonian.conjugate, unitaryEquiv_apply, Matrix.mulVec_mulVec, Matrix.mul_assoc,
    hU, Matrix.mul_one]
  rw [← Matrix.mulVec_mulVec, hψ_eig j]

/-- A pure state `ψ` fixed by every check `H.checks j *ᵥ ψ.ofLp = ψ.ofLp` has zero expectation
energy `H.energy (pureState ψ) = 0`. -/
theorem energy_pureState_eq_zero {H : CheckHamiltonian n m} {ψ : Qubits n}
    (hψ_eig : ∀ j : Fin m, H.checks j *ᵥ ψ.ofLp = ψ.ofLp) :
    H.energy (pureState ψ) = 0 := by
  rw [H.energy_eq_avg_checkDefect]
  have hmul (j : Fin m) : H.checks j * pureState ψ = pureState ψ := by
    ext x y
    simpa only [Matrix.mul_apply, pureState_apply, hψ_eig j] using
      (show (∑ k, H.checks j x k * (ψ.ofLp k * star (ψ.ofLp y))) =
        (H.checks j *ᵥ ψ.ofLp) x * star (ψ.ofLp y) by sum_ring [Matrix.mulVec, dotProduct])
  simp [checkDefect, Matrix.sub_mul, hmul]

/-- A frustration-free check Hamiltonian admits a zero-energy density matrix. -/
theorem IsFrustrationFree.exists_zero_energy_densityMatrix {H : CheckHamiltonian n m}
    (hFF : H.IsFrustrationFree) :
    ∃ ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ, IsDensityMatrix ρ ∧ H.energy ρ = 0 := by
  rcases hFF with ⟨ψ, hψ_norm, hψ_eig⟩
  exact ⟨pureState ψ, isDensityMatrix_pureState hψ_norm, H.energy_pureState_eq_zero hψ_eig⟩

/-- Two `CheckHamiltonian`s with identical check families are equal. -/
theorem ext {H₁ H₂ : CheckHamiltonian n m} (h : H₁.checks = H₂.checks) : H₁ = H₂ :=
  match H₁, H₂, h with
  | ⟨_, _, _⟩, ⟨_, _, _⟩, rfl => rfl

/-- Conjugating a check Hamiltonian by `U` and then `star U` recovers the original Hamiltonian. -/
theorem conjugate_star_cancel (H : CheckHamiltonian n m) (U : unitaryGroup (Fin n → Bool) ℂ) :
    (H.conjugate U).conjugate (star U) = H := by
  refine CheckHamiltonian.ext (funext fun i => ?_)
  have hU : U.valᴴ * U.val = 1 := Unitary.coe_star_mul_self U
  have hcoe : (star U).val = U.valᴴ := star_eq_conjTranspose U.val
  simp only [conjugate, hcoe, conjTranspose_conjTranspose, Matrix.mul_assoc, hU, Matrix.mul_one]
  rw [← Matrix.mul_assoc, hU, Matrix.one_mul]

end CheckHamiltonian

/-! ### Diagonal T-gate twist and Pauli action -/

/-- The primitive eighth root of unity `ζ₈ = (1 + i) / √2 = e^{iπ/4}`. -/
@[expose] noncomputable def zeta8 : ℂ := (1 + Complex.I) / (Real.sqrt 2 : ℂ)

theorem zeta8_mul_star : zeta8 * star zeta8 = 1 := by
  simp only [zeta8, Complex.star_def, map_div₀, map_add, map_one, Complex.conj_I,
    Complex.conj_ofReal, div_mul_div_comm, ← Complex.ofReal_mul, Real.mul_self_sqrt zero_le_two]
  rw [show (1 + Complex.I) * (1 + -Complex.I) = 2 by linear_combination -Complex.I_sq]
  simp

/-- Diagonal entries of the `T`-gate twist `∏_{q ∈ S} diag(1, ζ₈)_q` on basis string `x`. -/
@[expose] noncomputable def tTwistDiag {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) : ℂ :=
  ∏ q ∈ S, if x q then zeta8 else 1

private theorem tTwistDiag_mul_star {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) :
    tTwistDiag S x * star (tTwistDiag S x) = 1 := by
  simp only [tTwistDiag, Complex.star_def, map_prod, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun q _ => by
    cases x q <;> simp [show zeta8 * (starRingEnd ℂ) zeta8 = 1 from zeta8_mul_star]

/-- The diagonal unitary `U_T(S) = ∏_{q ∈ S} T_q` applying a `T` gate to every qubit in `S`. -/
@[expose] noncomputable def tTwistUnitary {n : ℕ} (S : Finset (Fin n)) :
    unitaryGroup (Fin n → Bool) ℂ :=
  ⟨Matrix.diagonal (tTwistDiag S), by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal]
    have hdiag : (fun x => tTwistDiag S x * star (tTwistDiag S) x) = fun _ => 1 :=
      funext (tTwistDiag_mul_star S)
    rw [hdiag, Matrix.diagonal_one]⟩

/-- The Hermitian Pauli string `i X^a Z_v = Y_v X^{a \ {v}}` when `a v = true`. -/
@[expose] noncomputable def pauliXWithY {n : ℕ} (a : Fin n → Bool) (v : Fin n) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Complex.I • (pauliXPow a * pauliZPow (Pi.single v true))

private theorem pauliZPow_single_mul_pauliXPow_of_true {n : ℕ} {a : Fin n → Bool} {v : Fin n}
    (hv : a v = true) :
    pauliZPow (Pi.single v true) * pauliXPow a = -(pauliXPow a * pauliZPow (Pi.single v true)) := by
  simp [pauliZPow_mul_pauliXPow, dotProduct_single, Bool.mul_eq_and, hv, signVal_true]

private theorem pauliZPow_single_mul_pauliXPow_of_false {n : ℕ} {a : Fin n → Bool} {v : Fin n}
    (hv : a v = false) :
    pauliZPow (Pi.single v true) * pauliXPow a = pauliXPow a * pauliZPow (Pi.single v true) := by
  simp [pauliZPow_mul_pauliXPow, dotProduct_single, Bool.mul_eq_and, hv, signVal_false]

/-- When `a v = true`, `Z_v` and `X^a` anticommute. -/
theorem pauliZPow_single_anticommute_pauliXPow {n : ℕ} {a : Fin n → Bool} {v : Fin n}
    (hv : a v = true) :
    pauliZPow (Pi.single v true) * pauliXPow a +
      pauliXPow a * pauliZPow (Pi.single v true) = 0 := by
  rw [pauliZPow_single_mul_pauliXPow_of_true hv, neg_add_cancel]

/-- When `a v = true`, `pauliXWithY a v` is Hermitian. -/
theorem pauliXWithY_isHermitian {n : ℕ} {a : Fin n → Bool} {v : Fin n} (hv : a v = true) :
    (pauliXWithY a v).IsHermitian := by
  simp [IsHermitian, pauliXWithY, (pauliXPow_isHermitian _).eq, (pauliZPow_isHermitian _).eq,
    pauliZPow_single_mul_pauliXPow_of_true hv]

/-- When `a v = true`, `pauliXWithY a v` squares to the identity. -/
theorem pauliXWithY_mul_self {n : ℕ} {a : Fin n → Bool} {v : Fin n} (hv : a v = true) :
    pauliXWithY a v * pauliXWithY a v = 1 := by
  rw [pauliXWithY, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I, neg_one_smul,
    Matrix.mul_assoc, ← Matrix.mul_assoc (pauliZPow _),
    pauliZPow_single_mul_pauliXPow_of_true hv, neg_mul, Matrix.mul_neg, neg_neg,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, pauliXPow_mul_self, Matrix.one_mul, pauliZPow_mul_self]

/-- When `a v = true`, `X^a` and `pauliXWithY a v` anticommute. -/
theorem pauliXPow_anticommute_pauliXWithY {n : ℕ} {a : Fin n → Bool} {v : Fin n}
    (hv : a v = true) :
    pauliXPow a * pauliXWithY a v + pauliXWithY a v * pauliXPow a = 0 := by
  rw [pauliXWithY, Matrix.mul_smul, Matrix.smul_mul, ← smul_add,
    Matrix.mul_assoc (pauliXPow a), pauliZPow_single_mul_pauliXPow_of_true hv,
    Matrix.mul_neg, ← Matrix.mul_assoc, add_neg_cancel, smul_zero]

/-- When `a v = true`, `Z_v` and `pauliXWithY a v` anticommute. -/
theorem pauliZPow_single_anticommute_pauliXWithY {n : ℕ} {a : Fin n → Bool} {v : Fin n}
    (hv : a v = true) :
    pauliZPow (Pi.single v true) * pauliXWithY a v +
      pauliXWithY a v * pauliZPow (Pi.single v true) = 0 := by
  rw [pauliXWithY, Matrix.mul_smul, Matrix.smul_mul, ← smul_add,
    ← Matrix.mul_assoc (pauliZPow _), pauliZPow_single_mul_pauliXPow_of_true hv,
    neg_mul, Matrix.mul_assoc, neg_add_cancel, smul_zero]

/-- Any two `X`-type Pauli strings commute. -/
theorem pauliXPow_comm {n : ℕ} (a a' : Fin n → Bool) :
    pauliXPow a * pauliXPow a' = pauliXPow a' * pauliXPow a := by
  rw [pauliXPow_mul, pauliXPow_mul, add_comm]

/-- `X^a` and `pauliXWithY a' v'` commute whenever `a v' = false`. -/
theorem pauliXPow_comm_pauliXWithY {n : ℕ} {a a' : Fin n → Bool} {v' : Fin n}
    (hv : a v' = false) :
    pauliXPow a * pauliXWithY a' v' = pauliXWithY a' v' * pauliXPow a := by
  rw [pauliXWithY, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc, pauliXPow_comm a a',
    Matrix.mul_assoc, ← pauliZPow_single_mul_pauliXPow_of_false hv, ← Matrix.mul_assoc]

/-- `pauliXWithY a v` and `pauliXWithY a' v'` commute when `a v' = false` and `a' v = false`. -/
theorem pauliXWithY_comm_pauliXWithY {n : ℕ} {a a' : Fin n → Bool} {v v' : Fin n}
    (hv' : a v' = false) (hv : a' v = false) :
    pauliXWithY a v * pauliXWithY a' v' = pauliXWithY a' v' * pauliXWithY a v := by
  rw [pauliXWithY, pauliXWithY, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.mul_assoc, ← Matrix.mul_assoc (pauliZPow _),
    pauliZPow_single_mul_pauliXPow_of_false hv, Matrix.mul_assoc (pauliXPow a'), pauliZPow_mul,
    add_comm, ← pauliZPow_mul, ← Matrix.mul_assoc, pauliXPow_comm a a', Matrix.mul_assoc,
    ← Matrix.mul_assoc (pauliXPow a), ← pauliZPow_single_mul_pauliXPow_of_false hv',
    Matrix.mul_assoc (pauliZPow _), ← Matrix.mul_assoc (pauliXPow a')]

private theorem tTwistUnitary_conj_apply {n : ℕ} (S : Finset (Fin n))
    (M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (y z : Fin n → Bool) :
    ((tTwistUnitary S).val * M * (tTwistUnitary S).valᴴ) y z =
      tTwistDiag S y * M y z * star (tTwistDiag S z) := by
  simp [tTwistUnitary, Matrix.diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul]

/-- Every diagonal `T`-gate twist commutes with every `Z`-type Pauli string. -/
theorem tTwistUnitary_conj_pauliZPow {n : ℕ} (S : Finset (Fin n)) (b : Fin n → Bool) :
    (tTwistUnitary S).val * pauliZPow b * (tTwistUnitary S).valᴴ = pauliZPow b := by
  ext y z
  rw [tTwistUnitary_conj_apply, pauliZPow_apply]
  split_ifs with h
  · subst h
    rw [mul_right_comm, tTwistDiag_mul_star, one_mul]
  · simp

/-- When `S` intersects the support of `a` in the single qubit `v`, conjugating `X^a` by
`tTwistUnitary S` produces `(X^a + pauliXWithY a v) / √2`. -/
theorem tTwistUnitary_conj_pauliXPow {n : ℕ} (S : Finset (Fin n)) (a : Fin n → Bool)
    (v : Fin n) (hvS : v ∈ S) (hinter : ∀ q ∈ S, a q = true ↔ q = v) :
    (tTwistUnitary S).val * pauliXPow a * (tTwistUnitary S).valᴴ =
      (1 / (Real.sqrt 2 : ℂ)) • (pauliXPow a + pauliXWithY a v) := by
  have hav : a v = true := (hinter v hvS).mpr rfl
  ext y z
  rw [tTwistUnitary_conj_apply, Matrix.smul_apply, Matrix.add_apply, pauliXWithY,
    Matrix.smul_apply, ← pauliString, pauliString_apply, pauliXPow_apply, smul_eq_mul, smul_eq_mul]
  by_cases hz : z = y + a
  · subst hz
    simp only [↓reduceIte, mul_one]
    have hprod : tTwistDiag S y * star (tTwistDiag S (y + a)) =
        (if y v then zeta8 else 1) * star (if !(y v) then zeta8 else 1) := by
      simp only [tTwistDiag, Complex.star_def, map_prod, ← Finset.prod_mul_distrib]
      rw [Finset.prod_eq_single v (fun q hqS hqv => ?_) (fun h => absurd hvS h)]
      · simp [Pi.add_apply, Bool.add_eq_xor, hav]
      · have haq : a q = false := Bool.eq_false_iff.mpr fun h => hqv ((hinter q hqS).mp h)
        cases hq : y q <;> simp [Pi.add_apply, Bool.add_eq_xor, haq, hq,
          show zeta8 * (starRingEnd ℂ) zeta8 = 1 from zeta8_mul_star]
    have hdot : Pi.single v true ⬝ᵥ (y + a) = !(y v) := by
      simp [dotProduct_comm, dotProduct_single, Bool.mul_eq_and, Bool.add_eq_xor, hav]
    rw [hprod, hdot]
    cases y v <;> simp [zeta8, signVal_true, signVal_false] <;> ring
  · simp [hz]

/-! ### Kitaev's `L × L` 2D toric code and `T`-twisted toric code -/

/-- The indicator bit string `e ↦ (e ∈ s)` of a finite set of qubits. -/
@[expose] def supportVec {n : ℕ} (s : Finset (Fin n)) : Fin n → Bool :=
  fun e => decide (e ∈ s)

private theorem sum_decide_mem {ι : Type*} [Fintype ι] [DecidableEq ι] (s : Finset ι) :
    (∑ i : ι, decide (i ∈ s)) = decide (Odd s.card) := by
  have h : (∑ i : ι, decide (i ∈ s)) = s.card • (true : Bool) := by
    rw [← Finset.sum_subset (Finset.subset_univ s) (fun _ _ h => by simp [h, ← Bool.zero_eq_false]),
      Finset.sum_congr rfl fun _ hi => decide_eq_true hi, Finset.sum_const]
  rw [h]
  induction s.card with
  | zero => rfl
  | succ n ih =>
    rw [succ_nsmul, ih, Bool.add_eq_xor, Bool.xor_true]
    simp [Nat.odd_add_one, -Nat.not_odd_iff_even]

/-- The `𝔽₂` inner product of two support indicators records the parity of their intersection. -/
theorem supportVec_dotProduct {n : ℕ} (s t : Finset (Fin n)) :
    supportVec s ⬝ᵥ supportVec t = decide (Odd (s ∩ t).card) := by
  rw [dotProduct, ← sum_decide_mem]
  exact Finset.sum_congr rfl fun i _ => by simp [supportVec, Bool.mul_eq_and]

/-- Cyclic increment `x ↦ (x + 1) mod L` on `Fin L`. -/
@[expose] def toricAdd1 {L : ℕ} (x : Fin L) : Fin L :=
  ⟨(x.val + 1) % L, Nat.mod_lt _ (Nat.zero_lt_of_lt x.isLt)⟩

/-- Cyclic decrement `x ↦ (x + L - 1) mod L` on `Fin L`. -/
@[expose] def toricSub1 {L : ℕ} (x : Fin L) : Fin L :=
  ⟨(x.val + L - 1) % L, Nat.mod_lt _ (Nat.zero_lt_of_lt x.isLt)⟩

private theorem toricAdd1_val {L : ℕ} (x : Fin L) :
    (toricAdd1 x).val = if x.val + 1 < L then x.val + 1 else 0 := by
  change (x.val + 1) % L = _
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [show x.val + 1 = L by omega, Nat.mod_self]

private theorem toricSub1_val {L : ℕ} (x : Fin L) :
    (toricSub1 x).val = if x.val = 0 then L - 1 else x.val - 1 := by
  change (x.val + L - 1) % L = _
  split_ifs with h
  · rw [h, zero_add, Nat.mod_eq_of_lt (by omega)]
  · rw [show x.val + L - 1 = (x.val - 1) + L by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]

/-- `toricAdd1` and `toricSub1` are mutual inverses on `Fin L`. -/
theorem toricAdd1_eq_iff {L : ℕ} (x y : Fin L) :
    toricAdd1 x = y ↔ x = toricSub1 y := by
  rw [Fin.ext_iff, Fin.ext_iff, toricAdd1_val, toricSub1_val]
  split_ifs <;> omega

/-- For `L ≥ 2`, `toricAdd1` has no fixed points. -/
theorem toricAdd1_ne_self {L : ℕ} (hL : 2 ≤ L) (x : Fin L) : toricAdd1 x ≠ x := by
  intro h
  have hv := congrArg Fin.val h
  rw [toricAdd1_val] at hv
  split_ifs at hv <;> omega

/-- For `L ≥ 2`, `toricSub1` has no fixed points. -/
theorem toricSub1_ne_self {L : ℕ} (hL : 2 ≤ L) (x : Fin L) : toricSub1 x ≠ x := fun h =>
  toricAdd1_ne_self hL x ((toricAdd1_eq_iff x x).mpr h.symm)

/-- Horizontal edge `(x, y)` on the `L × L` torus, indexed in `[0, L²)`. -/
@[expose] def horizEdge (L : ℕ) (x y : Fin L) : Fin (2 * L * L) :=
  ⟨x.val * L + y.val, by nlinarith [x.isLt, y.isLt]⟩

/-- Vertical edge `(x, y)` on the `L × L` torus, indexed in `[L², 2 L²)`. -/
@[expose] def vertEdge (L : ℕ) (x y : Fin L) : Fin (2 * L * L) :=
  ⟨L * L + x.val * L + y.val, by nlinarith [x.isLt, y.isLt]⟩

/-- Horizontal and vertical torus edges are disjoint. -/
theorem horizEdge_ne_vertEdge {L : ℕ} (x y x' y' : Fin L) :
    horizEdge L x y ≠ vertEdge L x' y' := by
  intro h
  have hv : x.val * L + y.val = L * L + x'.val * L + y'.val := congrArg Fin.val h
  nlinarith [x.isLt, y.isLt]

/-- `horizEdge L` is injective in both coordinates. -/
theorem horizEdge_inj {L : ℕ} {x y x' y' : Fin L}
    (h : horizEdge L x y = horizEdge L x' y') : x = x' ∧ y = y' :=
  let ⟨hx, hy⟩ := Nat.mul_add_inj_right y.isLt y'.isLt (congrArg Fin.val h)
  ⟨Fin.ext hx, Fin.ext hy⟩

/-- `vertEdge L` is injective in both coordinates. -/
theorem vertEdge_inj {L : ℕ} {x y x' y' : Fin L}
    (h : vertEdge L x y = vertEdge L x' y') : x = x' ∧ y = y' := by
  have hv : x.val * L + y.val = x'.val * L + y'.val := by
    have := congrArg Fin.val h
    dsimp only [vertEdge] at this
    omega
  let ⟨hx, hy⟩ := Nat.mul_add_inj_right y.isLt y'.isLt hv
  exact ⟨Fin.ext hx, Fin.ext hy⟩

private theorem horizEdge_eq_iff {L : ℕ} {x y x' y' : Fin L} :
    horizEdge L x y = horizEdge L x' y' ↔ x = x' ∧ y = y' :=
  ⟨horizEdge_inj, fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ rfl⟩

private theorem vertEdge_eq_iff {L : ℕ} {x y x' y' : Fin L} :
    vertEdge L x y = vertEdge L x' y' ↔ x = x' ∧ y = y' :=
  ⟨vertEdge_inj, fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ rfl⟩

/-- The four edges incident to vertex `(x, y)` on the `L × L` torus. -/
@[expose] def toricStarSupport (L : ℕ) (x y : Fin L) : Finset (Fin (2 * L * L)) :=
  {horizEdge L x y, horizEdge L (toricSub1 x) y, vertEdge L x y, vertEdge L x (toricSub1 y)}

/-- The four edges bordering plaquette `(x, y)` on the `L × L` torus. -/
@[expose] def toricPlaquetteSupport (L : ℕ) (x y : Fin L) : Finset (Fin (2 * L * L)) :=
  {horizEdge L x y, horizEdge L x (toricAdd1 y), vertEdge L x y, vertEdge L (toricAdd1 x) y}

private theorem card_four_of_ne {α : Type*} [DecidableEq α] {a b c d : α}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ({a, b, c, d} : Finset α).card = 4 := by
  rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
    Finset.card_insert_of_notMem (by simp [hbc, hbd]),
    Finset.card_insert_of_notMem (by simp [hcd]),
    Finset.card_singleton]

/-- For `L ≥ 2`, every toric-code star has weight `4`. -/
theorem toricStarSupport_card {L : ℕ} (hL : 2 ≤ L) (x y : Fin L) :
    (toricStarSupport L x y).card = 4 :=
  card_four_of_ne
    (fun h => toricSub1_ne_self hL x (horizEdge_inj h).1.symm)
    (horizEdge_ne_vertEdge _ _ _ _) (horizEdge_ne_vertEdge _ _ _ _)
    (horizEdge_ne_vertEdge _ _ _ _) (horizEdge_ne_vertEdge _ _ _ _)
    (fun h => toricSub1_ne_self hL y (vertEdge_inj h).2.symm)

/-- For `L ≥ 2`, every toric-code plaquette has weight `4`. -/
theorem toricPlaquetteSupport_card {L : ℕ} (hL : 2 ≤ L) (x y : Fin L) :
    (toricPlaquetteSupport L x y).card = 4 :=
  card_four_of_ne
    (fun h => toricAdd1_ne_self hL y (horizEdge_inj h).2.symm)
    (horizEdge_ne_vertEdge _ _ _ _) (horizEdge_ne_vertEdge _ _ _ _)
    (horizEdge_ne_vertEdge _ _ _ _) (horizEdge_ne_vertEdge _ _ _ _)
    (fun h => toricAdd1_ne_self hL x (vertEdge_inj h).1.symm)

/-- Every toric-code star and plaquette intersect in `0` or `2` edges, hence have even overlap. -/
theorem toricStar_inter_plaquette_even {L : ℕ} (x y px py : Fin L) :
    Even (toricStarSupport L x y ∩ toricPlaquetteSupport L px py).card := by
  by_cases h : (px = x ∨ px = toricSub1 x) ∧ (py = y ∨ py = toricSub1 y)
  · suffices toricStarSupport L x y ∩ toricPlaquetteSupport L px py =
        {horizEdge L px y, vertEdge L x py} by
      rw [this, Finset.card_pair (horizEdge_ne_vertEdge _ _ _ _)]
      exact even_two
    ext e
    simp only [Finset.mem_inter, toricStarSupport, toricPlaquetteSupport,
      Finset.mem_insert, Finset.mem_singleton]
    grind [horizEdge_eq_iff, vertEdge_eq_iff, horizEdge_ne_vertEdge, toricAdd1_eq_iff]
  · suffices toricStarSupport L x y ∩ toricPlaquetteSupport L px py = ∅ by
      rw [this, Finset.card_empty]
      exact Even.zero
    ext e
    simp only [Finset.mem_inter, toricStarSupport, toricPlaquetteSupport,
      Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, iff_false]
    grind [horizEdge_eq_iff, vertEdge_eq_iff, horizEdge_ne_vertEdge, toricAdd1_eq_iff]

/-- Check index of the star `A_{x, y}` in `toricHamiltonian L`. -/
@[expose] def starCheckIdx (L : ℕ) (x y : Fin L) : Fin (2 * L * L) :=
  ⟨x.val * L + y.val, by nlinarith [x.isLt, y.isLt]⟩

/-- Check index of the plaquette `B_{x, y}` in `toricHamiltonian L`. -/
@[expose] def plaquetteCheckIdx (L : ℕ) (x y : Fin L) : Fin (2 * L * L) :=
  ⟨L * L + x.val * L + y.val, by nlinarith [x.isLt, y.isLt]⟩

/-- Kitaev's `L × L` 2D toric code Hamiltonian on `n = 2 L²` qubits with `m = 2 L²` checks:
`L²` star checks `A_{x, y} = X^{star(x, y)}` followed by `L²` plaquette checks
`B_{x, y} = Z^{plaq(x, y)}` (Kitaev 2003). -/
@[expose] noncomputable def toricHamiltonian (L : ℕ) :
    CheckHamiltonian (2 * L * L) (2 * L * L) where
  checks j :=
    have hLpos : 0 < L := by
      by_contra h0
      have hL0 : L = 0 := by omega
      subst hL0
      exact Nat.not_lt_zero _ j.isLt
    if hlt : j.val < L * L then
      let x : Fin L := ⟨j.val / L, Nat.div_lt_of_lt_mul hlt⟩
      let y : Fin L := ⟨j.val % L, Nat.mod_lt _ hLpos⟩
      pauliXPow (supportVec (toricStarSupport L x y))
    else
      have hk : j.val - L * L < L * L := by
        have h2 : 2 * L * L = L * L + L * L := by ring
        have hj := j.isLt
        omega
      let x : Fin L := ⟨(j.val - L * L) / L, Nat.div_lt_of_lt_mul hk⟩
      let y : Fin L := ⟨(j.val - L * L) % L, Nat.mod_lt _ hLpos⟩
      pauliZPow (supportVec (toricPlaquetteSupport L x y))
  isHermitian j := by
    dsimp only
    split_ifs
    · exact pauliXPow_isHermitian _
    · exact pauliZPow_isHermitian _
  sq_eq_one j := by
    dsimp only
    split_ifs
    · exact pauliXPow_mul_self _
    · exact pauliZPow_mul_self _

/-- Star checks of `toricHamiltonian L` are `X`-type Pauli strings on `toricStarSupport L x y`. -/
theorem toricHamiltonian_checks_star (L : ℕ) (x y : Fin L) :
    (toricHamiltonian L).checks (starCheckIdx L x y) =
      pauliXPow (supportVec (toricStarSupport L x y)) := by
  have hlt : x.val * L + y.val < L * L := by nlinarith [x.isLt, y.isLt]
  simp only [toricHamiltonian, starCheckIdx, hlt, ↓reduceDIte,
    Nat.mul_add_div_fin x.val y, Nat.mul_add_mod_of_lt y.isLt, Fin.eta]

/-- Plaquette checks of `toricHamiltonian L` are `Z`-type Pauli strings on
`toricPlaquetteSupport L x y`. -/
theorem toricHamiltonian_checks_plaquette (L : ℕ) (x y : Fin L) :
    (toricHamiltonian L).checks (plaquetteCheckIdx L x y) =
      pauliZPow (supportVec (toricPlaquetteSupport L x y)) := by
  have hge : ¬ L * L + x.val * L + y.val < L * L := by omega
  have hsub : L * L + x.val * L + y.val - L * L = x.val * L + y.val := by omega
  simp only [toricHamiltonian, plaquetteCheckIdx, hge, ↓reduceDIte, hsub,
    Nat.mul_add_div_fin x.val y, Nat.mul_add_mod_of_lt y.isLt, Fin.eta]

private theorem toricCheck_cases (L : ℕ) (j : Fin (2 * L * L)) :
    (∃ x y : Fin L, j = starCheckIdx L x y) ∨ (∃ x y : Fin L, j = plaquetteCheckIdx L x y) := by
  have hLpos : 0 < L := by
    rcases Nat.eq_zero_or_pos L with rfl | h
    · exact absurd j.isLt (by simp)
    · exact h
  by_cases hlt : j.val < L * L
  · exact Or.inl ⟨⟨j.val / L, Nat.div_lt_of_lt_mul hlt⟩, ⟨j.val % L, Nat.mod_lt _ hLpos⟩,
      Fin.ext (by change j.val = j.val / L * L + j.val % L
                  rw [Nat.mul_comm (j.val / L) L, Nat.div_add_mod])⟩
  · have hk : j.val - L * L < L * L := by
      have h2 : 2 * L * L = L * L + L * L := by ring
      have := j.isLt
      omega
    refine Or.inr ⟨⟨(j.val - L * L) / L, Nat.div_lt_of_lt_mul hk⟩,
      ⟨(j.val - L * L) % L, Nat.mod_lt _ hLpos⟩, Fin.ext ?_⟩
    change j.val = L * L + (j.val - L * L) / L * L + (j.val - L * L) % L
    have hdm := Nat.div_add_mod (j.val - L * L) L
    have := Nat.mul_comm L ((j.val - L * L) / L)
    omega

/-- Kitaev's 2D toric code Hamiltonian is commuting for every `L`. -/
theorem toricHamiltonian_commuting (L : ℕ) : (toricHamiltonian L).IsCommuting := by
  intro i j
  have hsp (x y px py : Fin L) :
      pauliZPow (supportVec (toricPlaquetteSupport L px py)) *
        pauliXPow (supportVec (toricStarSupport L x y)) =
      pauliXPow (supportVec (toricStarSupport L x y)) *
        pauliZPow (supportVec (toricPlaquetteSupport L px py)) := by
    rw [pauliZPow_mul_pauliXPow, supportVec_dotProduct]
    simp [Nat.not_odd_iff_even.mpr (toricStar_inter_plaquette_even x y px py), signVal_false]
  rcases toricCheck_cases L i with ⟨x, y, rfl⟩ | ⟨x, y, rfl⟩ <;>
    rcases toricCheck_cases L j with ⟨x', y', rfl⟩ | ⟨x', y', rfl⟩ <;>
    simp [toricHamiltonian_checks_star, toricHamiltonian_checks_plaquette, pauliXPow_comm,
      pauliZPow_mul, add_comm, hsp]

/-- Action of `pauliXPow a` on a computational basis ket `|x⟩`. -/
theorem pauliXPow_mulVec_ket {n : ℕ} (a x : Fin n → Bool) :
    pauliXPow a *ᵥ (ket x).ofLp = (ket (x + a)).ofLp := by
  ext y
  simp only [mulVec, dotProduct, pauliXPow_apply, ket_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  exact if_congr ⟨fun h => h ▸ (BitString.add_cancel_right y a).symm,
    fun h => h ▸ BitString.add_cancel_right x a⟩ rfl rfl

/-- Action of `pauliZPow b` on a computational basis ket `|x⟩`. -/
theorem pauliZPow_mulVec_ket {n : ℕ} (b x : Fin n → Bool) :
    pauliZPow b *ᵥ (ket x).ofLp = (signVal (b ⬝ᵥ x) : ℂ) • (ket x).ofLp := by
  ext y
  simp only [mulVec, dotProduct, pauliZPow_apply, ket_apply, Pi.smul_apply, smul_eq_mul,
    ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  split_ifs with h <;> simp [h]

/-- Kitaev's 2D toric code Hamiltonian is frustration-free for every `L`. -/
theorem toricHamiltonian_frustrationFree (L : ℕ) : (toricHamiltonian L).IsFrustrationFree := by
  let starVec (v : Fin L × Fin L) : Fin (2 * L * L) → Bool :=
    supportVec (toricStarSupport L v.1 v.2)
  let φ : Qubits (2 * L * L) := ∑ s : Finset (Fin L × Fin L), ket (∑ v ∈ s, starVec v)
  have hφ_ne : φ ≠ 0 := fun h0 => by
    have h1 : (1 : ℝ) ≤ (φ.ofLp 0).re := by
      simp only [φ, WithLp.ofLp_sum, Finset.sum_apply, Complex.re_sum]
      simpa [ket_apply] using Finset.single_le_sum
        (f := fun s : Finset (Fin L × Fin L) => ((ket (∑ v ∈ s, starVec v)).ofLp 0).re)
        (fun s _ => by rw [ket_apply]; split_ifs <;> norm_num) (Finset.mem_univ ∅)
    linarith [show (φ.ofLp 0).re = 0 by simp [h0]]
  have hnorm_pos : 0 < ‖φ‖ := norm_pos_iff.mpr hφ_ne
  have hstar_fix (x y : Fin L) :
      pauliXPow (supportVec (toricStarSupport L x y)) *ᵥ φ.ofLp = φ.ofLp := by
    let u : Fin L × Fin L := (x, y)
    let toggle : Finset (Fin L × Fin L) ≃ Finset (Fin L × Fin L) :=
      ⟨fun s => if u ∈ s then s.erase u else insert u s,
       fun s => if u ∈ s then s.erase u else insert u s,
       fun s => by by_cases hu : u ∈ s <;> simp [hu],
       fun s => by by_cases hu : u ∈ s <;> simp [hu]⟩
    have hsum (s : Finset (Fin L × Fin L)) :
        (∑ v ∈ s, starVec v) + starVec u = ∑ v ∈ toggle s, starVec v := by
      dsimp only [toggle, Equiv.coe_fn_mk]
      split_ifs with hu
      · rw [← Finset.add_sum_erase s starVec hu, add_comm (starVec u), BitString.add_cancel_right]
      · rw [Finset.sum_insert hu, add_comm]
    simp only [φ, WithLp.ofLp_sum, Matrix.mulVec_sum, pauliXPow_mulVec_ket]
    exact Fintype.sum_equiv toggle _ _ fun s => congrArg (fun a => (ket a).ofLp) (hsum s)
  have hplaq_fix (px py : Fin L) :
      pauliZPow (supportVec (toricPlaquetteSupport L px py)) *ᵥ φ.ofLp = φ.ofLp := by
    simp only [φ, WithLp.ofLp_sum, Matrix.mulVec_sum, pauliZPow_mulVec_ket]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hdot : supportVec (toricPlaquetteSupport L px py) ⬝ᵥ ∑ v ∈ s, starVec v = false := by
      rw [dotProduct_sum]
      exact Finset.sum_eq_zero fun v _ => by
        rw [dotProduct_comm, supportVec_dotProduct]
        exact decide_eq_false
          (Nat.not_odd_iff_even.mpr (toricStar_inter_plaquette_even v.1 v.2 px py))
    simp [hdot, signVal_false]
  refine ⟨((‖φ‖⁻¹ : ℝ) : ℂ) • φ, by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le),
      inv_mul_cancel₀ hnorm_pos.ne'], fun j => ?_⟩
  rcases toricCheck_cases L j with ⟨x, y, rfl⟩ | ⟨px, py, rfl⟩
  · simp [toricHamiltonian_checks_star, Matrix.mulVec_smul, hstar_fix]
  · simp [toricHamiltonian_checks_plaquette, Matrix.mulVec_smul, hplaq_fix]

/-! ### `⌊L / 3⌋²` disjoint triples and the `T`-twisted toric code -/

/-- The `K = ⌊L / 3⌋²` pairwise qubit-disjoint `(B_{3i+1,3j+1}, B_{3i+1,3j}, A_{3i+1,3j+1})`
check triples on the `L × L` 2D toric code. -/
structure ToricDisjointTriples (L : ℕ) where
  /-- First plaquette check index `B_{3i+1, 3j+1}`. -/
  p1 : Fin ((L / 3) * (L / 3)) → Fin (2 * L * L)
  /-- Second plaquette check index `B_{3i+1, 3j}`. -/
  p2 : Fin ((L / 3) * (L / 3)) → Fin (2 * L * L)
  /-- Star check index `A_{3i+1, 3j+1}`. -/
  a : Fin ((L / 3) * (L / 3)) → Fin (2 * L * L)
  /-- Support of `p1 t`. -/
  b1 : Fin ((L / 3) * (L / 3)) → Finset (Fin (2 * L * L))
  /-- Support of `p2 t`. -/
  b2 : Fin ((L / 3) * (L / 3)) → Finset (Fin (2 * L * L))
  /-- Support of `a t`. -/
  starSupp : Fin ((L / 3) * (L / 3)) → Finset (Fin (2 * L * L))
  /-- Unique shared horizontal edge `h(3i+1, 3j+1)` in `b1 t ∩ b2 t ∩ starSupp t`. -/
  sharedEdge : Fin ((L / 3) * (L / 3)) → Fin (2 * L * L)

private theorem triple_row_lt {L : ℕ} (t : Fin ((L / 3) * (L / 3))) :
    t.val / (L / 3) < L / 3 :=
  Nat.div_lt_of_lt_mul t.isLt

private theorem triple_col_lt {L : ℕ} (t : Fin ((L / 3) * (L / 3))) :
    t.val % (L / 3) < L / 3 :=
  Nat.mod_lt _ (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt t.isLt))

private theorem triple_ext {L : ℕ} {t₁ t₂ : Fin ((L / 3) * (L / 3))}
    (hr : t₁.val / (L / 3) = t₂.val / (L / 3)) (hc : t₁.val % (L / 3) = t₂.val % (L / 3)) :
    t₁ = t₂ := by
  apply Fin.ext
  have h1 := Nat.div_add_mod t₁.val (L / 3)
  have h2 := Nat.div_add_mod t₂.val (L / 3)
  rw [← h1, ← h2, hr, hc]

/-- Explicit `K = ⌊L / 3⌋²` qubit-disjoint check triples centered at `(3i+1, 3j+1)`. -/
@[expose] def toricDisjointTriples (L : ℕ) : ToricDisjointTriples L where
  p1 t := plaquetteCheckIdx L
    ⟨3 * (t.val / (L / 3)) + 1, by have := Nat.div_lt_of_lt_mul t.isLt; omega⟩
    ⟨3 * (t.val % (L / 3)) + 1, by
      have := Nat.mod_lt t.val (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt t.isLt)); omega⟩
  p2 t := plaquetteCheckIdx L
    ⟨3 * (t.val / (L / 3)) + 1, by have := Nat.div_lt_of_lt_mul t.isLt; omega⟩
    ⟨3 * (t.val % (L / 3)), by
      have := Nat.mod_lt t.val (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt t.isLt)); omega⟩
  a t := starCheckIdx L
    ⟨3 * (t.val / (L / 3)) + 1, by have := Nat.div_lt_of_lt_mul t.isLt; omega⟩
    ⟨3 * (t.val % (L / 3)) + 1, by
      have := Nat.mod_lt t.val (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt t.isLt)); omega⟩
  b1 t := toricPlaquetteSupport L
    ⟨3 * (t.val / (L / 3)) + 1, by have := Nat.div_lt_of_lt_mul t.isLt; omega⟩
    ⟨3 * (t.val % (L / 3)) + 1, by
      have := Nat.mod_lt t.val (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt t.isLt)); omega⟩
  b2 t := toricPlaquetteSupport L
    ⟨3 * (t.val / (L / 3)) + 1, by have := Nat.div_lt_of_lt_mul t.isLt; omega⟩
    ⟨3 * (t.val % (L / 3)), by
      have := Nat.mod_lt t.val (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt t.isLt)); omega⟩
  starSupp t := toricStarSupport L
    ⟨3 * (t.val / (L / 3)) + 1, by have := Nat.div_lt_of_lt_mul t.isLt; omega⟩
    ⟨3 * (t.val % (L / 3)) + 1, by
      have := Nat.mod_lt t.val (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt t.isLt)); omega⟩
  sharedEdge t := horizEdge L
    ⟨3 * (t.val / (L / 3)) + 1, by have := Nat.div_lt_of_lt_mul t.isLt; omega⟩
    ⟨3 * (t.val % (L / 3)) + 1, by
      have := Nat.mod_lt t.val (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt t.isLt)); omega⟩

/-- Every triple's `b1` support has cardinality `4`. -/
theorem toricDisjointTriples_b1_card (L : ℕ) (t : Fin ((L / 3) * (L / 3))) :
    ((toricDisjointTriples L).b1 t).card = 4 :=
  toricPlaquetteSupport_card (by have := triple_col_lt t; omega) _ _

/-- Every triple's `b2` support has cardinality `4`. -/
theorem toricDisjointTriples_b2_card (L : ℕ) (t : Fin ((L / 3) * (L / 3))) :
    ((toricDisjointTriples L).b2 t).card = 4 :=
  toricPlaquetteSupport_card (by have := triple_col_lt t; omega) _ _

/-- Every triple's star support has cardinality `4`. -/
theorem toricDisjointTriples_starSupp_card (L : ℕ) (t : Fin ((L / 3) * (L / 3))) :
    ((toricDisjointTriples L).starSupp t).card = 4 :=
  toricStarSupport_card (by have := triple_col_lt t; omega) _ _

/-- The two plaquettes `b1 t` and `b2 t` intersect in the single shared edge `sharedEdge t`. -/
theorem toricDisjointTriples_b1_inter_b2 (L : ℕ) (t : Fin ((L / 3) * (L / 3))) :
    (toricDisjointTriples L).b1 t ∩ (toricDisjointTriples L).b2 t =
      {(toricDisjointTriples L).sharedEdge t} := by
  have hc : 3 * (t.val % (L / 3)) + 2 < L := by have := triple_col_lt t; omega
  ext e
  simp only [toricDisjointTriples, toricPlaquetteSupport, Finset.mem_inter, Finset.mem_insert,
    Finset.mem_singleton]
  grind [horizEdge_eq_iff, vertEdge_eq_iff, horizEdge_ne_vertEdge, Fin.ext_iff, toricAdd1_val]

/-- The shared edge of triple `t` lies in its star support. -/
theorem toricDisjointTriples_sharedEdge_mem_starSupp (L : ℕ) (t : Fin ((L / 3) * (L / 3))) :
    (toricDisjointTriples L).sharedEdge t ∈ (toricDisjointTriples L).starSupp t := by
  simp only [toricDisjointTriples, toricStarSupport, Finset.mem_insert, true_or]

private theorem toricDisjointTriples_mem_tile (L : ℕ) (t : Fin ((L / 3) * (L / 3)))
    {e : Fin (2 * L * L)}
    (he : e ∈ (toricDisjointTriples L).b1 t ∪ (toricDisjointTriples L).b2 t ∪
      (toricDisjointTriples L).starSupp t) :
    ∃ x y : Fin L, (e = horizEdge L x y ∨ e = vertEdge L x y) ∧
      x.val / 3 = t.val / (L / 3) ∧ y.val / 3 = t.val % (L / 3) := by
  have hr : 3 * (t.val / (L / 3)) + 2 < L := by have := triple_row_lt t; omega
  have hc : 3 * (t.val % (L / 3)) + 2 < L := by have := triple_col_lt t; omega
  simp only [toricDisjointTriples, toricPlaquetteSupport, toricStarSupport, Finset.mem_union,
    Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with ((rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl)) | (rfl | rfl | rfl | rfl) <;>
    exact ⟨_, _, by first | exact Or.inl rfl | exact Or.inr rfl,
      by grind [toricAdd1_val, toricSub1_val], by grind [toricAdd1_val, toricSub1_val]⟩

/-- Distinct triples have pairwise disjoint total qubit supports `b1 t ∪ b2 t ∪ starSupp t`. -/
theorem toricDisjointTriples_totalSupport_disjoint (L : ℕ)
    {t₁ t₂ : Fin ((L / 3) * (L / 3))} (hne : t₁ ≠ t₂) :
    Disjoint
      ((toricDisjointTriples L).b1 t₁ ∪ (toricDisjointTriples L).b2 t₁ ∪
        (toricDisjointTriples L).starSupp t₁)
      ((toricDisjointTriples L).b1 t₂ ∪ (toricDisjointTriples L).b2 t₂ ∪
        (toricDisjointTriples L).starSupp t₂) := by
  refine Finset.disjoint_left.mpr fun e he1 he2 => ?_
  rcases toricDisjointTriples_mem_tile L t₁ he1 with ⟨x₁, y₁, h₁, hx₁, hy₁⟩
  rcases toricDisjointTriples_mem_tile L t₂ he2 with ⟨x₂, y₂, h₂, hx₂, hy₂⟩
  have ⟨rfl, rfl⟩ : x₁ = x₂ ∧ y₁ = y₂ := by
    grind [horizEdge_eq_iff, vertEdge_eq_iff, horizEdge_ne_vertEdge]
  exact hne (triple_ext (hx₁.symm.trans hx₂) (hy₁.symm.trans hy₂))

/-- The check indices `p1 t` are injective across triples. -/
theorem toricDisjointTriples_p1_injective (L : ℕ) :
    Function.Injective (toricDisjointTriples L).p1 := fun _ _ h => by
  have ⟨hx, hy⟩ := vertEdge_inj (L := L) h
  grind [triple_ext, Fin.ext_iff]

/-- The check indices `p2 t` are injective across triples. -/
theorem toricDisjointTriples_p2_injective (L : ℕ) :
    Function.Injective (toricDisjointTriples L).p2 := fun _ _ h => by
  have ⟨hx, hy⟩ := vertEdge_inj (L := L) h
  grind [triple_ext, Fin.ext_iff]

/-- The check indices `a t` are injective across triples. -/
theorem toricDisjointTriples_a_injective (L : ℕ) :
    Function.Injective (toricDisjointTriples L).a := fun _ _ h => by
  have ⟨hx, hy⟩ := horizEdge_inj (L := L) h
  grind [triple_ext, Fin.ext_iff]

/-- Every `p1 t₁` is distinct from every `p2 t₂`. -/
theorem toricDisjointTriples_p1_ne_p2 (L : ℕ) (t₁ t₂ : Fin ((L / 3) * (L / 3))) :
    (toricDisjointTriples L).p1 t₁ ≠ (toricDisjointTriples L).p2 t₂ := fun h => by
  have := congrArg Fin.val (vertEdge_inj (L := L) h).2
  dsimp only [toricDisjointTriples] at this
  omega

/-- Every `a t₁` is distinct from every `p1 t₂`. -/
theorem toricDisjointTriples_a_ne_p1 (L : ℕ) (t₁ t₂ : Fin ((L / 3) * (L / 3))) :
    (toricDisjointTriples L).a t₁ ≠ (toricDisjointTriples L).p1 t₂ :=
  horizEdge_ne_vertEdge _ _ _ _

/-- Every `a t₁` is distinct from every `p2 t₂`. -/
theorem toricDisjointTriples_a_ne_p2 (L : ℕ) (t₁ t₂ : Fin ((L / 3) * (L / 3))) :
    (toricDisjointTriples L).a t₁ ≠ (toricDisjointTriples L).p2 t₂ :=
  horizEdge_ne_vertEdge _ _ _ _

/-- The set of `K = ⌊L / 3⌋²` shared horizontal edges twisted by `T` gates. -/
@[expose] def toricTwistSet (L : ℕ) : Finset (Fin (2 * L * L)) :=
  Finset.univ.image (toricDisjointTriples L).sharedEdge

/-- The `T`-twisted 2D toric code Hamiltonian: `toricHamiltonian L` conjugated by
`tTwistUnitary (toricTwistSet L)`. -/
@[expose] noncomputable def toricTwistedHamiltonian (L : ℕ) :
    CheckHamiltonian (2 * L * L) (2 * L * L) :=
  (toricHamiltonian L).conjugate (tTwistUnitary (toricTwistSet L))

/-- The `T`-twisted 2D toric code Hamiltonian is commuting for every `L`. -/
theorem toricTwistedHamiltonian_commuting (L : ℕ) : (toricTwistedHamiltonian L).IsCommuting :=
  (toricHamiltonian_commuting L).conjugate _

/-- The `T`-twisted 2D toric code Hamiltonian is frustration-free for every `L`. -/
theorem toricTwistedHamiltonian_frustrationFree (L : ℕ) :
    (toricTwistedHamiltonian L).IsFrustrationFree :=
  (toricHamiltonian_frustrationFree L).conjugate _

/-- The `p1 t` check of `toricHamiltonian L` is `pauliZPow (supportVec (b1 t))`. -/
theorem toricHamiltonian_checks_p1 (L : ℕ) (t : Fin ((L / 3) * (L / 3))) :
    (toricHamiltonian L).checks ((toricDisjointTriples L).p1 t) =
      pauliZPow (supportVec ((toricDisjointTriples L).b1 t)) :=
  toricHamiltonian_checks_plaquette L _ _

/-- The `p2 t` check of `toricHamiltonian L` is `pauliZPow (supportVec (b2 t))`. -/
theorem toricHamiltonian_checks_p2 (L : ℕ) (t : Fin ((L / 3) * (L / 3))) :
    (toricHamiltonian L).checks ((toricDisjointTriples L).p2 t) =
      pauliZPow (supportVec ((toricDisjointTriples L).b2 t)) :=
  toricHamiltonian_checks_plaquette L _ _

/-- The `a t` check of `toricHamiltonian L` is `pauliXPow (supportVec (starSupp t))`. -/
theorem toricHamiltonian_checks_a (L : ℕ) (t : Fin ((L / 3) * (L / 3))) :
    (toricHamiltonian L).checks ((toricDisjointTriples L).a t) =
      pauliXPow (supportVec ((toricDisjointTriples L).starSupp t)) :=
  toricHamiltonian_checks_star L _ _

/-- The `p1 t` check of `toricTwistedHamiltonian L` is unchanged:
`pauliZPow (supportVec (b1 t))`. -/
theorem toricTwistedHamiltonian_checks_p1 (L : ℕ) (t : Fin ((L / 3) * (L / 3))) :
    (toricTwistedHamiltonian L).checks ((toricDisjointTriples L).p1 t) =
      pauliZPow (supportVec ((toricDisjointTriples L).b1 t)) := by
  dsimp only [toricTwistedHamiltonian, CheckHamiltonian.conjugate]
  rw [toricHamiltonian_checks_p1, tTwistUnitary_conj_pauliZPow]

/-- The `p2 t` check of `toricTwistedHamiltonian L` is unchanged:
`pauliZPow (supportVec (b2 t))`. -/
theorem toricTwistedHamiltonian_checks_p2 (L : ℕ) (t : Fin ((L / 3) * (L / 3))) :
    (toricTwistedHamiltonian L).checks ((toricDisjointTriples L).p2 t) =
      pauliZPow (supportVec ((toricDisjointTriples L).b2 t)) := by
  dsimp only [toricTwistedHamiltonian, CheckHamiltonian.conjugate]
  rw [toricHamiltonian_checks_p2, tTwistUnitary_conj_pauliZPow]

/-- Each twisted star check `a t` splits as
`(X^{starSupp t} + pauliXWithY (starSupp t) (sharedEdge t)) / √2`. -/
theorem toricTwistedHamiltonian_checks_a (L : ℕ) (t : Fin ((L / 3) * (L / 3))) :
    (toricTwistedHamiltonian L).checks ((toricDisjointTriples L).a t) =
      (1 / (Real.sqrt 2 : ℂ)) •
        (pauliXPow (supportVec ((toricDisjointTriples L).starSupp t)) +
          pauliXWithY (supportVec ((toricDisjointTriples L).starSupp t))
            ((toricDisjointTriples L).sharedEdge t)) := by
  dsimp only [toricTwistedHamiltonian, CheckHamiltonian.conjugate]
  rw [toricHamiltonian_checks_a]
  refine tTwistUnitary_conj_pauliXPow (toricTwistSet L) _ _
    (Finset.mem_image_of_mem _ (Finset.mem_univ t)) fun q hq => ?_
  simp only [supportVec, decide_eq_true_eq]
  refine ⟨fun hq_star => ?_, fun h => h ▸ toricDisjointTriples_sharedEdge_mem_starSupp L t⟩
  rcases Finset.mem_image.mp hq with ⟨t', _, rfl⟩
  suffices t' = t by rw [this]
  by_contra hne
  exact Finset.disjoint_left.mp (toricDisjointTriples_totalSupport_disjoint L hne)
    (Finset.mem_union_right _ (toricDisjointTriples_sharedEdge_mem_starSupp L t'))
    (Finset.mem_union_right _ hq_star)

/-- The single-qubit `Z` operator on `sharedEdge t` anticommutes with the untwisted star check
`a t`. -/
theorem toricHamiltonian_anticommute_sharedEdge (L : ℕ) (t : Fin ((L / 3) * (L / 3))) :
    pauliZPow (Pi.single ((toricDisjointTriples L).sharedEdge t) true) *
        (toricHamiltonian L).checks ((toricDisjointTriples L).a t) +
      (toricHamiltonian L).checks ((toricDisjointTriples L).a t) *
        pauliZPow (Pi.single ((toricDisjointTriples L).sharedEdge t) true) = 0 := by
  rw [toricHamiltonian_checks_a]
  exact pauliZPow_single_anticommute_pauliXPow
    (decide_eq_true (toricDisjointTriples_sharedEdge_mem_starSupp L t))

/-- The single-qubit `Z` operator on `sharedEdge t` anticommutes with the twisted star check
`a t`. -/
theorem toricTwistedHamiltonian_anticommute_sharedEdge (L : ℕ) (t : Fin ((L / 3) * (L / 3))) :
    pauliZPow (Pi.single ((toricDisjointTriples L).sharedEdge t) true) *
        (toricTwistedHamiltonian L).checks ((toricDisjointTriples L).a t) +
      (toricTwistedHamiltonian L).checks ((toricDisjointTriples L).a t) *
        pauliZPow (Pi.single ((toricDisjointTriples L).sharedEdge t) true) = 0 := by
  have hmem : supportVec ((toricDisjointTriples L).starSupp t)
      ((toricDisjointTriples L).sharedEdge t) = true :=
    decide_eq_true (toricDisjointTriples_sharedEdge_mem_starSupp L t)
  rw [toricTwistedHamiltonian_checks_a, Matrix.mul_smul, Matrix.smul_mul, ← smul_add,
    mul_add, add_mul, add_add_add_comm, pauliZPow_single_anticommute_pauliXPow hmem,
    pauliZPow_single_anticommute_pauliXWithY hmem, add_zero, smul_zero]

/-- For distinct triples `t₁ ≠ t₂`, the `X`- and `Y`-twisted Pauli summands of `a t₁` and `a t₂`
pairwise commute. -/
theorem toricTwistedHamiltonian_pauliPair_comm (L : ℕ)
    {t₁ t₂ : Fin ((L / 3) * (L / 3))} (hne : t₁ ≠ t₂) :
    let P₁ := pauliXPow (supportVec ((toricDisjointTriples L).starSupp t₁))
    let Q₁ := pauliXWithY (supportVec ((toricDisjointTriples L).starSupp t₁))
      ((toricDisjointTriples L).sharedEdge t₁)
    let P₂ := pauliXPow (supportVec ((toricDisjointTriples L).starSupp t₂))
    let Q₂ := pauliXWithY (supportVec ((toricDisjointTriples L).starSupp t₂))
      ((toricDisjointTriples L).sharedEdge t₂)
    P₁ * P₂ = P₂ * P₁ ∧ P₁ * Q₂ = Q₂ * P₁ ∧ Q₁ * P₂ = P₂ * Q₁ ∧ Q₁ * Q₂ = Q₂ * Q₁ := by
  have hnot {u v : Fin ((L / 3) * (L / 3))} (huv : u ≠ v) :
      supportVec ((toricDisjointTriples L).starSupp u) ((toricDisjointTriples L).sharedEdge v) =
        false :=
    decide_eq_false fun hmem =>
      Finset.disjoint_left.mp (toricDisjointTriples_totalSupport_disjoint L huv)
        (Finset.mem_union_right _ hmem)
        (Finset.mem_union_right _ (toricDisjointTriples_sharedEdge_mem_starSupp L v))
  exact ⟨pauliXPow_comm _ _, pauliXPow_comm_pauliXWithY (hnot hne),
    (pauliXPow_comm_pauliXWithY (hnot hne.symm)).symm,
    pauliXWithY_comm_pauliXWithY (hnot hne) (hnot hne.symm)⟩

end Cslib.Quantum
