/-
Copyright (c) 2026 Nick L. Leppelmeier, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nick L. Leppelmeier, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Quantum.StabilizerCode
public import CslibFrontier.Foundations.Quantum.StabilizerProjective3Design
import CslibFrontier.Foundations.Quantum.DensityMatrix.Pure
import CslibFrontier.Foundations.Quantum.SymplecticCliffordNormalForm
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Downstream Consumers of Symplectic Clifford Normal Form

This module develops three downstream applications of
`Cslib.Quantum.exists_symplectic_basis_extension`, `Cslib.Quantum.exists_clifford_hyperbolic_XZ`,
and `Cslib.Quantum.exists_clifford_hyperbolic_XY` from
`CslibFrontier/Foundations/Quantum/SymplecticCliffordNormalForm.lean`:

1. **Matching `K`-`T`-gate ground-state upper bound for commuting hyperbolic `CheckHamiltonian`s:**
   Every commuting `n`-qubit `CheckHamiltonian` whose `K` checks have the hyperbolic form
   `(hermPauliOp (P₁ i) + hermPauliOp (P₂ i)) / √2` is Clifford-equivalent to
   `Cslib.Quantum.magicLocalHamiltonian K` embedded on the first `K` qubits
   (`Cslib.Quantum.checkHamiltonian_hyperbolic_clifford_equiv_magic`), and admits a zero-energy
   `Cslib.Quantum.AdaptiveCliffordT` preparation circuit using `K` `T`-gates and `0` ancillas
   (`Cslib.Quantum.checkHamiltonian_hyperbolic_tGate_upper_bound`), matching the lower bound
   `Cslib.Quantum.adaptive_tGate_energy_lb`
   (`Cslib.Quantum.checkHamiltonian_hyperbolic_tGate_optimal`).
2. **Explicit Clifford encoding unitaries for `StabilizerCode`:**
   Constructing symplectic destabilizer generators and logical `(X̄_i, Z̄_i)` pairs for any
   `Cslib.Quantum.StabilizerCode n` via `exists_symplectic_basis_extension`, together with an
   explicit `IsCliffordUnitary` encoder/decoder (`Cslib.Quantum.StabilizerCodeCliffordEncoder`,
   `Cslib.Quantum.exists_stabilizerCode_cliffordEncoder`) mapping stabilizer/destabilizer and
   logical pairs to single-qubit `(X_j, Z_j)` operators.
3. **Clifford transitivity on `n`-qubit stabilizer states:**
   Every pure stabilizer state `Cslib.Quantum.stabilizerVec L` (`L : UnitStabilizerLabel n`) is
   mapped to `|0^n⟩` up to global phase by a Clifford unitary
   (`Cslib.Quantum.exists_clifford_stabilizerVec_to_ket_zero`), and the Clifford group acts
   transitively on all `n`-qubit pure stabilizer states
   (`Cslib.Quantum.clifford_transitive_stabilizerVec`).

## Main definitions

* `Cslib.Quantum.hadamardClifford`: the `n`-qubit Hadamard transform bundled as a unitary.
* `Cslib.Quantum.magicLocalHamiltonianOn`: `magicLocalHamiltonian K` embedded on the first `K`
  qubits of an `n`-qubit register (`K ≤ n`).
* `Cslib.Quantum.splitAppendEquiv`: equivalence splitting `Fin n → Bool` at `K ≤ n`.
* `Cslib.Quantum.StabilizerCodeCliffordEncoder`: bundled symplectic decomposition and Clifford
  encoder for a `StabilizerCode n`.

## Main results

* `Cslib.Quantum.isCliffordUnitary_hadamardClifford`: `hadamardClifford n` is a Clifford unitary.
* `Cslib.Quantum.checkHamiltonian_hyperbolic_clifford_equiv_magic`,
  `Cslib.Quantum.checkHamiltonian_hyperbolic_tGate_upper_bound`,
  `Cslib.Quantum.checkHamiltonian_hyperbolic_tGate_optimal`: Clifford equivalence to
  `magicLocalHamiltonianOn` and matching `K`-`T`-gate `0`-ancilla preparation.
* `Cslib.Quantum.exists_stabilizerCode_cliffordEncoder`: existence of a Clifford encoder/decoder
  for every `StabilizerCode n`.
* `Cslib.Quantum.exists_clifford_stabilizerVec_to_ket_zero`,
  `Cslib.Quantum.clifford_transitive_stabilizerVec`,
  `Cslib.Quantum.exists_unitStabilizerLabel_ket_zero`: Clifford transitivity on
  `UnitStabilizerLabel n`.
-/

public section

namespace Cslib.Quantum

open Matrix Finset BitString
open scoped Kronecker

/-! ### 1. Hadamard Clifford unitary -/

/-- The `n`-qubit Hadamard transform `hadamardN n` bundled as a unitary matrix. -/
@[expose] noncomputable def hadamardClifford (n : ℕ) : unitaryGroup (Fin n → Bool) ℂ :=
  ⟨hadamardN n, hadamardN_mem_unitaryGroup n⟩

/-- The `n`-qubit Hadamard matrix `hadamardClifford n` is a Clifford unitary for all `n`. -/
theorem isCliffordUnitary_hadamardClifford (n : ℕ) :
    IsCliffordUnitary (hadamardClifford n) := by
  intro p
  let x' := (toZModSpace (Fin n)).symm p.1
  let z' := (toZModSpace (Fin n)).symm p.2
  have hZ : hadamardN n * pauliZPow z' * hadamardN n = pauliXPow z' := by
    rw [← hadamardN_conj_pauliXPow, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      hadamardN_mul_self, Matrix.one_mul, Matrix.mul_assoc, hadamardN_mul_self, Matrix.mul_one]
  refine ⟨(p.2, p.1), z' ⬝ᵥ x', ?_⟩
  change hadamardN n * hermPauliOp p * (hadamardN n)ᴴ = _
  rw [(hadamardN_isHermitian n).eq, hermPauliOp, hermPauliOp,
    show yCount (p.2, p.1) = yCount p by simp [yCount, and_comm],
    Matrix.mul_smul, Matrix.smul_mul, smul_smul,
    show (if z' ⬝ᵥ x' then (-1 : ℂ) else 1) = (signVal (z' ⬝ᵥ x') : ℂ) by
      cases z' ⬝ᵥ x' <;> simp [signVal],
    mul_comm (signVal _ : ℂ), ← smul_smul]
  congr 1
  dsimp only
  rw [← pauliZPow_mul_pauliXPow, ← hadamardN_conj_pauliXPow x', ← hZ]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (hadamardN n) (hadamardN n), hadamardN_mul_self, Matrix.one_mul]

/-! ### 2. Commuting hyperbolic CheckHamiltonians and matching K-T-gate upper bound -/

/-- The `K`-qubit `magicLocalHamiltonian K` embedded on the first `K` qubits of an `n`-qubit
register (`K ≤ n`). -/
@[expose] noncomputable def magicLocalHamiltonianOn (n K : ℕ) (hKn : K ≤ n) :
    CheckHamiltonian n K where
  checks i :=
    (1 / (Real.sqrt 2 : ℂ)) •
      (hermPauliOp (Pi.single ⟨i.val, Nat.lt_of_lt_of_le i.isLt hKn⟩ 1, 0) +
       hermPauliOp (Pi.single ⟨i.val, Nat.lt_of_lt_of_le i.isLt hKn⟩ 1,
         Pi.single ⟨i.val, Nat.lt_of_lt_of_le i.isLt hKn⟩ 1))
  isHermitian _ := scaled_sum_single_XY_isHermitian _
  sq_eq_one _ := scaled_sum_single_XY_sq_eq_one _

/-- Equivalence splitting an `n`-qubit bitstring into the first `K` and remaining `n - K` bits. -/
@[expose] def splitAppendEquiv {n K : ℕ} (hKn : K ≤ n) :
    (Fin K → Bool) × (Fin (n - K) → Bool) ≃ (Fin n → Bool) where
  toFun p q := if h : q.val < K then p.1 ⟨q.val, h⟩ else p.2 ⟨q.val - K, by omega⟩
  invFun z := (fun i => z ⟨i.val, Nat.lt_of_lt_of_le i.isLt hKn⟩, fun j => z ⟨K + j.val, by omega⟩)
  left_inv p := Prod.ext
    (funext fun i => by
      dsimp only
      rw [dite_eq_left i.isLt])
    (funext fun j => by
      dsimp only
      rw [dite_eq_right (Nat.not_lt.mpr (Nat.le_add_right K j.val))]
      exact congrArg p.2 (Fin.ext (Nat.add_sub_cancel_left K j.val)))
  right_inv z := funext fun q => by
    dsimp only
    split_ifs with hq
    · rfl
    · exact congrArg z (Fin.ext (Nat.add_sub_of_le (Nat.not_lt.mp hq)))

private lemma hermPauliOp_single_submatrix_append {n K : ℕ} (hKn : K ≤ n) (i : Fin K)
    (b_n : Fin n → ZMod 2) (b_K : Fin K → ZMod 2)
    (hb_K : (b_n = 0 ∧ b_K = 0) ∨
      (b_n = Pi.single ⟨i.val, Nat.lt_of_lt_of_le i.isLt hKn⟩ 1 ∧ b_K = Pi.single i 1)) :
    let i' : Fin n := ⟨i.val, Nat.lt_of_lt_of_le i.isLt hKn⟩
    (hermPauliOp (Pi.single i' 1, b_n)).submatrix (splitAppendEquiv hKn) (splitAppendEquiv hKn) =
      hermPauliOp (Pi.single i 1, b_K) ⊗ₖ (1 : Matrix (Fin (n - K) → Bool) _ ℂ) := by
  intro i'
  have hsingle {m : ℕ} (k : Fin m) :
      (toZModSpace (Fin m)).symm (Pi.single k (1 : ZMod 2)) = Pi.single k true := by
    rw [← bitEquiv_symm_true, ← toZModSpace_single, LinearEquiv.symm_apply_apply]
  have hy_eq : yCount (Pi.single i' (1 : ZMod 2), b_n) = yCount (Pi.single i 1, b_K) := by
    rcases hb_K with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp [yCount]
    · have h1 {m : ℕ} (k : Fin m) : yCount (Pi.single k 1, Pi.single k 1) = 1 := by
        have : (Finset.univ.filter fun j : Fin m =>
            (Pi.single k (1 : ZMod 2) : Fin m → ZMod 2) j = 1) = {k} :=
          Finset.ext fun j => by by_cases h : j = k <;> simp [h]
        simp [yCount, this]
      rw [h1, h1]
  ext ⟨y₁, y₂⟩ ⟨z₁, z₂⟩
  simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
  rw [hermPauliOp, hermPauliOp, hy_eq, hsingle, hsingle, ← pauliString, ← pauliString,
    Matrix.smul_apply, Matrix.smul_apply, pauliString_apply, pauliString_apply, smul_eq_mul,
    smul_eq_mul]
  have hsplit : splitAppendEquiv hKn (y₁, y₂) + Pi.single i' true =
      splitAppendEquiv hKn (y₁ + Pi.single i true, y₂) := funext fun q => by
    simp only [splitAppendEquiv, Equiv.coe_fn_mk, Pi.add_apply]
    split_ifs with hq
    · simp [Pi.single_apply, Fin.ext_iff, i']
    · simp [show q ≠ i' from fun h => hq (h ▸ i.isLt)]
  have hadd : (splitAppendEquiv hKn (z₁, z₂) = splitAppendEquiv hKn (y₁, y₂) + Pi.single i' true) ↔
      (z₁ = y₁ + Pi.single i true ∧ z₂ = y₂) := by
    rw [hsplit, (splitAppendEquiv hKn).apply_eq_iff_eq, Prod.ext_iff]
  have hdot : (toZModSpace (Fin n)).symm b_n ⬝ᵥ splitAppendEquiv hKn (z₁, z₂) =
      (toZModSpace (Fin K)).symm b_K ⬝ᵥ z₁ := by
    rcases hb_K with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [map_zero, zero_dotProduct]
    · rw [hsingle, hsingle, single_dotProduct, single_dotProduct]
      simp [Bool.mul_eq_and, splitAppendEquiv, i.isLt]
  rw [hdot]
  rcases eq_or_ne y₂ z₂ with rfl | hyz
  · simp [hadd]
  · simp [hadd, hyz, Ne.symm hyz]

/-- On the product register `(Fin K → Bool) × (Fin (n - K) → Bool)`,
`magicLocalHamiltonianOn n K hKn` acts as `(magicLocalHamiltonian K) ⊗ₖ 1`. -/
theorem magicLocalHamiltonianOn_submatrix_append {n K : ℕ} (hKn : K ≤ n) (i : Fin K) :
    ((magicLocalHamiltonianOn n K hKn).checks i).submatrix
        (splitAppendEquiv hKn) (splitAppendEquiv hKn) =
      (magicLocalHamiltonian K).checks i ⊗ₖ
        (1 : Matrix (Fin (n - K) → Bool) (Fin (n - K) → Bool) ℂ) := by
  simp only [magicLocalHamiltonianOn, magicLocalHamiltonian, Matrix.submatrix_smul,
    Matrix.submatrix_add, Pi.smul_apply, Pi.add_apply,
    hermPauliOp_single_submatrix_append hKn i 0 0 (Or.inl ⟨rfl, rfl⟩),
    hermPauliOp_single_submatrix_append hKn i _ _ (Or.inr ⟨rfl, rfl⟩),
    ← Matrix.add_kronecker, ← Matrix.smul_kronecker]

private lemma pauliSymp_snd_eq_zero_of_isCommuting {n K : ℕ} (H : CheckHamiltonian n K)
    (hC : H.IsCommuting) (P₁ P₂ : Fin K → PauliVec n)
    (hcomm : ∀ i j, i ≠ j → pauliSymp (P₁ i) (P₁ j) = 0 ∧ pauliSymp (P₁ i) (P₂ j) = 0)
    (hchk : ∀ i, H.checks i = (1 / (Real.sqrt 2 : ℂ)) • (hermPauliOp (P₁ i) + hermPauliOp (P₂ i)))
    {i j : Fin K} (hij : i ≠ j) : pauliSymp (P₂ i) (P₂ j) = 0 := by
  have hcommOp {p q : PauliVec n} (h : pauliSymp p q = 0) :
      hermPauliOp p * hermPauliOp q = hermPauliOp q * hermPauliOp p := by
    simpa only [h, ↓reduceIte, one_smul] using hermPauliOp_mul_comm_iff p q
  have hsq2 : (1 / (Real.sqrt 2 : ℂ)) ≠ 0 :=
    div_ne_zero one_ne_zero (by exact_mod_cast (Real.sqrt_pos.mpr two_pos).ne')
  have hmul := hC i j
  simp only [hchk, Matrix.smul_mul, Matrix.mul_smul, smul_smul] at hmul
  have hmul := smul_right_injective _ (mul_ne_zero hsq2 hsq2) hmul
  simp only [add_mul, mul_add, hcommOp (hcomm i j hij).1, hcommOp (hcomm i j hij).2,
    hcommOp ((pauliSymp_comm _ _).trans (hcomm j i hij.symm).2)] at hmul
  have h22 : hermPauliOp (P₂ i) * hermPauliOp (P₂ j) = hermPauliOp (P₂ j) * hermPauliOp (P₂ i) :=
    add_left_cancel (add_left_cancel ((add_add_add_comm _ _ _ _).trans hmul))
  by_contra hne
  rw [hermPauliOp_mul_comm_iff, ite_eq_right hne, neg_one_smul] at h22
  have h1 := congrArg (hermPauliOp (P₂ j) * · * hermPauliOp (P₂ i)) h22
  simp only [Matrix.mul_neg, Matrix.neg_mul, ← Matrix.mul_assoc, hermPauliOp_mul_self,
    Matrix.one_mul] at h1
  have h1' : (-1 : ℂ) = 1 := by
    simpa only [Matrix.neg_apply, Matrix.one_apply_eq] using
      congrFun (congrFun h1 (fun _ => false)) (fun _ => false)
  norm_num at h1'

/-- **Clifford Equivalence to `magicLocalHamiltonian`:**
Every commuting `n`-qubit `CheckHamiltonian` whose `K` checks have the hyperbolic form
`(hermPauliOp (P₁ i) + hermPauliOp (P₂ i)) / √2` with `P₁ i` commuting with `P₁ j` and `P₂ j`
(`i ≠ j`) satisfies `K ≤ n` and is Clifford-conjugate to `magicLocalHamiltonianOn n K hKn`. -/
theorem checkHamiltonian_hyperbolic_clifford_equiv_magic {n K : ℕ} (H : CheckHamiltonian n K)
    (hC : H.IsCommuting) (P₁ P₂ : Fin K → PauliVec n)
    (hcomm : ∀ i j, i ≠ j → pauliSymp (P₁ i) (P₁ j) = 0 ∧ pauliSymp (P₁ i) (P₂ j) = 0)
    (hchk : ∀ i, H.checks i = (1 / (Real.sqrt 2 : ℂ)) • (hermPauliOp (P₁ i) + hermPauliOp (P₂ i))) :
    ∃ (hKn : K ≤ n) (U : unitaryGroup (Fin n → Bool) ℂ), IsCliffordUnitary U ∧
      H.conjugate U = magicLocalHamiltonianOn n K hKn := by
  have hpair (i : Fin K) : pauliSymp (P₁ i) (P₂ i) = 1 :=
    pauliSymp_eq_one_of_scaled_sum_sq_eq_one (hchk i ▸ H.sq_eq_one i)
  have hcomm' : ∀ i j, i ≠ j →
      pauliSymp (P₁ i) (P₁ j) = 0 ∧ pauliSymp (P₁ i) (P₂ j) = 0 ∧ pauliSymp (P₂ i) (P₂ j) = 0 :=
    fun i j hij => ⟨(hcomm i j hij).1, (hcomm i j hij).2,
      pauliSymp_snd_eq_zero_of_isCommuting H hC P₁ P₂ hcomm hchk hij⟩
  obtain ⟨hKn, U, hU, hact⟩ := exists_clifford_hyperbolic_XY P₁ P₂ hpair hcomm'
  refine ⟨hKn, U, hU, CheckHamiltonian.ext (funext fun i => ?_)⟩
  dsimp only [CheckHamiltonian.conjugate, magicLocalHamiltonianOn]
  rw [hchk i, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
    (hact i).1, (hact i).2]

/-- Specialization of `checkHamiltonian_hyperbolic_clifford_equiv_magic` to `n = K`:
`H.conjugate U = magicLocalHamiltonian K`. -/
theorem checkHamiltonian_hyperbolic_clifford_equiv_magic_self {K : ℕ} (H : CheckHamiltonian K K)
    (hC : H.IsCommuting) (P₁ P₂ : Fin K → PauliVec K)
    (hcomm : ∀ i j, i ≠ j → pauliSymp (P₁ i) (P₁ j) = 0 ∧ pauliSymp (P₁ i) (P₂ j) = 0)
    (hchk : ∀ i, H.checks i = (1 / (Real.sqrt 2 : ℂ)) • (hermPauliOp (P₁ i) + hermPauliOp (P₂ i))) :
    ∃ U : unitaryGroup (Fin K → Bool) ℂ, IsCliffordUnitary U ∧
      H.conjugate U = magicLocalHamiltonian K := by
  obtain ⟨_, U, hU, heq⟩ :=
    checkHamiltonian_hyperbolic_clifford_equiv_magic H hC P₁ P₂ hcomm hchk
  exact ⟨U, hU, heq⟩

private noncomputable def applyTGates {n : ℕ} :
    ∀ k : ℕ, k ≤ n → AdaptiveCliffordT n 0 → AdaptiveCliffordT n k
  | 0, _, next => next
  | k + 1, hk, next =>
    AdaptiveCliffordT.tGate ⟨k, hk⟩ (applyTGates k (Nat.le_of_lt hk) next)

private lemma applyTGates_branches {n : ℕ} :
    ∀ (k : ℕ) (hk : k ≤ n) (next : AdaptiveCliffordT n 0) (ψ : Qubits n),
      (applyTGates k hk next).branches ψ =
        next.branches (WithLp.toLp 2 fun x : Fin n → Bool =>
          (∏ i : Fin k, if x ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩ then zeta8 else 1) *
            ψ.ofLp x)
  | 0, _, _, _ => by simp [applyTGates]
  | k + 1, hk, next, ψ => by
    change (applyTGates k (Nat.le_of_lt hk) next).branches
      (unitaryEquiv (tGateUnitary ⟨k, hk⟩) ψ) = _
    rw [applyTGates_branches]
    congr 1
    ext x
    have hdiag : (unitaryEquiv (tGateUnitary ⟨k, hk⟩) ψ).ofLp x =
        (if x ⟨k, hk⟩ then zeta8 else 1) * ψ.ofLp x := by
      change (Matrix.diagonal (tTwistDiag {⟨k, hk⟩}) *ᵥ ψ.ofLp) x = _
      rw [Matrix.mulVec_diagonal, tTwistDiag, Finset.prod_singleton]
    dsimp only
    rw [hdiag, Fin.prod_univ_castSucc]
    simp only [Fin.val_last, Fin.val_castSucc]
    ring

private noncomputable def magicEmbedState (n K : ℕ) (hKn : K ≤ n) : Qubits n :=
  WithLp.toLp 2 fun x : Fin n → Bool =>
    (((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) : ℂ) *
      tTwistDiag (Finset.univ.image fun i : Fin K =>
        (⟨i.val, Nat.lt_of_lt_of_le i.isLt hKn⟩ : Fin n)) x

private lemma hadamardClifford_ket_zero_apply (n : ℕ) (x : Fin n → Bool) :
    (unitaryEquiv (hadamardClifford n) (ket (fun _ => false))).ofLp x =
      (((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) : ℂ) := by
  change (hadamardN n *ᵥ (ket (fun _ => false)).ofLp) x = _
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single_of_mem (fun _ => false) (Finset.mem_univ _)
    fun z _ hz => by simp [ket_apply, hz]]
  have hdot : x ⬝ᵥ (fun _ : Fin n => false) = false := dotProduct_zero x
  simp [ket_apply, hadamardN_apply, hdot, signVal_false]

private lemma unitary_conj_pureState {n : ℕ} (U : unitaryGroup (Fin n → Bool) ℂ) (φ : Qubits n) :
    U.val * pureState φ * U.valᴴ = pureState (unitaryEquiv U φ) :=
  mul_pureState_mul_conjTranspose U.val φ

/-- **Matching `K`-`T`-Gate Ground-State Upper Bound:**
Every commuting `n`-qubit `CheckHamiltonian` whose `K` checks have the hyperbolic form
`(hermPauliOp (P₁ i) + hermPauliOp (P₂ i)) / √2` with `P₁ i` commuting with `P₁ j` and `P₂ j`
(`i ≠ j`) is frustration-free and admits a deterministic `AdaptiveCliffordT (n + 0) K` preparation
circuit using `K` `T`-gates and `0` ancillas achieving exact zero energy. -/
theorem checkHamiltonian_hyperbolic_tGate_upper_bound {n K : ℕ} (H : CheckHamiltonian n K)
    (hC : H.IsCommuting) (P₁ P₂ : Fin K → PauliVec n)
    (hcomm : ∀ i j, i ≠ j → pauliSymp (P₁ i) (P₁ j) = 0 ∧ pauliSymp (P₁ i) (P₂ j) = 0)
    (hchk : ∀ i, H.checks i = (1 / (Real.sqrt 2 : ℂ)) • (hermPauliOp (P₁ i) + hermPauliOp (P₂ i))) :
    H.IsFrustrationFree ∧
      ∃ C : AdaptiveCliffordT (n + 0) K,
        H.energy (C.outputSystemState n 0) = 0 ∧
        ∃ ψ : Qubits n, ‖ψ‖ = 1 ∧ C.outputSystemState n 0 = pureState ψ := by
  obtain ⟨hKn, U, hU, hconj⟩ :=
    checkHamiltonian_hyperbolic_clifford_equiv_magic H hC P₁ P₂ hcomm hchk
  let C : AdaptiveCliffordT (n + 0) K :=
    AdaptiveCliffordT.clifford (hadamardClifford n) (isCliffordUnitary_hadamardClifford n)
      (applyTGates K hKn (AdaptiveCliffordT.clifford (star U) (isCliffordUnitary_star hU) .halt))
  let ψ : Qubits n := unitaryEquiv (star U) (magicEmbedState n K hKn)
  have hbranches : C.branches (ket (fun _ => false)) = [(1, ψ)] := by
    change (applyTGates K hKn _).branches (unitaryEquiv (hadamardClifford n) _) = _
    rw [applyTGates_branches]
    refine congrArg
      (AdaptiveCliffordT.clifford (star U) (isCliffordUnitary_star hU) .halt).branches ?_
    ext x
    simp [magicEmbedState, tTwistDiag, hadamardClifford_ket_zero_apply,
      Finset.prod_image fun _ _ _ _ h => Fin.ext (Fin.mk.inj h), mul_comm]
  have hsys : C.outputSystemState n 0 = pureState ψ := by
    rw [AdaptiveCliffordT.outputSystemState, partialTraceAnc_zero,
      AdaptiveCliffordT.outputDensityMatrix, hbranches]
    simp
  have hψ_norm : ‖ψ‖ = 1 :=
    (stabilizerNullity_adaptive_le C (1, ψ) (hbranches ▸ List.mem_singleton_self _)).2.1
  have hfix (i : Fin K) :
      (magicLocalHamiltonianOn n K hKn).checks i *ᵥ (magicEmbedState n K hKn).ofLp =
        (magicEmbedState n K hKn).ofLp :=
    scaled_sum_single_XY_mulVec_eq_self ⟨i.val, Nat.lt_of_lt_of_le i.isLt hKn⟩ _ fun x => by
      simp only [magicEmbedState,
        tTwistDiag_update (Finset.mem_image_of_mem _ (Finset.mem_univ i))]
      ring
  refine ⟨?_, C, ?_, ψ, hψ_norm, hsys⟩
  · rw [← CheckHamiltonian.conjugate_star_cancel H U, hconj]
    exact CheckHamiltonian.IsFrustrationFree.conjugate (H := magicLocalHamiltonianOn n K hKn)
      ⟨magicEmbedState n K hKn, ((unitaryEquiv (star U)).norm_map _).symm.trans hψ_norm, hfix⟩
      (star U)
  · rw [hsys, ← H.energy_conj_unitary U (pureState ψ), unitary_conj_pureState, hconj,
      show unitaryEquiv U ψ = magicEmbedState n K hKn by simp [ψ, ← unitaryEquiv_mul]]
    exact @CheckHamiltonian.energy_pureState_eq_zero n K
      (magicLocalHamiltonianOn n K hKn) (magicEmbedState n K hKn) hfix

/-- **Tightness / Optimality for Commuting Hyperbolic `CheckHamiltonian`s:**
Combining `checkHamiltonian_hyperbolic_tGate_upper_bound` with `adaptive_tGate_energy_lb`:
`K` `T`-gates and `0` ancillas suffice for zero energy, and any adaptive Clifford + `T` circuit
with `t` `T`-gates and arbitrary ancillas `a` obeys the matching lower bound
`(max 0 (K - t) / K) * ((2 - √2) / 4) ≤ H.energy (C.outputSystemState n a)`. -/
theorem checkHamiltonian_hyperbolic_tGate_optimal {n K : ℕ} (H : CheckHamiltonian n K)
    (hC : H.IsCommuting) (P₁ P₂ : Fin K → PauliVec n)
    (hcomm : ∀ i j, i ≠ j → pauliSymp (P₁ i) (P₁ j) = 0 ∧ pauliSymp (P₁ i) (P₂ j) = 0)
    (hchk : ∀ i, H.checks i = (1 / (Real.sqrt 2 : ℂ)) • (hermPauliOp (P₁ i) + hermPauliOp (P₂ i))) :
    (∃ C : AdaptiveCliffordT (n + 0) K, H.energy (C.outputSystemState n 0) = 0) ∧
      (∀ (a t : ℕ) (C : AdaptiveCliffordT (n + a) t),
        (max (0 : ℝ) ((K : ℝ) - (t : ℝ)) / (K : ℝ)) * ((2 - Real.sqrt 2) / 4) ≤
          H.energy (C.outputSystemState n a)) :=
  ⟨let h := checkHamiltonian_hyperbolic_tGate_upper_bound H hC P₁ P₂ hcomm hchk
   ⟨h.2.choose, h.2.choose_spec.1⟩,
   fun _ _ C => adaptive_tGate_energy_lb H (Function.Embedding.refl (Fin K)) P₁ P₂ hcomm hchk C⟩

/-! ### 3. Explicit Clifford encoding unitaries for StabilizerCode -/

private lemma exists_destabilizer_preimage {n r : ℕ} (S : Submodule (ZMod 2) (PauliVec n))
    (b : Module.Basis (Fin r) (ZMod 2) S) (i : Fin r) :
    ∃ p : PauliVec n, ∀ j : Fin r, pauliSymp p (b j).val = if j = i then 1 else 0 := by
  have hsurj : Function.Surjective (S.subtype.dualMap.comp (pauliSympToDual n)) :=
    (LinearMap.dualMap_surjective_iff.mpr S.injective_subtype).comp (pauliSympToDual_bijective n).2
  obtain ⟨p, hp⟩ := hsurj (b.coord i)
  refine ⟨p, fun j => ?_⟩
  simpa [pauliSympToDual, Module.Basis.coord_apply, Finsupp.single_apply, eq_comm] using
    congrArg (fun f => f (b j)) hp

private lemma exists_destabilizers_of_basis {n r : ℕ} (S : Submodule (ZMod 2) (PauliVec n))
    (hiso : ∀ p ∈ S, ∀ q ∈ S, pauliSymp p q = 0) (b : Module.Basis (Fin r) (ZMod 2) S) :
    ∃ d : Fin r → PauliVec n,
      (∀ i, pauliSymp (d i) (b i).val = 1) ∧
      (∀ i j, i ≠ j → pauliSymp (d i) (d j) = 0 ∧ pauliSymp (d i) (b j).val = 0) := by
  choose d₀ hd₀ using exists_destabilizer_preimage S b
  let c : Fin r → Fin r → ZMod 2 := fun i j => if j < i then pauliSymp (d₀ i) (d₀ j) else 0
  let d : Fin r → PauliVec n := fun i => d₀ i + ∑ j : Fin r, c i j • (b j).val
  have hs_orth (w : PauliVec n) (hw : w ∈ S) (a : Fin r) :
      pauliSymp (∑ j : Fin r, c a j • (b j).val) w = 0 :=
    pauliSymp_sum_smul_eq_zero (c a) (fun j => (b j).val) w fun j => hiso _ (b j).property _ hw
  have hsum (a u : Fin r) : pauliSymp (∑ j : Fin r, c a j • (b j).val) (d₀ u) = c a u :=
    pauliSymp_sum_smul_eq_single (c a) (fun j => (b j).val) u (d₀ u)
      (by simp [pauliSymp_comm, hd₀ u u]) fun j hj => by simp [pauliSymp_comm, hd₀ u j, hj]
  refine ⟨d, fun i => by simp [d, pauliSymp_add_left, hs_orth _ (b i).property, hd₀],
    fun i j hij => ⟨?_, by simp [d, pauliSymp_add_left, hs_orth _ (b j).property, hd₀, hij.symm]⟩⟩
  have hsum3 : pauliSymp (∑ l : Fin r, c i l • (b l).val) (∑ l : Fin r, c j l • (b l).val) = 0 :=
    hs_orth _ (S.sum_mem fun l _ => S.smul_mem _ (b l).property) i
  simp only [d, pauliSymp_add_left, pauliSymp_add_right, pauliSymp_comm (d₀ i) (∑ _, _),
    hsum, hsum3, add_zero]
  rcases hij.lt_or_gt with h | h
  · simp [c, h, not_lt_of_gt h, pauliSymp_comm (d₀ j) (d₀ i), CharTwo.add_self_eq_zero]
  · simp [c, h, not_lt_of_gt h, CharTwo.add_self_eq_zero]

/-- In a stabilizer code `C : StabilizerCode n`, `finrank C.stab + i.val < n` for
`i : Fin C.logicalDim`. -/
lemma StabilizerCode.add_lt_of_lt_logicalDim {n : ℕ} (C : StabilizerCode n) (i : Fin C.logicalDim) :
    Module.finrank (ZMod 2) C.stab + i.val < n := by
  have hi : i.val < n - Module.finrank (ZMod 2) C.stab := i.isLt
  omega

/-- Bundled symplectic decomposition and explicit Clifford encoder/decoder for a
`StabilizerCode n`: stabilizer/destabilizer pairs `(destabGen j, stabGen j)` (`j < finrank C.stab`)
and logical pairs `(logicalX i, logicalZ i)` (`i < C.logicalDim`), together with a Clifford
unitary `unitary` mapping them to single-qubit `(X_m, Z_m)` operators. -/
structure StabilizerCodeCliffordEncoder {n : ℕ} (C : StabilizerCode n) where
  /-- A `ZMod 2`-basis of stabilizer generators for `C.stab`. -/
  stabGen : Fin (Module.finrank (ZMod 2) C.stab) → PauliVec n
  /-- Matching destabilizer generators satisfying `ω(destabGen j, stabGen j) = 1`. -/
  destabGen : Fin (Module.finrank (ZMod 2) C.stab) → PauliVec n
  /-- Logical `X̄_i` Pauli representatives in `C.centralizer`. -/
  logicalX : Fin C.logicalDim → PauliVec n
  /-- Logical `Z̄_i` Pauli representatives in `C.centralizer`. -/
  logicalZ : Fin C.logicalDim → PauliVec n
  /-- Clifford unitary mapping stabilizer/destabilizer and logical pairs to single-qubit Paulis. -/
  unitary : unitaryGroup (Fin n → Bool) ℂ
  /-- Proof that `unitary` is Clifford. -/
  isClifford : IsCliffordUnitary unitary
  /-- `stabGen` spans `C.stab`. -/
  span_stabGen : Submodule.span (ZMod 2) (Set.range stabGen) = C.stab
  /-- `stabGen` is `ZMod 2`-linearly independent. -/
  linearIndep_stabGen : LinearIndependent (ZMod 2) stabGen
  /-- Every logical `X̄_i` lies in the centralizer `C.centralizer`. -/
  logicalX_mem_centralizer : ∀ i, logicalX i ∈ C.centralizer
  /-- Every logical `Z̄_i` lies in the centralizer `C.centralizer`. -/
  logicalZ_mem_centralizer : ∀ i, logicalZ i ∈ C.centralizer
  /-- `C.centralizer` decomposes as `C.stab` joined with the logical Pauli span. -/
  span_logical_sup_stab :
    C.stab ⊔ Submodule.span (ZMod 2) (Set.range logicalX ∪ Set.range logicalZ) = C.centralizer
  /-- `C.stab` meets the logical Pauli span trivially. -/
  stab_inf_span_logical :
    C.stab ⊓ Submodule.span (ZMod 2) (Set.range logicalX ∪ Set.range logicalZ) = ⊥
  /-- Canonical hyperbolic pairing between destabilizers and stabilizers. -/
  destab_stab_symp : ∀ j, pauliSymp (destabGen j) (stabGen j) = 1
  /-- Canonical hyperbolic pairing between logical `X̄_i` and `Z̄_i`. -/
  logical_symp : ∀ i, pauliSymp (logicalX i) (logicalZ i) = 1
  /-- `unitary` conjugates `(destabGen j, stabGen j)` to single-qubit `(X_j, Z_j)`. -/
  conj_stab : ∀ j : Fin (Module.finrank (ZMod 2) C.stab),
    unitary.val * hermPauliOp (destabGen j) * unitary.valᴴ =
      hermPauliOp (Pi.single ⟨j.val, Nat.lt_of_lt_of_le j.isLt
        (isotropic_finrank_le C.stab C.isotropic)⟩ 1, 0) ∧
    unitary.val * hermPauliOp (stabGen j) * unitary.valᴴ =
      hermPauliOp (0, Pi.single ⟨j.val, Nat.lt_of_lt_of_le j.isLt
        (isotropic_finrank_le C.stab C.isotropic)⟩ 1)
  /-- `unitary` conjugates `(logicalX i, logicalZ i)` to `(X_{r+i}, Z_{r+i})`. -/
  conj_logical : ∀ i : Fin C.logicalDim,
    unitary.val * hermPauliOp (logicalX i) * unitary.valᴴ =
      hermPauliOp (Pi.single ⟨Module.finrank (ZMod 2) C.stab + i.val,
        C.add_lt_of_lt_logicalDim i⟩ 1, 0) ∧
    unitary.val * hermPauliOp (logicalZ i) * unitary.valᴴ =
      hermPauliOp (0, Pi.single ⟨Module.finrank (ZMod 2) C.stab + i.val,
        C.add_lt_of_lt_logicalDim i⟩ 1)

namespace StabilizerCodeCliffordEncoder

variable {n : ℕ} {C : StabilizerCode n} (E : StabilizerCodeCliffordEncoder C)

/-- The inverse Clifford unitary `star E.unitary`, mapping single-qubit `(X_m, Z_m)` operators
forward into the encoded stabilizer/destabilizer and logical operators of `C`. -/
@[expose] noncomputable def encodeUnitary : unitaryGroup (Fin n → Bool) ℂ :=
  star E.unitary

/-- `E.encodeUnitary` is a Clifford unitary. -/
theorem encodeUnitary_isClifford : IsCliffordUnitary E.encodeUnitary :=
  isCliffordUnitary_star E.isClifford

private lemma conj_inv_of_conj {M N : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (h : E.unitary.val * M * E.unitary.valᴴ = N) :
    E.encodeUnitary.val * N * E.encodeUnitary.valᴴ = M := by
  have hU2 : E.unitary.valᴴ * E.unitary.val = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp E.unitary.property
  simp [encodeUnitary, Matrix.star_eq_conjTranspose, ← h, Matrix.mul_assoc,
    ← Matrix.mul_assoc E.unitary.valᴴ, hU2]

/-- `E.encodeUnitary` maps single-qubit `(X_j, Z_j)` (`j < finrank C.stab`) to
`(E.destabGen j, E.stabGen j)`. -/
theorem encodeUnitary_conj_stab (j : Fin (Module.finrank (ZMod 2) C.stab)) :
    E.encodeUnitary.val * hermPauliOp (Pi.single ⟨j.val, Nat.lt_of_lt_of_le j.isLt
        (isotropic_finrank_le C.stab C.isotropic)⟩ 1, 0) * E.encodeUnitary.valᴴ =
      hermPauliOp (E.destabGen j) ∧
    E.encodeUnitary.val * hermPauliOp (0, Pi.single ⟨j.val, Nat.lt_of_lt_of_le j.isLt
        (isotropic_finrank_le C.stab C.isotropic)⟩ 1) * E.encodeUnitary.valᴴ =
      hermPauliOp (E.stabGen j) :=
  ⟨E.conj_inv_of_conj (E.conj_stab j).1, E.conj_inv_of_conj (E.conj_stab j).2⟩

/-- `E.encodeUnitary` maps single-qubit `(X_{r+i}, Z_{r+i})` (`i < C.logicalDim`) to
`(E.logicalX i, E.logicalZ i)`. -/
theorem encodeUnitary_conj_logical (i : Fin C.logicalDim) :
    E.encodeUnitary.val * hermPauliOp (Pi.single ⟨Module.finrank (ZMod 2) C.stab + i.val,
        C.add_lt_of_lt_logicalDim i⟩ 1, 0) * E.encodeUnitary.valᴴ =
      hermPauliOp (E.logicalX i) ∧
    E.encodeUnitary.val * hermPauliOp (0, Pi.single ⟨Module.finrank (ZMod 2) C.stab + i.val,
        C.add_lt_of_lt_logicalDim i⟩ 1) * E.encodeUnitary.valᴴ =
      hermPauliOp (E.logicalZ i) :=
  ⟨E.conj_inv_of_conj (E.conj_logical i).1, E.conj_inv_of_conj (E.conj_logical i).2⟩

/-- Encoding any nonzero state `ψ` fixed by `Z_j` on the first `finrank C.stab` syndrome qubits
produces a state stabilized by all of `C.stab`. -/
theorem encode_stabilizes {ψ : Qubits n} (hψ : ψ ≠ 0)
    (hZ : ∀ j : Fin (Module.finrank (ZMod 2) C.stab),
      hermPauliOp (0, Pi.single ⟨j.val, Nat.lt_of_lt_of_le j.isLt
        (isotropic_finrank_le C.stab C.isotropic)⟩ 1) *ᵥ ψ.ofLp = ψ.ofLp) :
    (∀ j, hermPauliOp (E.stabGen j) *ᵥ (unitaryEquiv E.encodeUnitary ψ).ofLp =
      (unitaryEquiv E.encodeUnitary ψ).ofLp) ∧
    C.stab ≤ stabilizerSubspace (unitaryEquiv E.encodeUnitary ψ) := by
  have hUψ : unitaryEquiv E.encodeUnitary ψ ≠ 0 := by simpa using hψ
  have hU2 : E.encodeUnitary.valᴴ * E.encodeUnitary.val = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp E.encodeUnitary.property
  have hfix (j : Fin (Module.finrank (ZMod 2) C.stab)) :
      hermPauliOp (E.stabGen j) *ᵥ (unitaryEquiv E.encodeUnitary ψ).ofLp =
        (unitaryEquiv E.encodeUnitary ψ).ofLp := by
    rw [← (E.encodeUnitary_conj_stab j).2, unitaryEquiv_apply, Matrix.mulVec_mulVec,
      Matrix.mul_assoc, Matrix.mul_assoc, hU2, Matrix.mul_one, ← Matrix.mulVec_mulVec, hZ j]
  refine ⟨hfix, E.span_stabGen ▸ Submodule.span_le.mpr ?_⟩
  rintro _ ⟨j, rfl⟩
  exact (mem_stabilizerSubspace_iff hUψ _).mpr ⟨false, by simpa using hfix j⟩

end StabilizerCodeCliffordEncoder

private lemma symp_pair_coords_eq_zero {n k : ℕ} {Xvec Zvec : Fin k → PauliVec n}
    (hbp : ∀ i, pauliSymp (Xvec i) (Zvec i) = 1)
    (hbc : ∀ i j, i ≠ j →
      pauliSymp (Xvec i) (Xvec j) = 0 ∧ pauliSymp (Xvec i) (Zvec j) = 0 ∧
        pauliSymp (Zvec i) (Zvec j) = 0)
    {p : PauliVec n} {c : Fin k ⊕ Fin k → ZMod 2}
    (hc : ∑ x, c x • Sum.elim Xvec Zvec x = p)
    (horth : ∀ i, pauliSymp p (Zvec i) = 0 ∧ pauliSymp p (Xvec i) = 0) :
    ∀ x, c x = 0 := by
  rw [Fintype.sum_sum_type] at hc
  simp only [Sum.elim_inl, Sum.elim_inr] at hc
  have hextr (a b : Fin k → ZMod 2) (A B : Fin k → PauliVec n) (i₀ : Fin k) (w : PauliVec n)
      (h1 : pauliSymp (A i₀) w = 1) (h0 : ∀ i, i ≠ i₀ → pauliSymp (A i) w = 0)
      (hB : ∀ i, pauliSymp (B i) w = 0) (hpw : pauliSymp p w = 0)
      (hsum : ∑ i, a i • A i + ∑ i, b i • B i = p) : a i₀ = 0 := by
    simpa [← hsum, pauliSymp_add_left, pauliSymp_sum_smul_eq_single a A i₀ w h1 h0,
      pauliSymp_sum_smul_eq_zero b B w hB] using hpw
  rintro (i₀ | i₀)
  · exact hextr _ _ Xvec Zvec i₀ (Zvec i₀) (hbp i₀) (fun i hi => (hbc i i₀ hi).2.1)
      (fun i => if h : i = i₀ then h ▸ pauliSymp_self _ else (hbc i i₀ h).2.2) (horth i₀).1 hc
  · exact hextr _ _ Zvec Xvec i₀ (Xvec i₀) (by rw [pauliSymp_comm, hbp i₀])
      (fun i hi => by rw [pauliSymp_comm, (hbc i₀ i hi.symm).2.1])
      (fun i => if h : i = i₀ then h ▸ pauliSymp_self _ else (hbc i i₀ h).1)
      (horth i₀).2 ((add_comm _ _).trans hc)

private lemma exists_logical_decomp_of_extension {n : ℕ} (C : StabilizerCode n)
    (stabGen : Fin (Module.finrank (ZMod 2) C.stab) → PauliVec n)
    (hspan : Submodule.span (ZMod 2) (Set.range stabGen) = C.stab)
    (Xvec Zvec : Fin n → PauliVec n)
    (hext : ∀ j : Fin (Module.finrank (ZMod 2) C.stab),
      Zvec ⟨j.val, Nat.lt_of_lt_of_le j.isLt (isotropic_finrank_le C.stab C.isotropic)⟩ = stabGen j)
    (hbp : ∀ m, pauliSymp (Xvec m) (Zvec m) = 1)
    (hbc : ∀ m₁ m₂, m₁ ≠ m₂ →
      pauliSymp (Xvec m₁) (Xvec m₂) = 0 ∧ pauliSymp (Xvec m₁) (Zvec m₂) = 0 ∧
        pauliSymp (Zvec m₁) (Zvec m₂) = 0) :
    let lX : Fin C.logicalDim → PauliVec n :=
      fun i => Xvec ⟨Module.finrank (ZMod 2) C.stab + i.val, C.add_lt_of_lt_logicalDim i⟩
    let lZ : Fin C.logicalDim → PauliVec n :=
      fun i => Zvec ⟨Module.finrank (ZMod 2) C.stab + i.val, C.add_lt_of_lt_logicalDim i⟩
    (∀ i, lX i ∈ C.centralizer ∧ lZ i ∈ C.centralizer) ∧
    C.stab ⊓ Submodule.span (ZMod 2) (Set.range lX ∪ Set.range lZ) = ⊥ ∧
    C.stab ⊔ Submodule.span (ZMod 2) (Set.range lX ∪ Set.range lZ) = C.centralizer := by
  intro lX lZ
  have horth_gen (p : PauliVec n) (hp : ∀ j, pauliSymp p (stabGen j) = 0) : p ∈ C.centralizer :=
    fun _ hq => (hspan ▸ Submodule.span_le (p := LinearMap.ker (pauliSympToDual n p))).mpr
      (Set.range_subset_iff.mpr hp) hq
  have hmemC (i : Fin C.logicalDim) : lX i ∈ C.centralizer ∧ lZ i ∈ C.centralizer :=
    have hne (j : Fin (Module.finrank (ZMod 2) C.stab)) :
        (⟨Module.finrank (ZMod 2) C.stab + i.val, C.add_lt_of_lt_logicalDim i⟩ : Fin n) ≠
          ⟨j.val, Nat.lt_of_lt_of_le j.isLt (isotropic_finrank_le C.stab C.isotropic)⟩ :=
      fun h => (Nat.lt_add_right i.val j.isLt).ne' (congrArg Fin.val h)
    ⟨horth_gen _ fun j => hext j ▸ (hbc _ _ (hne j)).2.1,
      horth_gen _ fun j => hext j ▸ (hbc _ _ (hne j)).2.2⟩
  have hlbc : ∀ i₁ i₂, i₁ ≠ i₂ → pauliSymp (lX i₁) (lX i₂) = 0 ∧
      pauliSymp (lX i₁) (lZ i₂) = 0 ∧ pauliSymp (lZ i₁) (lZ i₂) = 0 := fun i₁ i₂ hne =>
    hbc _ _ fun h => hne (Fin.ext (Nat.add_left_cancel (congrArg Fin.val h)))
  have hrange : Set.range (Sum.elim lX lZ) = Set.range lX ∪ Set.range lZ := Set.ext fun _ => by simp
  rw [← hrange]
  let L := Submodule.span (ZMod 2) (Set.range (Sum.elim lX lZ))
  have hinf : C.stab ⊓ L = ⊥ := (Submodule.eq_bot_iff _).mpr fun p ⟨hpS, hpL⟩ => by
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).mp hpL
    have h0 := symp_pair_coords_eq_zero (fun i => hbp _) hlbc hc fun i =>
      ⟨(pauliSymp_comm p _).trans ((hmemC i).2 p hpS),
        (pauliSymp_comm p _).trans ((hmemC i).1 p hpS)⟩
    simp [← hc, h0]
  have hli : LinearIndependent (ZMod 2) (Sum.elim lX lZ) :=
    Fintype.linearIndependent_iff.mpr fun c hc => symp_pair_coords_eq_zero (fun i => hbp _) hlbc hc
      fun _ => ⟨pauliSymp_zero_left _, pauliSymp_zero_left _⟩
  have hle : C.stab ⊔ L ≤ C.centralizer := sup_le (fun p hp q hq => C.isotropic p hp q hq)
    (Submodule.span_le.mpr (Set.range_subset_iff.mpr (Sum.rec (fun i => (hmemC i).1)
      fun i => (hmemC i).2)))
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq C.stab L
  rw [hinf, finrank_bot, add_zero, finrank_span_eq_card hli, Fintype.card_sum, Fintype.card_fin,
    ← two_mul, ← C.finrank_centralizer_eq] at hsup
  exact ⟨hmemC, hinf, Submodule.eq_of_le_of_finrank_eq hle hsup⟩

/-- **Explicit Clifford Encoder for Any `StabilizerCode`:**
Every `n`-qubit stabilizer code `C` admits a `StabilizerCodeCliffordEncoder C`, built via
`exists_symplectic_basis_extension` and `exists_clifford_hyperbolic_XZ`. -/
theorem exists_stabilizerCode_cliffordEncoder {n : ℕ} (C : StabilizerCode n) :
    Nonempty (StabilizerCodeCliffordEncoder C) := by
  let b := Module.finBasis (ZMod 2) C.stab
  let stabGen : Fin (Module.finrank (ZMod 2) C.stab) → PauliVec n := fun j => (b j).val
  have hspan : Submodule.span (ZMod 2) (Set.range stabGen) = C.stab := by
    have htop := congrArg (Submodule.map C.stab.subtype) b.span_eq
    rwa [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, ← Set.range_comp] at htop
  obtain ⟨destabGen, hpair_ds, hcomm_ds⟩ := exists_destabilizers_of_basis C.stab C.isotropic b
  obtain ⟨_, Xvec, Zvec, hext, hbp, hbc⟩ :=
    exists_symplectic_basis_extension destabGen stabGen hpair_ds fun i j hij =>
      ⟨(hcomm_ds i j hij).1, (hcomm_ds i j hij).2,
        C.isotropic _ (b i).property _ (b j).property⟩
  obtain ⟨hmemC, hinf, hsup⟩ :=
    exists_logical_decomp_of_extension C stabGen hspan Xvec Zvec (fun j => (hext j).2) hbp hbc
  obtain ⟨_, U, hU, hact⟩ := exists_clifford_hyperbolic_XZ Xvec Zvec hbp hbc
  exact ⟨{
    stabGen, destabGen, unitary := U, isClifford := hU, span_stabGen := hspan,
    linearIndep_stabGen := b.linearIndependent.map' C.stab.subtype (Submodule.ker_subtype C.stab),
    logicalX := fun i =>
      Xvec ⟨Module.finrank (ZMod 2) C.stab + i.val, C.add_lt_of_lt_logicalDim i⟩,
    logicalZ := fun i =>
      Zvec ⟨Module.finrank (ZMod 2) C.stab + i.val, C.add_lt_of_lt_logicalDim i⟩,
    logicalX_mem_centralizer := fun i => (hmemC i).1,
    logicalZ_mem_centralizer := fun i => (hmemC i).2,
    span_logical_sup_stab := hsup, stab_inf_span_logical := hinf,
    destab_stab_symp := hpair_ds, logical_symp := fun i => hbp _,
    conj_stab := fun j => by
      simpa [(hext j).1, (hext j).2] using
        hact ⟨j.val, Nat.lt_of_lt_of_le j.isLt (isotropic_finrank_le C.stab C.isotropic)⟩,
    conj_logical := fun i => hact ⟨Module.finrank (ZMod 2) C.stab + i.val,
      C.add_lt_of_lt_logicalDim i⟩ }⟩

/-! ### 4. Clifford transitivity on n-qubit pure stabilizer states -/

private lemma unit_eq_smul_ket_zero_of_stabilized {n : ℕ} {ψ : Qubits n} (hψ : ‖ψ‖ = 1)
    (hZ : ∀ j : Fin n, pauliZPow (Pi.single j true) *ᵥ ψ.ofLp = ψ.ofLp) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ψ = c • ket (fun _ => false) := by
  have hzero : ∀ x : Fin n → Bool, x ≠ (fun _ => false) → ψ.ofLp x = 0 := fun x hx => by
    obtain ⟨j, hj⟩ : ∃ j : Fin n, x j = true := by
      by_contra hall
      exact hx (funext fun j => Bool.eq_false_iff.mpr (not_exists.mp hall j))
    have hxj := congrFun (hZ j) x
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single_of_mem x (Finset.mem_univ x)
      fun w _ hw => by simp [pauliZPow_apply, hw.symm]] at hxj
    simp only [pauliZPow_apply, ↓reduceIte, single_dotProduct, Bool.mul_eq_and, Bool.true_and, hj,
      signVal_true, Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul] at hxj
    exact (mul_eq_zero.mp (by linear_combination -hxj : (2 : ℂ) * ψ.ofLp x = 0)).resolve_left
      (by norm_num)
  have hvec : ψ = (ψ.ofLp (fun _ => false)) • ket (fun _ => false) := by
    ext x
    by_cases hx : x = (fun _ => false) <;> simp [hx, ket_apply, hzero]
  exact ⟨ψ.ofLp (fun _ => false),
    by simpa [hψ, norm_smul, norm_ket, eq_comm] using congrArg norm hvec, hvec⟩

/-- **Clifford Reduction to `|0^n⟩`:**
Every `n`-qubit stabilizer state `stabilizerVec L` (`L : UnitStabilizerLabel n`) is mapped to
`c • ket (fun _ => false)` (`‖c‖ = 1`) by a Clifford unitary `U`, and `U * P_L * Uᴴ = |0^n⟩⟨0^n|`.
-/
theorem exists_clifford_stabilizerVec_to_ket_zero {n : ℕ} (L : UnitStabilizerLabel n) :
    ∃ U : unitaryGroup (Fin n → Bool) ℂ, IsCliffordUnitary U ∧
      (∃ c : ℂ, ‖c‖ = 1 ∧ unitaryEquiv U (stabilizerVec L) = c • ket (fun _ => false)) ∧
      U.val * stabilizerProjector L * U.valᴴ = pureState (ket (fun _ => false)) := by
  let S := L.lagrangian.carrier
  let b := Module.finBasisOfFinrankEq (ZMod 2) S L.lagrangian.isLagrangian.2
  let s : Fin n → PauliVec n := fun j => (b j).val
  obtain ⟨d, hpair, hcomm⟩ := exists_destabilizers_of_basis S L.lagrangian.isLagrangian.1 b
  obtain ⟨_, U₀, hU₀, hact⟩ := exists_clifford_hyperbolic_XZ d s hpair fun i j hij =>
    ⟨(hcomm i j hij).1, (hcomm i j hij).2,
      L.lagrangian.isLagrangian.1 (b i).property (b j).val (b j).property⟩
  let a : Fin n → Bool := fun j => L.sign.bit (b j)
  let U : unitaryGroup (Fin n → Bool) ℂ := pauliXUnitary a * U₀
  have hU2 : U.valᴴ * U.val = 1 := Matrix.mem_unitaryGroup_iff'.mp U.property
  have hZ (j : Fin n) : pauliZPow (Pi.single j true) *ᵥ (unitaryEquiv U (stabilizerVec L)).ofLp =
      (unitaryEquiv U (stabilizerVec L)).ofLp := by
    have hconj0 : U₀.val * hermPauliOp (s j) * U₀.valᴴ = pauliZPow (Pi.single j true) := by
      have hj := (hact j).2
      rwa [← bitEquiv_symm_true, ← toZModSpace_single, hermPauliOp_of_Z] at hj
    have hconj : U.val * hermPauliOp (s j) * U.valᴴ =
        (signVal (a j) : ℂ) • pauliZPow (Pi.single j true) := by
      change (pauliXPow a * U₀.val) * hermPauliOp (s j) * (pauliXPow a * U₀.val)ᴴ = _
      rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc U₀.val,
        ← Matrix.mul_assoc (U₀.val * _), hconj0, (pauliXPow_isHermitian a).eq,
        pauliZPow_mul_pauliXPow, dotProduct_comm a (Pi.single j true), single_dotProduct,
        Bool.mul_eq_and, Bool.true_and, Matrix.mul_smul, ← Matrix.mul_assoc, pauliXPow_mul_self,
        Matrix.one_mul]
    have hsq : (signVal (a j) : ℂ) * signVal (a j) = 1 := by exact_mod_cast signVal_mul_self (a j)
    have hmul :=
      congrArg (fun M => (signVal (a j) : ℂ) • (M *ᵥ (unitaryEquiv U (stabilizerVec L)).ofLp)) hconj
    rw [Matrix.smul_mulVec, smul_smul, hsq, one_smul, unitaryEquiv_apply, Matrix.mulVec_mulVec,
      Matrix.mul_assoc, Matrix.mul_assoc, hU2, Matrix.mul_one, ← Matrix.mulVec_mulVec,
      hermPauliOp_mulVec_stabilizerVec L (b j).property, Matrix.mulVec_smul, smul_smul] at hmul
    simpa [a, hsq] using hmul.symm
  obtain ⟨c, hc, hvec⟩ := unit_eq_smul_ket_zero_of_stabilized
    (by rw [(unitaryEquiv U).norm_map, norm_stabilizerVec]) hZ
  refine ⟨U, isCliffordUnitary_mul (isCliffordUnitary_pauliXUnitary a) hU₀, ⟨c, hc, hvec⟩, ?_⟩
  rw [← pureState_stabilizerVec, unitary_conj_pureState, hvec, pureState_smul_of_norm_eq_one c hc]

/-- **Clifford Transitivity on `n`-Qubit Pure Stabilizer States:**
For any two `n`-qubit stabilizer state labels `L₁, L₂ : UnitStabilizerLabel n`, there exists a
Clifford unitary `U` mapping `stabilizerVec L₁` to `stabilizerVec L₂` up to global phase and
conjugating `stabilizerProjector L₁` to `stabilizerProjector L₂`. -/
theorem clifford_transitive_stabilizerVec {n : ℕ} (L₁ L₂ : UnitStabilizerLabel n) :
    ∃ U : unitaryGroup (Fin n → Bool) ℂ, IsCliffordUnitary U ∧
      (∃ c : ℂ, ‖c‖ = 1 ∧ unitaryEquiv U (stabilizerVec L₁) = c • stabilizerVec L₂) ∧
      U.val * stabilizerProjector L₁ * U.valᴴ = stabilizerProjector L₂ := by
  obtain ⟨U₁, hU₁, ⟨c₁, hc₁, hvec₁⟩, _⟩ := exists_clifford_stabilizerVec_to_ket_zero L₁
  obtain ⟨U₂, hU₂, ⟨c₂, hc₂, hvec₂⟩, _⟩ := exists_clifford_stabilizerVec_to_ket_zero L₂
  let U : unitaryGroup (Fin n → Bool) ℂ := star U₂ * U₁
  have hc₂_ne : c₂ ≠ 0 := norm_ne_zero_iff.mp (hc₂ ▸ one_ne_zero)
  have hket' : unitaryEquiv (star U₂) (ket (fun _ => false)) = c₂⁻¹ • stabilizerVec L₂ := by
    have h := congrArg (c₂⁻¹ • unitaryEquiv (star U₂) ·) hvec₂
    simpa [← unitaryEquiv_mul, smul_smul, inv_mul_cancel₀ hc₂_ne] using h.symm
  have hvec : unitaryEquiv U (stabilizerVec L₁) = (c₁ * c₂⁻¹) • stabilizerVec L₂ := by
    simp [U, unitaryEquiv_mul, hvec₁, hket', smul_smul]
  have hc_norm : ‖c₁ * c₂⁻¹‖ = 1 := by simp [hc₁, hc₂]
  refine ⟨U, isCliffordUnitary_mul (isCliffordUnitary_star hU₂) hU₁,
    ⟨c₁ * c₂⁻¹, hc_norm, hvec⟩, ?_⟩
  rw [← pureState_stabilizerVec L₁, ← pureState_stabilizerVec L₂, unitary_conj_pureState, hvec,
    pureState_smul_of_norm_eq_one _ hc_norm]

/-- The computational basis state `|0^n⟩` is realized by an explicit `UnitStabilizerLabel n`. -/
theorem exists_unitStabilizerLabel_ket_zero (n : ℕ) :
    ∃ L₀ : UnitStabilizerLabel n, stabilizerProjector L₀ = pureState (ket (fun _ => false)) := by
  let S₀ : Submodule (ZMod 2) (PauliVec n) :=
    LinearMap.range (LinearMap.inr (ZMod 2) (Fin n → ZMod 2) (Fin n → ZMod 2))
  have hZ (z : Fin n → ZMod 2) :
      hermPauliOp (0, z) = pauliZPow ((toZModSpace (Fin n)).symm z) := by
    simpa only [LinearEquiv.apply_symm_apply] using hermPauliOp_of_Z ((toZModSpace (Fin n)).symm z)
  have hphase (p q : S₀) : pauliMulPhase p.val q.val = 1 := by
    obtain ⟨z₁, hz₁⟩ := p.property
    obtain ⟨z₂, hz₂⟩ := q.property
    exact smul_hermPauliOp_inj <| by
      rw [← hermPauliOp_mul, one_smul, ← hz₁, ← hz₂]
      dsimp only [LinearMap.inr_apply]
      rw [Prod.mk_add_mk, add_zero, hZ, hZ, hZ, pauliZPow_mul, map_add]
  let L₀ : UnitStabilizerLabel n :=
    { lagrangian := ⟨S₀,
        fun _ ⟨_, hp⟩ _ ⟨_, hq⟩ => by simp [pauliSymp, ← hp, ← hq],
        by rw [LinearMap.finrank_range_of_inj (fun _ _ h => congrArg Prod.snd h),
             Module.finrank_pi, Fintype.card_fin]⟩
      sign := { bit := fun _ => false, mul_compat := fun p q => by simp [signVal_false, hphase] } }
  have hstab (j : Fin n) : pauliZPow (Pi.single j true) *ᵥ (stabilizerVec L₀).ofLp =
      (stabilizerVec L₀).ofLp := by
    have h := hermPauliOp_mulVec_stabilizerVec L₀ (⟨Pi.single j 1, rfl⟩ : (0, Pi.single j 1) ∈ S₀)
    rw [← bitEquiv_symm_true, ← toZModSpace_single, hermPauliOp_of_Z] at h
    simpa [L₀, signVal_false] using h
  obtain ⟨c, hc, hvec⟩ := unit_eq_smul_ket_zero_of_stabilized (norm_stabilizerVec L₀) hstab
  exact ⟨L₀, by rw [← pureState_stabilizerVec, hvec, pureState_smul_of_norm_eq_one c hc]⟩

end Cslib.Quantum
