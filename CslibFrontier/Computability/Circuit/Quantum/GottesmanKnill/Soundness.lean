/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Computability.Circuit.Quantum.Parallel
public import CslibFrontier.Computability.Circuit.Quantum.PhaseGates
public import CslibFrontier.Computability.Circuit.Quantum.GottesmanKnill.Tableau
public import CslibFrontier.Foundations.Quantum.Clifford
public import CslibFrontier.Foundations.Quantum.PauliGroup
import CslibFrontier.Computability.Circuit.Quantum.GateMatrix
import CslibFrontier.Tactic.SumRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Soundness of stabilizer tableau simulation on canonical quantum circuits

This module connects the binary stabilizer–destabilizer tableau algebra of
`CslibFrontier/Computability/Circuit/Quantum/GottesmanKnill/Tableau.lean` to the canonical
quantum circuit model `Cslib.Quantum.Circuit` and `Cslib.Quantum.PauliGroup`, establishing unitary
Heisenberg soundness for exact CHP stabilizer–destabilizer tableau simulation (the unitary part of
the algebraic/simulation half of Gottesman–Knill, [Gottesman1998]; [AaronsonGottesman2004]).

Using the canonical Clifford register gates (`Gate.hadamard`, `Gate.phaseS`, `Gate.cnot`,
`Gate.not`, `Gate.pauliY`, `Gate.pauliZ`, `Gate.cz`, `Gate.swap`) and wire embeddings (`wire1`,
`wire2`), we define the canonical `cliffordGateSet` and prove exact lossless compilation between
`List (CliffordOp n)` and Clifford circuits.

We embed both `PauliGroup (Fin n)` and `PauliRow n` into `Matrix (Fin n → Bool) (Fin n → Bool) ℂ`,
proving the exact `i`-phase relation `PauliRow.toMatrix_eq_smul_pauliGroupMatrix`, exact `rowsum`
multiplication and commutation/anticommutation relations, Heisenberg-picture conjugation soundness
`U * p.toMatrix * star U = (applyOpRow op p).toMatrix` for all 8 Clifford generators, and
structural stabilizer induction over canonical `Circuit n`.

## Main definitions

* `Cslib.Quantum.GottesmanKnill.cliffordGateSet`,
  `Cslib.Quantum.GottesmanKnill.CliffordOp.toPlacedGate`,
  `Cslib.Quantum.GottesmanKnill.opsToCircuit`: Clifford gate set and lossless circuit compiler.
* `Cslib.Quantum.GottesmanKnill.singlePauli`, `Cslib.Quantum.GottesmanKnill.pauliGroupMatrix`,
  `Cslib.Quantum.GottesmanKnill.PauliRow.toMatrix`: exact unitary matrix embeddings of
  `PauliGroup` and `PauliRow`.
* `Cslib.Quantum.GottesmanKnill.Stabilizes`, `Cslib.Quantum.GottesmanKnill.TableauStabilizes`:
  stabilizer relations on `Cslib.Quantum.Qubits n`.

## Main results

* `Cslib.Quantum.GottesmanKnill.opsToCircuit_isOver_cliffordGateSet`,
  `Cslib.Quantum.GottesmanKnill.exists_ops_of_isOver_cliffordGateSet`: exact correspondence
  between `List (CliffordOp n)` and `Circuit.IsOver cliffordGateSet`.
* `Cslib.Quantum.GottesmanKnill.pauliGroupMatrix_mul`,
  `Cslib.Quantum.GottesmanKnill.PauliRow.toMatrix_eq_smul_pauliGroupMatrix`,
  `Cslib.Quantum.GottesmanKnill.PauliRow.toMatrix_rowsum_of_commute`,
  `Cslib.Quantum.GottesmanKnill.PauliRow.toMatrix_comm_sign`: matrix faithfulness of `PauliGroup`
  and `PauliRow`.
* `Cslib.Quantum.GottesmanKnill.conj_toMatrix_eq_applyOpRow`,
  `Cslib.Quantum.GottesmanKnill.conj_toMatrix_opsToCircuit`: exact Heisenberg-picture conjugation
  soundness for all 8 Clifford generators and circuits.
* `Cslib.Quantum.GottesmanKnill.stabilizes_deterministicAcc`,
  `Cslib.Quantum.GottesmanKnill.tableauStabilizes_applyOps`,
  `Cslib.Quantum.GottesmanKnill.clifford_circuit_tableau_soundness`: structural stabilizer
  soundness on canonical `Cslib.Quantum.Circuit`.

## References

* [D. Gottesman, *The Heisenberg Representation of Quantum Computers*][Gottesman1998]
* [S. Aaronson and D. Gottesman, *Improved Simulation of Stabilizer Circuits*,
  Phys. Rev. A 70, 052328 (2004)][AaronsonGottesman2004]
-/

public section

open Matrix
open scoped Kronecker

namespace Cslib.Quantum.GottesmanKnill

variable {n : ℕ}

/-! ### Canonical Clifford gate set and lossless circuit compiler -/

/-- The canonical 8-gate Clifford basis `{H, S, CNOT, X, Y, Z, CZ, SWAP}`. -/
@[expose] noncomputable def cliffordGateSet : Set (Σ k, Gate k) :=
  {⟨1, Gate.hadamard⟩, ⟨1, Gate.phaseS⟩, ⟨2, Gate.cnot⟩, ⟨1, Gate.not⟩,
   ⟨1, Gate.pauliY⟩, ⟨1, Gate.pauliZ⟩, ⟨2, Gate.cz⟩, ⟨2, Gate.swap⟩}

private theorem wire1_eq (w : Fin 1 ↪ Fin n) : wire1 (w 0) = w :=
  Function.Embedding.ext fun i => by rw [Fin.eq_zero i]; rfl

private theorem wire2_ne (w : Fin 2 ↪ Fin n) : w 0 ≠ w 1 :=
  fun h => absurd (w.injective h) (by decide)

private theorem wire2_eq (w : Fin 2 ↪ Fin n) (hab : w 0 ≠ w 1) :
    wire2 (w 0) (w 1) hab = w :=
  Function.Embedding.ext fun i => by
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      rw [Fin.eq_zero i]
      rfl

/-- Compile an elementary `CliffordOp n` into a canonical `Cslib.Quantum.PlacedGate n`. -/
@[expose] noncomputable def CliffordOp.toPlacedGate : CliffordOp n → PlacedGate n
  | .h a => ⟨1, Gate.hadamard, wire1 a⟩
  | .s a => ⟨1, Gate.phaseS, wire1 a⟩
  | .cnot a b hab => ⟨2, Gate.cnot, wire2 a b hab⟩
  | .x a => ⟨1, Gate.not, wire1 a⟩
  | .y a => ⟨1, Gate.pauliY, wire1 a⟩
  | .z a => ⟨1, Gate.pauliZ, wire1 a⟩
  | .cz a b hab => ⟨2, Gate.cz, wire2 a b hab⟩
  | .swap a b hab => ⟨2, Gate.swap, wire2 a b hab⟩

/-- Compile a list of elementary Clifford operations into a canonical `Cslib.Quantum.Circuit n`. -/
noncomputable def opsToCircuit (ops : List (CliffordOp n)) : Circuit n :=
  ops.map CliffordOp.toPlacedGate

@[simp] theorem opsToCircuit_nil : opsToCircuit ([] : List (CliffordOp n)) = [] := by rfl

@[simp] theorem opsToCircuit_cons (op : CliffordOp n) (ops : List (CliffordOp n)) :
    opsToCircuit (op :: ops) = op.toPlacedGate :: opsToCircuit ops := by rfl

theorem opsToCircuit_append (ops₁ ops₂ : List (CliffordOp n)) :
    opsToCircuit (ops₁ ++ ops₂) = opsToCircuit ops₁ ++ opsToCircuit ops₂ := by
  exact List.map_append

@[simp] theorem opsToCircuit_length (ops : List (CliffordOp n)) :
    (opsToCircuit ops).length = ops.length :=
  List.length_map _

theorem CliffordOp.toPlacedGate_mem_cliffordGateSet (op : CliffordOp n) :
    ⟨op.toPlacedGate.arity, op.toPlacedGate.gate⟩ ∈ cliffordGateSet := by
  cases op <;>
    simp only [toPlacedGate, cliffordGateSet, Set.mem_insert_iff, Set.mem_singleton_iff,
      true_or, or_true]

theorem opsToCircuit_isOver_cliffordGateSet (ops : List (CliffordOp n)) :
    (opsToCircuit ops).IsOver cliffordGateSet := by
  intro g hg
  obtain ⟨op, _, rfl⟩ := List.mem_map.mp hg
  exact op.toPlacedGate_mem_cliffordGateSet

private theorem exists_op_of_mem_cliffordGateSet (g : PlacedGate n)
    (hg : ⟨g.arity, g.gate⟩ ∈ cliffordGateSet) :
    ∃ op : CliffordOp n, op.toPlacedGate = g := by
  rcases g with ⟨arity, gate, wires⟩
  simp only [cliffordGateSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  rcases hg with h | h | h | h | h | h | h | h <;> cases h
  · exact ⟨.h (wires 0), by simp [CliffordOp.toPlacedGate, wire1_eq]⟩
  · exact ⟨.s (wires 0), by simp [CliffordOp.toPlacedGate, wire1_eq]⟩
  · exact ⟨.cnot (wires 0) (wires 1) (wire2_ne wires), by simp [CliffordOp.toPlacedGate, wire2_eq]⟩
  · exact ⟨.x (wires 0), by simp [CliffordOp.toPlacedGate, wire1_eq]⟩
  · exact ⟨.y (wires 0), by simp [CliffordOp.toPlacedGate, wire1_eq]⟩
  · exact ⟨.z (wires 0), by simp [CliffordOp.toPlacedGate, wire1_eq]⟩
  · exact ⟨.cz (wires 0) (wires 1) (wire2_ne wires), by simp [CliffordOp.toPlacedGate, wire2_eq]⟩
  · exact ⟨.swap (wires 0) (wires 1) (wire2_ne wires), by simp [CliffordOp.toPlacedGate, wire2_eq]⟩

/-- Every canonical circuit over `cliffordGateSet` compiles losslessly from a list of
`CliffordOp n` of the exact same length. -/
theorem exists_ops_of_isOver_cliffordGateSet {C : Circuit n}
    (hC : C.IsOver cliffordGateSet) :
    ∃ ops : List (CliffordOp n), ops.length = C.length ∧ opsToCircuit ops = C := by
  induction C with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons g C ih =>
    obtain ⟨op, hop⟩ := exists_op_of_mem_cliffordGateSet g (hC g (List.mem_cons_self ..))
    obtain ⟨ops, hlen, hcirc⟩ := ih fun g' hg' => hC g' (List.mem_cons_of_mem g hg')
    exact ⟨op :: ops, by simp [hlen], by simp [hop, hcirc]⟩

/-! ### Exact `PauliGroup` and `PauliRow` unitary matrix embeddings -/

/-- Single-qubit Hermitian Pauli matrix indexed by `(x, z)` in the `Y = i X Z` convention. -/
@[expose] noncomputable def singlePauli (x z : Bool) : Matrix Bool Bool ℂ :=
  match x, z with
  | false, false => 1
  | true, false => pauliX
  | false, true => pauliZ
  | true, true => Cslib.Quantum.pauliY

private def pauliPhase (x z w : Bool) : ZMod 4 :=
  (if x && z then 1 else 0) + (if z && w then 2 else 0)

private theorem iPow_add (a b : ZMod 4) :
    Complex.I ^ (a + b).val = Complex.I ^ a.val * Complex.I ^ b.val := by
  rw [ZMod.val_add, ← pow_add]
  have h4 : (Complex.I : ℂ) ^ 4 = 1 := by norm_num
  conv_rhs => rw [← Nat.div_add_mod (a.val + b.val) 4, pow_add, pow_mul, h4, one_pow, one_mul]

private theorem iPow_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 4) :
    Complex.I ^ (∑ i ∈ s, f i).val = ∏ i ∈ s, Complex.I ^ (f i).val := by
  induction s using Finset.cons_induction_on with
  | empty => simp
  | cons a s ha ih => rw [Finset.sum_cons, Finset.prod_cons, iPow_add, ih]

private theorem iPow_boolToZMod4 (b : Bool) :
    Complex.I ^ (if b then (2 : ZMod 4) else 0).val = if b then -1 else 1 := by
  cases b <;> simp [show (2 : ZMod 4).val = 2 from rfl]

private theorem sign_xor (a b : Bool) :
    (if a ^^ b then (-1 : ℂ) else 1) =
      (if a then (-1 : ℂ) else 1) * (if b then (-1 : ℂ) else 1) := by
  cases a <;> cases b <;> simp

private theorem sign_sq (b : Bool) :
    (if b then (-1 : ℂ) else 1) * (if b then (-1 : ℂ) else 1) = 1 := by
  cases b <;> simp

private theorem sign_sum {ι : Type*} (s : Finset ι) (f : ι → Bool) :
    (if (∑ i ∈ s, f i) then (-1 : ℂ) else 1) =
      ∏ i ∈ s, (if f i then (-1 : ℂ) else 1) := by
  induction s using Finset.cons_induction_on with
  | empty => simp [show (0 : Bool) = false from rfl]
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.prod_cons, ← ih]
    exact sign_xor ..

private theorem singlePauli_eq_ite (x z y w : Bool) :
    singlePauli x z y w = if y = (w ^^ x) then Complex.I ^ (pauliPhase x z w).val else 0 := by
  cases x <;> cases z <;> cases y <;> cases w <;>
    simp [singlePauli, pauliPhase, pow_succ, show (1 : ZMod 4).val = 1 from rfl,
      show (2 : ZMod 4).val = 2 from rfl, show (1 + 2 : ZMod 4).val = 3 from rfl]

private theorem singlePauli_isHermitian (x z : Bool) : (singlePauli x z).IsHermitian := by
  cases x <;> cases z <;>
    simp [singlePauli, Matrix.isHermitian_one, pauliX_isHermitian, pauliY_isHermitian,
      pauliZ_isHermitian]

private theorem singlePauli_mul_self (x z : Bool) : singlePauli x z * singlePauli x z = 1 := by
  cases x <;> cases z <;>
    simp [singlePauli, pauliX_mul_self, pauliY_mul_self, pauliZ_mul_self]

private theorem pauliPhase_mul (x₁ z₁ x₂ z₂ w : Bool) :
    pauliPhase x₁ z₁ (w ^^ x₂) + pauliPhase x₂ z₂ w =
      phaseG x₁ z₁ x₂ z₂ + pauliPhase (x₁ ^^ x₂) (z₁ ^^ z₂) w := by
  revert x₁ z₁ x₂ z₂ w; decide

private theorem singlePauli_mul_eq (x₁ z₁ x₂ z₂ : Bool) :
    singlePauli x₁ z₁ * singlePauli x₂ z₂ =
      (Complex.I ^ (phaseG x₁ z₁ x₂ z₂).val) • singlePauli (x₁ ^^ x₂) (z₁ ^^ z₂) := by
  ext y w
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.sum_eq_single (w ^^ x₂)
      (fun b _ hb => by simp [singlePauli_eq_ite, hb])
      (fun hm => absurd (Finset.mem_univ _) hm)]
  have hxor : ((w ^^ x₂) ^^ x₁) = (w ^^ (x₁ ^^ x₂)) := by cases w <;> cases x₁ <;> cases x₂ <;> rfl
  by_cases hy : y = (w ^^ (x₁ ^^ x₂)) <;>
    simp [singlePauli_eq_ite, hxor, hy, ← iPow_add, pauliPhase_mul]

private theorem smul_tensorMatrix_mul (c₁ c₂ : ℂ) (A B : Fin n → Matrix Bool Bool ℂ)
    {M N : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hM : ∀ y x, M y x = c₁ * ∏ j : Fin n, A j (y j) (x j))
    (hN : ∀ y x, N y x = c₂ * ∏ j : Fin n, B j (y j) (x j))
    (y x : Fin n → Bool) :
    (M * N) y x = c₁ * c₂ * ∏ j : Fin n, (A j * B j) (y j) (x j) := by
  rw [Matrix.mul_apply,
    show (∑ z : Fin n → Bool, M y z * N z x) =
      c₁ * c₂ * ∑ z : Fin n → Bool, ∏ j : Fin n, A j (y j) (z j) * B j (z j) (x j) by
      sum_ring [hM, hN, Finset.prod_mul_distrib]]
  congr 1
  simp only [Matrix.mul_apply, Fintype.prod_sum]

private theorem prod_one_apply (y x : Fin n → Bool) :
    (∏ j : Fin n, (1 : Matrix Bool Bool ℂ) (y j) (x j)) =
      (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) y x := by
  by_cases hyx : y = x
  · subst hyx
    simp
  · obtain ⟨j, hj⟩ := Function.ne_iff.mp hyx
    rw [Matrix.one_apply_ne hyx]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (Matrix.one_apply_ne hj)

private noncomputable def singleXZ (x z : Bool) : Matrix Bool Bool ℂ :=
  (if x then pauliX else 1) * (if z then pauliZ else 1)

private theorem singleXZ_mul_eq (x₁ z₁ x₂ z₂ : Bool) :
    singleXZ x₁ z₁ * singleXZ x₂ z₂ =
      (if z₁ && x₂ then (-1 : ℂ) else 1) • singleXZ (x₁ ^^ x₂) (z₁ ^^ z₂) := by
  cases x₁ <;> cases z₁ <;> cases x₂ <;> cases z₂ <;>
    simp only [singleXZ, Bool.and_false, Bool.and_true, Bool.false_xor, Bool.true_xor,
      Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_true, ite_false, Matrix.one_mul,
      Matrix.mul_one, one_smul, neg_smul, pauliX_mul_self, pauliZ_mul_self, Matrix.mul_assoc]
  · exact pauliZ_mul_pauliX
  · rw [← Matrix.mul_assoc pauliZ, pauliZ_mul_pauliX, Matrix.neg_mul, Matrix.mul_assoc,
      pauliZ_mul_self, Matrix.mul_one]
  · rw [← Matrix.mul_assoc pauliX, pauliX_mul_self, Matrix.one_mul]
  · rw [pauliZ_mul_pauliX, Matrix.mul_neg, ← Matrix.mul_assoc, pauliX_mul_self, Matrix.one_mul]
  · rw [← Matrix.mul_assoc pauliZ, pauliZ_mul_pauliX, Matrix.neg_mul, Matrix.mul_neg,
      Matrix.mul_assoc pauliX, pauliZ_mul_self, Matrix.mul_one, pauliX_mul_self]

private theorem singleXZ_mul_star (x z : Bool) :
    singleXZ x z * star (singleXZ x z) = 1 := by
  ext y w
  cases x <;> cases z <;> cases y <;> cases w <;>
    simp [singleXZ, Matrix.mul_apply]

private theorem singlePauli_eq_smul_singleXZ (x z : Bool) :
    singlePauli x z = (if x && z then Complex.I else 1) • singleXZ x z := by
  ext y w
  cases x <;> cases z <;> cases y <;> cases w <;>
    simp [singlePauli, singleXZ, Matrix.mul_apply]

/-- Exact unitary matrix representation of `PauliGroup (Fin n)`:
`(s, x, z) ↦ (-1)^s ⊗_j X_j^{x_j} Z_j^{z_j}`. -/
@[expose] noncomputable def pauliGroupMatrix (p : PauliGroup (Fin n)) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  fun y x =>
    (if p.sign then (-1 : ℂ) else 1) *
      ∏ j : Fin n, ((if p.x j then pauliX else 1) * (if p.z j then pauliZ else 1)) (y j) (x j)

@[simp] theorem pauliGroupMatrix_apply (p : PauliGroup (Fin n)) (y x : Fin n → Bool) :
    pauliGroupMatrix p y x =
      (if p.sign then (-1 : ℂ) else 1) *
        ∏ j : Fin n, ((if p.x j then pauliX else 1) * (if p.z j then pauliZ else 1)) (y j) (x j) :=
  rfl

private theorem pauliGroupMatrix_apply_eq (p : PauliGroup (Fin n)) (y x : Fin n → Bool) :
    pauliGroupMatrix p y x =
      (if p.sign then (-1 : ℂ) else 1) * ∏ j : Fin n, singleXZ (p.x j) (p.z j) (y j) (x j) :=
  rfl

theorem pauliGroupMatrix_one : pauliGroupMatrix (1 : PauliGroup (Fin n)) = 1 := by
  ext y x
  simpa [pauliGroupMatrix_apply_eq, singleXZ, show (0 : Bool) = false from rfl] using
    prod_one_apply y x

theorem pauliGroupMatrix_mul (p q : PauliGroup (Fin n)) :
    pauliGroupMatrix (p * q) = pauliGroupMatrix p * pauliGroupMatrix q := by
  ext y x
  rw [smul_tensorMatrix_mul _ _ (fun j => singleXZ (p.x j) (p.z j))
    (fun j => singleXZ (q.x j) (q.z j)) (pauliGroupMatrix_apply_eq p)
    (pauliGroupMatrix_apply_eq q)]
  simp only [singleXZ_mul_eq, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
    pauliGroupMatrix_apply_eq, PauliGroup.mul_sign, PauliGroup.mul_x, PauliGroup.mul_z]
  rw [show (∏ j : Fin n, if p.z j && q.x j then (-1 : ℂ) else 1) =
    if p.z ⬝ᵥ q.x then (-1 : ℂ) else 1 from (sign_sum Finset.univ (fun j => p.z j * q.x j)).symm]
  change (if p.sign ^^ q.sign ^^ (p.z ⬝ᵥ q.x) then (-1 : ℂ) else 1) *
    ∏ j, singleXZ (p.x j ^^ q.x j) (p.z j ^^ q.z j) (y j) (x j) = _
  rw [sign_xor, sign_xor]
  ring

theorem pauliGroupMatrix_mem_unitaryGroup (p : PauliGroup (Fin n)) :
    pauliGroupMatrix p ∈ unitaryGroup (Fin n → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext y x
  rw [smul_tensorMatrix_mul (if p.sign then (-1 : ℂ) else 1) (if p.sign then (-1 : ℂ) else 1)
    (fun j => singleXZ (p.x j) (p.z j)) (fun j => star (singleXZ (p.x j) (p.z j)))
    (pauliGroupMatrix_apply_eq p)
    (fun z w => by
      simp only [Matrix.star_apply, pauliGroupMatrix_apply_eq, star_mul', star_prod]
      cases p.sign <;> simp),
    sign_sq, one_mul]
  simpa only [singleXZ_mul_star] using prod_one_apply y x

namespace PauliRow

/-- Exact Hermitian unitary matrix representation of a `PauliRow n`:
`(x, z, r) ↦ (-1)^r ⊗_j i^{x_j z_j} X_j^{x_j} Z_j^{z_j}`. -/
@[expose] noncomputable def toMatrix (p : PauliRow n) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  fun y x =>
    (if p.r then (-1 : ℂ) else 1) * ∏ j : Fin n, singlePauli (p.x j) (p.z j) (y j) (x j)

/-- Underlying `PauliGroup (Fin n)` element `(p.r, p.x, p.z)` of a `PauliRow n`. -/
@[expose] def toPauliGroup (p : PauliRow n) : PauliGroup (Fin n) := ⟨p.r, p.x, p.z⟩

/-- Exact phase link between `PauliRow.toMatrix` (Hermitian `Y = i X Z` convention) and
`pauliGroupMatrix` (`X^a Z^b` convention). -/
theorem toMatrix_eq_smul_pauliGroupMatrix (p : PauliRow n) :
    p.toMatrix =
      (Complex.I ^ (Finset.univ.filter (fun j => p.x j && p.z j)).card) •
        pauliGroupMatrix p.toPauliGroup := by
  ext y x
  simp only [toMatrix, Matrix.smul_apply, smul_eq_mul, pauliGroupMatrix_apply_eq, toPauliGroup,
    singlePauli_eq_smul_singleXZ, Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_const]
  ring

@[simp] theorem toMatrix_id : (PauliRow.id (n := n)).toMatrix = 1 := by
  ext y x
  simpa [toMatrix, singlePauli, show (0 : Bool) = false from rfl] using prod_one_apply y x

@[simp] theorem toMatrix_neg (p : PauliRow n) : p.neg.toMatrix = -p.toMatrix := by
  ext y x
  cases h : p.r <;> simp [toMatrix, h]

theorem toMatrix_singleZSign_mulVec (a : Fin n) (r : Bool) (v : (Fin n → Bool) → ℂ)
    (y : Fin n → Bool) :
    ((PauliRow.singleZSign a r).toMatrix *ᵥ v) y = (if y a = r then 1 else -1) * v y := by
  have hentry (x : Fin n → Bool) :
      (PauliRow.singleZSign a r).toMatrix y x =
        if y = x then (if y a = r then 1 else -1) else 0 := by
    by_cases hyx : y = x
    · subst hyx
      simp only [toMatrix, singleZSign_r, singleZSign_x, singleZSign_z, Pi.zero_apply, ite_true]
      rw [Finset.prod_eq_single a
        (fun j _ hja => by simp [hja, singlePauli, show (0 : Bool) = false from rfl])
        (fun ha => absurd (Finset.mem_univ a) ha)]
      cases y a <;> cases r <;> simp [singlePauli, show (0 : Bool) = false from rfl]
    · obtain ⟨j, hj⟩ := Function.ne_iff.mp hyx
      have hzero : singlePauli 0 (decide (j = a)) (y j) (x j) = 0 := by
        cases decide (j = a) <;> simp [singlePauli, hj]
      rw [toMatrix, ite_eq_right hyx, Finset.prod_eq_zero (Finset.mem_univ j) hzero, mul_zero]
  simp [Matrix.mulVec, dotProduct, hentry]

theorem toMatrix_isHermitian (p : PauliRow n) : p.toMatrix.IsHermitian := by
  ext y x
  have hH (j : Fin n) :
      star (singlePauli (p.x j) (p.z j) (x j) (y j)) = singlePauli (p.x j) (p.z j) (y j) (x j) := by
    simpa [Matrix.conjTranspose_apply] using
      congrFun (congrFun (singlePauli_isHermitian (p.x j) (p.z j)).eq (y j)) (x j)
  cases p.r <;> simp [Matrix.conjTranspose_apply, toMatrix, hH]

theorem toMatrix_mul_self (p : PauliRow n) : p.toMatrix * p.toMatrix = 1 := by
  ext y x
  rw [smul_tensorMatrix_mul _ _ (fun j => singlePauli (p.x j) (p.z j))
    (fun j => singlePauli (p.x j) (p.z j)) (M := p.toMatrix) (N := p.toMatrix)
    (fun _ _ => rfl) (fun _ _ => rfl), sign_sq, one_mul]
  simpa only [singlePauli_mul_self] using prod_one_apply y x

theorem toMatrix_mem_unitaryGroup (p : PauliRow n) :
    p.toMatrix ∈ unitaryGroup (Fin n → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, p.toMatrix_isHermitian.eq,
    p.toMatrix_mul_self]

theorem toMatrix_mul (p q : PauliRow n) :
    p.toMatrix * q.toMatrix =
      (Complex.I ^ (rowsumPhase p q).val) •
        (⟨p.x + q.x, p.z + q.z, false⟩ : PauliRow n).toMatrix := by
  ext y x
  rw [smul_tensorMatrix_mul _ _ (fun j => singlePauli (p.x j) (p.z j))
    (fun j => singlePauli (q.x j) (q.z j)) (M := p.toMatrix) (N := q.toMatrix)
    (fun _ _ => rfl) (fun _ _ => rfl)]
  simp only [singlePauli_mul_eq, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
    ← iPow_sum, ← iPow_boolToZMod4, toMatrix, Bool.false_eq_true, ite_false, one_mul,
    rowsumPhase, iPow_add]
  change _ = _ * _ * _ * ∏ j, singlePauli (p.x j ^^ q.x j) (p.z j ^^ q.z j) (y j) (x j)
  ring

theorem toMatrix_rowsum_of_commute {p q : PauliRow n} (h : sympInner p q = false) :
    (rowsum p q).toMatrix = p.toMatrix * q.toMatrix := by
  rw [toMatrix_mul]
  rcases rowsumPhase_even_of_commute h with hp | hp <;>
    · ext y x
      simp [rowsum, hp, toMatrix, show (2 : ZMod 4).val = 2 from rfl,
        show (0 : ZMod 4) ≠ 2 by decide]

private theorem phaseG_sub_swap (x₁ z₁ x₂ z₂ : Bool) :
    phaseG x₁ z₁ x₂ z₂ - phaseG x₂ z₂ x₁ z₁ =
      if (x₁ * z₂ + z₁ * x₂ : Bool) then (2 : ZMod 4) else 0 := by
  revert x₁ z₁ x₂ z₂; decide

private theorem sum_boolToZMod4 {ι : Type*} (s : Finset ι) (f : ι → Bool) :
    (∑ j ∈ s, if f j then (2 : ZMod 4) else 0) = if (∑ j ∈ s, f j) then 2 else 0 := by
  induction s using Finset.cons_induction_on with
  | empty => simp [show (0 : Bool) = false from rfl]
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons, ih]
    cases f a <;> cases (∑ j ∈ s, f j) <;> decide

private theorem rowsumPhase_sub_comm (p q : PauliRow n) :
    rowsumPhase p q = (if sympInner p q then (2 : ZMod 4) else 0) + rowsumPhase q p := by
  apply eq_add_of_sub_eq
  calc rowsumPhase p q - rowsumPhase q p
      = ∑ j : Fin n, (phaseG (p.x j) (p.z j) (q.x j) (q.z j) -
          phaseG (q.x j) (q.z j) (p.x j) (p.z j)) := by sum_ring [rowsumPhase]
    _ = ∑ j : Fin n, if (p.x j * q.z j + p.z j * q.x j : Bool) then (2 : ZMod 4) else 0 :=
        Finset.sum_congr rfl fun j _ => phaseG_sub_swap ..
    _ = if sympInner p q then 2 else 0 := by
        rw [sum_boolToZMod4, Finset.sum_add_distrib]
        rfl

theorem toMatrix_comm_sign (p q : PauliRow n) :
    p.toMatrix * q.toMatrix =
      (if sympInner p q then (-1 : ℂ) else 1) • (q.toMatrix * p.toMatrix) := by
  rw [toMatrix_mul p q, toMatrix_mul q p, smul_smul, add_comm q.x p.x, add_comm q.z p.z,
    rowsumPhase_sub_comm p q, iPow_add, iPow_boolToZMod4]

end PauliRow

/-! ### Exact unitary conjugation soundness for all 8 Clifford generators -/

private noncomputable def pauliOn {k : ℕ} (A : Fin k ↪ Fin n) (p : PauliRow n) :
    Matrix (Fin k → Bool) (Fin k → Bool) ℂ :=
  fun y x => ∏ i : Fin k, singlePauli (p.x (A i)) (p.z (A i)) (y i) (x i)

private noncomputable def pauliOff {k : ℕ} (A : Fin k ↪ Fin n) (p : PauliRow n) :
    Matrix ({j // ¬∃ i, A i = j} → Bool) ({j // ¬∃ i, A i = j} → Bool) ℂ :=
  fun y x => ∏ j : {j // ¬∃ i, A i = j}, singlePauli (p.x j.val) (p.z j.val) (y j) (x j)

private theorem prod_split_wires {k : ℕ} (A : Fin k ↪ Fin n) (f : Fin n → ℂ) :
    (∏ j : Fin n, f j) =
      (∏ i : Fin k, f (A i)) * ∏ j : {j // ¬∃ i, A i = j}, f j.val := by
  let e : Fin k ⊕ {j // ¬∃ i, A i = j} ≃ Fin n :=
    (Equiv.sumCongr (Equiv.ofInjective A A.injective) (Equiv.refl _)).trans
      (Equiv.sumCompl (fun j => ∃ i, A i = j))
  rw [← Fintype.prod_equiv e (fun z => f (e z)) f (fun _ => rfl), Fintype.prod_sum_type]
  rfl

private theorem toMatrix_eq_submatrix_kronecker {k : ℕ} (A : Fin k ↪ Fin n) (p : PauliRow n) :
    p.toMatrix =
      (if p.r then (-1 : ℂ) else 1) •
        (pauliOn A p ⊗ₖ pauliOff A p).submatrix (splitEquiv A) (splitEquiv A) := by
  ext y x
  simp only [PauliRow.toMatrix, Matrix.smul_apply, smul_eq_mul, Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply, splitEquiv_apply_fst, splitEquiv_apply_snd,
    pauliOn, pauliOff, Function.comp_apply]
  congr 1
  exact prod_split_wires A fun j => singlePauli (p.x j) (p.z j) (y j) (x j)

private theorem conj_submatrix {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (U M N : Matrix β β ℂ) (c : ℂ) (h : U * M * star U = c • N) :
    U.submatrix e e * M.submatrix e e * star (U.submatrix e e) = c • N.submatrix e e := by
  rw [star_eq_conjTranspose, conjTranspose_submatrix, ← star_eq_conjTranspose,
    Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, h]
  rfl

private theorem conj_place_toMatrix {k : ℕ} (A : Fin k ↪ Fin n) (U : Gate k)
    (p p' : PauliRow n) (s : Bool)
    (hoff : ∀ j, (¬∃ i, A i = j) → p'.x j = p.x j ∧ p'.z j = p.z j)
    (hr : p'.r = (p.r ^^ s))
    (hon : (U : Matrix _ _ ℂ) * pauliOn A p * star (U : Matrix _ _ ℂ) =
      (if s then (-1 : ℂ) else 1) • pauliOn A p') :
    (place A U : Matrix _ _ ℂ) * p.toMatrix * star (place A U : Matrix _ _ ℂ) = p'.toMatrix := by
  have hoff_eq : pauliOff A p = pauliOff A p' := by
    ext y x
    exact Finset.prod_congr rfl fun j _ => by
      obtain ⟨hx, hz⟩ := hoff j.val j.property
      rw [hx, hz]
  have hkron : ((U : Matrix _ _ ℂ) ⊗ₖ (1 : Matrix ({j // ¬∃ i, A i = j} → Bool) _ ℂ)) *
      (pauliOn A p ⊗ₖ pauliOff A p) * star ((U : Matrix _ _ ℂ) ⊗ₖ 1) =
      (if s then (-1 : ℂ) else 1) • (pauliOn A p' ⊗ₖ pauliOff A p') := by
    rw [star_eq_conjTranspose, conjTranspose_kronecker, conjTranspose_one, ← star_eq_conjTranspose,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
      hon, hoff_eq, Matrix.smul_kronecker]
  rw [toMatrix_eq_submatrix_kronecker A p, toMatrix_eq_submatrix_kronecker A p',
    Matrix.mul_smul, Matrix.smul_mul,
    show (place A U : Matrix _ _ ℂ) =
      ((U : Matrix _ _ ℂ) ⊗ₖ 1).submatrix (splitEquiv A) (splitEquiv A) from rfl,
    conj_submatrix (splitEquiv A) _ _ _ _ hkron, smul_smul, hr, sign_xor]

private theorem conj_wire1_toMatrix (U : Gate 1) (U' : Matrix Bool Bool ℂ)
    (hU : ∀ y x : Fin 1 → Bool, (U : Matrix _ _ ℂ) y x = U' (y 0) (x 0))
    (a : Fin n) (p p' : PauliRow n) (s : Bool)
    (hoff : ∀ j, j ≠ a → p'.x j = p.x j ∧ p'.z j = p.z j)
    (hr : p'.r = (p.r ^^ s))
    (h1 : U' * singlePauli (p.x a) (p.z a) * star U' =
      (if s then (-1 : ℂ) else 1) • singlePauli (p'.x a) (p'.z a)) :
    (place (wire1 a) U : Matrix _ _ ℂ) * p.toMatrix * star (place (wire1 a) U : Matrix _ _ ℂ) =
      p'.toMatrix := by
  refine conj_place_toMatrix (wire1 a) U p p' s
    (fun j hj => hoff j fun hja => hj ⟨0, hja.symm⟩) hr ?_
  have hUe : (U : Matrix _ _ ℂ) =
      U'.submatrix (Equiv.funUnique (Fin 1) Bool) (Equiv.funUnique (Fin 1) Bool) :=
    Matrix.ext hU
  have hP (q : PauliRow n) : pauliOn (wire1 a) q =
      (singlePauli (q.x a) (q.z a)).submatrix
        (Equiv.funUnique (Fin 1) Bool) (Equiv.funUnique (Fin 1) Bool) := by
    ext y x
    simp [pauliOn]
  rw [hUe, hP p, hP p']
  exact conj_submatrix (Equiv.funUnique (Fin 1) Bool) _ _ _ _ h1

private theorem conj_wire2_toMatrix (U : Gate 2) (U' : Matrix (Bool × Bool) (Bool × Bool) ℂ)
    (hU : ∀ y x : Fin 2 → Bool, (U : Matrix _ _ ℂ) y x = U' (y 0, y 1) (x 0, x 1))
    (a b : Fin n) (hab : a ≠ b) (p p' : PauliRow n) (s : Bool)
    (hoff : ∀ j, j ≠ a → j ≠ b → p'.x j = p.x j ∧ p'.z j = p.z j)
    (hr : p'.r = (p.r ^^ s))
    (h2 : U' * (singlePauli (p.x a) (p.z a) ⊗ₖ singlePauli (p.x b) (p.z b)) * star U' =
      (if s then (-1 : ℂ) else 1) •
        (singlePauli (p'.x a) (p'.z a) ⊗ₖ singlePauli (p'.x b) (p'.z b))) :
    (place (wire2 a b hab) U : Matrix _ _ ℂ) * p.toMatrix *
        star (place (wire2 a b hab) U : Matrix _ _ ℂ) = p'.toMatrix := by
  refine conj_place_toMatrix (wire2 a b hab) U p p' s
    (fun j hj => hoff j (fun hja => hj ⟨0, hja.symm⟩) (fun hjb => hj ⟨1, hjb.symm⟩)) hr ?_
  have hUe : (U : Matrix _ _ ℂ) =
      U'.submatrix (finTwoArrowEquiv Bool) (finTwoArrowEquiv Bool) :=
    Matrix.ext hU
  have hP (q : PauliRow n) : pauliOn (wire2 a b hab) q =
      (singlePauli (q.x a) (q.z a) ⊗ₖ singlePauli (q.x b) (q.z b)).submatrix
        (finTwoArrowEquiv Bool) (finTwoArrowEquiv Bool) := by
    ext y x
    simp [pauliOn, Fin.prod_univ_two]
  rw [hUe, hP p, hP p']
  exact conj_submatrix (finTwoArrowEquiv Bool) _ _ _ _ h2

private theorem hadamard_conj_singlePauli (x z : Bool) :
    Gate.hadamardMatrix * singlePauli x z * star Gate.hadamardMatrix =
      (if x && z then (-1 : ℂ) else 1) • singlePauli z x := by
  have hH : Gate.hadamardMatrix =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
        (Matrix.of fun y w : Bool => if y && w then (-1 : ℂ) else 1) := by
    ext y w
    cases y <;> cases w <;> simp [Gate.hadamardMatrix]
  have h2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 / 2 := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  rw [Gate.star_hadamardMatrix, hH, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
    smul_smul, h2]
  ext y w
  cases x <;> cases z <;> cases y <;> cases w <;>
    simp [singlePauli, Matrix.mul_apply] <;>
    ring

private noncomputable def phaseSMatrix : Matrix Bool Bool ℂ :=
  fun y x => if y = x then (if x then Complex.I else 1) else 0

private theorem phaseS_conj_singlePauli (x z : Bool) :
    phaseSMatrix * singlePauli x z * star phaseSMatrix =
      (if x && z then (-1 : ℂ) else 1) • singlePauli x (z ^^ x) := by
  ext y w
  cases x <;> cases z <;> cases y <;> cases w <;>
    simp [singlePauli, phaseSMatrix, Matrix.mul_apply]

private theorem pauli_conj_singlePauli (x₁ z₁ x₂ z₂ : Bool) :
    singlePauli x₁ z₁ * singlePauli x₂ z₂ * star (singlePauli x₁ z₁) =
      (if (x₁ && z₂) ^^ (z₁ && x₂) then (-1 : ℂ) else 1) • singlePauli x₂ z₂ := by
  rw [star_eq_conjTranspose, (singlePauli_isHermitian x₁ z₁).eq,
    singlePauli_mul_eq, Matrix.smul_mul, singlePauli_mul_eq, smul_smul, ← iPow_add]
  have hph : phaseG x₁ z₁ x₂ z₂ + phaseG (x₁ ^^ x₂) (z₁ ^^ z₂) x₁ z₁ =
      if (x₁ && z₂) ^^ (z₁ && x₂) then 2 else 0 := by
    revert x₁ z₁ x₂ z₂; decide
  rw [hph, iPow_boolToZMod4]
  simp [Bool.xor_comm x₁ x₂, Bool.xor_comm z₁ z₂]

private theorem conj_involPerm {α : Type*} [Fintype α] [DecidableEq α]
    (σ : α → α) (hσ : ∀ x, σ (σ x) = x)
    (U M : Matrix α α ℂ) (hU : ∀ y x, U y x = if y = σ x then 1 else 0) (y x : α) :
    (U * M * star U) y x = M (σ y) (σ x) := by
  have hiff (a b : α) : (a = σ b) ↔ (b = σ a) :=
    ⟨fun h => by rw [h, hσ], fun h => by rw [h, hσ]⟩
  have hL (z : α) : (U * M) y z = M (σ y) z := by
    simp [Matrix.mul_apply, hU, hiff y]
  simp [Matrix.mul_apply, hL, Matrix.star_apply, hU, hiff x]

private theorem pauliPhase_cnot (xa za xb zb x0 x1 : Bool) :
    pauliPhase xa za x0 + pauliPhase xb zb (x1 ^^ x0) =
      (if xa && zb && (xb ^^ !za) then 2 else 0) +
        (pauliPhase xa (za ^^ zb) x0 + pauliPhase (xb ^^ xa) zb x1) := by
  revert xa za xb zb x0 x1; decide

private theorem cnot2_conj_singlePauli (xa za xb zb : Bool) :
    Gate.cnotMatrix * (singlePauli xa za ⊗ₖ singlePauli xb zb) * star Gate.cnotMatrix =
      (if xa && zb && (xb ^^ !za) then (-1 : ℂ) else 1) •
        (singlePauli xa (za ^^ zb) ⊗ₖ singlePauli (xb ^^ xa) zb) := by
  ext ⟨y0, y1⟩ ⟨x0, x1⟩
  rw [conj_involPerm (fun p : Bool × Bool => (p.1, p.2 ^^ p.1))
    (fun ⟨a, b⟩ => by cases a <;> cases b <;> rfl)
    Gate.cnotMatrix _ (fun _ _ => by simp [Gate.cnotMatrix_apply, Prod.ext_iff])]
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.kroneckerMap_apply, singlePauli_eq_ite]
  have hcond : (y0 = (x0 ^^ xa) ∧ (y1 ^^ y0) = ((x1 ^^ x0) ^^ xb)) ↔
      (y0 = (x0 ^^ xa) ∧ y1 = (x1 ^^ (xb ^^ xa))) := by
    revert y0 y1 x0 x1 xa xb; decide
  by_cases h : y0 = (x0 ^^ xa) ∧ y1 = (x1 ^^ (xb ^^ xa))
  · have h' := hcond.mpr h
    rw [ite_eq_left h'.1, ite_eq_left h'.2, ite_eq_left h.1, ite_eq_left h.2,
      ← iPow_add, ← iPow_boolToZMod4, ← iPow_add, ← iPow_add, pauliPhase_cnot]
  · split_ifs <;> simp_all

private noncomputable def cz2Matrix : Matrix (Bool × Bool) (Bool × Bool) ℂ :=
  Matrix.diagonal fun q => if q.fst && q.snd then -1 else 1

private theorem cz2Matrix_conj_apply (M : Matrix (Bool × Bool) (Bool × Bool) ℂ)
    (y x : Bool × Bool) :
    (cz2Matrix * M * star cz2Matrix) y x =
      (if y.fst && y.snd then (-1 : ℂ) else 1) * M y x *
        (if x.fst && x.snd then (-1 : ℂ) else 1) := by
  rw [cz2Matrix, star_eq_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.mul_diagonal,
    Matrix.diagonal_mul]
  rcases x with ⟨x1, x2⟩
  cases x1 <;> cases x2 <;> simp

private theorem pauliPhase_cz (xa za xb zb x0 x1 : Bool) :
    (if (x0 ^^ xa) && (x1 ^^ xb) then (2 : ZMod 4) else 0) +
        (pauliPhase xa za x0 + pauliPhase xb zb x1) +
        (if x0 && x1 then 2 else 0) =
      (if xa && xb && (za ^^ zb) then 2 else 0) +
        (pauliPhase xa (za ^^ xb) x0 + pauliPhase xb (zb ^^ xa) x1) := by
  revert xa za xb zb x0 x1; decide

private theorem cz2_conj_singlePauli (xa za xb zb : Bool) :
    cz2Matrix * (singlePauli xa za ⊗ₖ singlePauli xb zb) * star cz2Matrix =
      (if xa && xb && (za ^^ zb) then (-1 : ℂ) else 1) •
        (singlePauli xa (za ^^ xb) ⊗ₖ singlePauli xb (zb ^^ xa)) := by
  ext ⟨y0, y1⟩ ⟨x0, x1⟩
  rw [cz2Matrix_conj_apply]
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.kroneckerMap_apply, singlePauli_eq_ite]
  by_cases h0 : y0 = (x0 ^^ xa) <;> by_cases h1 : y1 = (x1 ^^ xb)
  · subst h0 h1
    simp only [ite_true, ← iPow_boolToZMod4, ← iPow_add, pauliPhase_cz]
  · simp [h0, h1]
  · simp [h0]
  · simp [h0]

private noncomputable def swap2Matrix : Matrix (Bool × Bool) (Bool × Bool) ℂ :=
  fun p q => if p.fst = q.snd ∧ p.snd = q.fst then 1 else 0

private theorem swap2_conj_kronecker (A B : Matrix Bool Bool ℂ) :
    swap2Matrix * (A ⊗ₖ B) * star swap2Matrix = B ⊗ₖ A := by
  ext ⟨y0, y1⟩ ⟨x0, x1⟩
  rw [conj_involPerm Prod.swap (fun _ => rfl) swap2Matrix _
    (fun _ _ => by simp [swap2Matrix, Prod.ext_iff])]
  exact mul_comm _ _

/-- Exact Heisenberg-picture conjugation soundness for every elementary Clifford gate:
`U P U† = (applyOpRow op P)`. -/
theorem conj_toMatrix_eq_applyOpRow (op : CliffordOp n) (p : PauliRow n) :
    (op.toPlacedGate.matrix : Matrix _ _ ℂ) * p.toMatrix *
        star (op.toPlacedGate.matrix : Matrix _ _ ℂ) =
      (applyOpRow op p).toMatrix := by
  cases op with
  | h a =>
    exact conj_wire1_toMatrix Gate.hadamard Gate.hadamardMatrix (fun _ _ => rfl) a p _ _
      (fun j hja => by simp [applyOpRow, hja]) rfl
      (by simpa [applyOpRow] using hadamard_conj_singlePauli (p.x a) (p.z a))
  | s a =>
    exact conj_wire1_toMatrix Gate.phaseS phaseSMatrix Gate.phaseS_apply a p _ _
      (fun j hja => by simp [applyOpRow, hja]) rfl
      (by simpa [applyOpRow] using phaseS_conj_singlePauli (p.x a) (p.z a))
  | cnot a b hab =>
    exact conj_wire2_toMatrix Gate.cnot Gate.cnotMatrix
      (fun y x => by rw [Gate.cnot_eq_submatrix_cnotMatrix]; rfl) a b hab p _ _
      (fun j hja hjb => by simp [applyOpRow, hja, hjb]) rfl
      (by simpa [applyOpRow, hab, hab.symm] using
        cnot2_conj_singlePauli (p.x a) (p.z a) (p.x b) (p.z b))
  | x a =>
    exact conj_wire1_toMatrix Gate.not (singlePauli true false)
      (fun y x => by rw [Gate.not_eq_submatrix_pauliX]; rfl) a p _ _
      (fun _ _ => ⟨rfl, rfl⟩) rfl
      (by simpa [applyOpRow] using pauli_conj_singlePauli true false (p.x a) (p.z a))
  | y a =>
    exact conj_wire1_toMatrix Gate.pauliY (singlePauli true true) Gate.pauliY_apply a p _ _
      (fun _ _ => ⟨rfl, rfl⟩) rfl
      (by simpa [applyOpRow, Bool.xor_comm (p.x a) (p.z a)] using
        pauli_conj_singlePauli true true (p.x a) (p.z a))
  | z a =>
    exact conj_wire1_toMatrix Gate.pauliZ (singlePauli false true)
      (fun y x => by rw [Gate.pauliZ_apply, singlePauli, Cslib.Quantum.pauliZ_apply]) a p _ _
      (fun _ _ => ⟨rfl, rfl⟩) rfl
      (by simpa [applyOpRow] using pauli_conj_singlePauli false true (p.x a) (p.z a))
  | cz a b hab =>
    exact conj_wire2_toMatrix Gate.cz cz2Matrix
      (fun y x => by
        by_cases h : y = x
        · subst h
          simp [Gate.cz_apply, cz2Matrix]
        · simp_all [Gate.cz_apply, cz2Matrix, funext_iff, Fin.forall_fin_two])
      a b hab p _ _
      (fun j hja hjb => by simp [applyOpRow, hja, hjb]) rfl
      (by simpa [applyOpRow, hab, hab.symm] using
        cz2_conj_singlePauli (p.x a) (p.z a) (p.x b) (p.z b))
  | swap a b hab =>
    exact conj_wire2_toMatrix Gate.swap swap2Matrix
      (fun y x => by simp [Gate.swap_apply, swap2Matrix, funext_iff, Fin.forall_fin_two])
      a b hab p _ false (fun j hja hjb => by simp [applyOpRow, hja, hjb])
      (by simp [applyOpRow])
      (by simpa [applyOpRow, hab, hab.symm] using
        swap2_conj_kronecker (singlePauli (p.x a) (p.z a)) (singlePauli (p.x b) (p.z b)))

/-- Heisenberg-picture conjugation soundness for a full sequence of Clifford gates. -/
theorem conj_toMatrix_opsToCircuit (ops : List (CliffordOp n)) (p : PauliRow n) :
    ((opsToCircuit ops).matrix : Matrix _ _ ℂ) * p.toMatrix *
        star ((opsToCircuit ops).matrix : Matrix _ _ ℂ) =
      (ops.foldl (fun acc op => applyOpRow op acc) p).toMatrix := by
  induction ops generalizing p with
  | nil => simp
  | cons op ops ih =>
    simp only [opsToCircuit_cons, Circuit.matrix_cons, Submonoid.coe_mul, star_mul, List.foldl_cons]
    rw [show ((opsToCircuit ops).matrix : Matrix _ _ ℂ) * (op.toPlacedGate.matrix : Matrix _ _ ℂ) *
        p.toMatrix * (star (op.toPlacedGate.matrix : Matrix _ _ ℂ) *
          star ((opsToCircuit ops).matrix : Matrix _ _ ℂ)) =
        ((opsToCircuit ops).matrix : Matrix _ _ ℂ) *
          ((op.toPlacedGate.matrix : Matrix _ _ ℂ) * p.toMatrix *
            star (op.toPlacedGate.matrix : Matrix _ _ ℂ)) *
          star ((opsToCircuit ops).matrix : Matrix _ _ ℂ) by simp only [Matrix.mul_assoc],
      conj_toMatrix_eq_applyOpRow, ih]

/-! ### Stabilizer relation and structural induction over canonical `Circuit n` -/

/-- A Pauli row `p` stabilizes an `n`-qubit state `ψ` when `P |ψ⟩ = |ψ⟩`. -/
@[expose] def Stabilizes (p : PauliRow n) (ψ : Qubits n) : Prop :=
  p.toMatrix *ᵥ ψ.ofLp = ψ.ofLp

/-- A tableau `T` stabilizes an `n`-qubit state `ψ` when every stabilizer row `T.stab j`
stabilizes `ψ`. -/
@[expose] def TableauStabilizes (T : Tableau n) (ψ : Qubits n) : Prop :=
  ∀ j : Fin n, Stabilizes (T.stab j) ψ

private theorem stabilizes_id (ψ : Qubits n) : Stabilizes PauliRow.id ψ := by
  simp only [Stabilizes, PauliRow.toMatrix_id, Matrix.one_mulVec]

theorem stabilizes_rowsum_of_commute {p q : PauliRow n} {ψ : Qubits n}
    (hcomm : sympInner p q = false) (hp : Stabilizes p ψ) (hq : Stabilizes q ψ) :
    Stabilizes (rowsum p q) ψ := by
  rw [Stabilizes, PauliRow.toMatrix_rowsum_of_commute hcomm, ← Matrix.mulVec_mulVec, hq, hp]

private theorem rowsumSubset_stabilizes_and_comm {T : Tableau n} {ψ : Qubits n}
    (hV : T.IsValid) (hS : TableauStabilizes T ψ) (a : Fin n) :
    ∀ (k : ℕ) (hk : k ≤ n),
      Stabilizes (rowsumSubset T a k hk) ψ ∧
        ∀ j : Fin n, sympInner (rowsumSubset T a k hk) (T.stab j) = false
  | 0, _ => ⟨stabilizes_id ψ, fun j => sympInner_id_left (T.stab j)⟩
  | k + 1, hk => by
    obtain ⟨ihS, ihC⟩ := rowsumSubset_stabilizes_and_comm hV hS a k (Nat.le_of_succ_le hk)
    simp only [rowsumSubset]
    split_ifs
    · exact ⟨stabilizes_rowsum_of_commute (ihC ⟨k, hk⟩) ihS (hS ⟨k, hk⟩),
        fun j => by simp [sympInner_rowsum_left, ihC j, hV.stab_comm]⟩
    · exact ⟨ihS, ihC⟩

theorem stabilizes_deterministicAcc {T : Tableau n} {ψ : Qubits n}
    (hV : T.IsValid) (hS : TableauStabilizes T ψ) (a : Fin n) :
    Stabilizes (deterministicAcc T a) ψ :=
  (rowsumSubset_stabilizes_and_comm hV hS a n le_rfl).left

theorem initBasis_tableauStabilizes_ket (x : Fin n → Bool) :
    TableauStabilizes (Tableau.initBasis x) (ket x) := by
  intro j
  ext y
  by_cases hyx : y = x <;>
    simp [Tableau.initBasis, PauliRow.toMatrix_singleZSign_mulVec, hyx]

theorem init_tableauStabilizes_ket_zero (n : ℕ) :
    TableauStabilizes (Tableau.init n) (ket (fun _ => false)) :=
  initBasis_tableauStabilizes_ket (fun _ => false)

private theorem stabilizes_applyOpRow (op : CliffordOp n) {p : PauliRow n} {ψ : Qubits n}
    (h : Stabilizes p ψ) :
    Stabilizes (applyOpRow op p) (op.toPlacedGate.eval ψ) := by
  let U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ := op.toPlacedGate.matrix
  have hunit : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp op.toPlacedGate.matrix.property
  rw [Stabilizes, ← conj_toMatrix_eq_applyOpRow]
  change (U * p.toMatrix * star U) *ᵥ (U *ᵥ ψ.ofLp) = U *ᵥ ψ.ofLp
  rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, hunit, Matrix.mul_one,
    ← Matrix.mulVec_mulVec, h]

theorem tableauStabilizes_applyOp (op : CliffordOp n) {T : Tableau n} {ψ : Qubits n}
    (h : TableauStabilizes T ψ) :
    TableauStabilizes (applyOp op T) (op.toPlacedGate.eval ψ) :=
  fun j => stabilizes_applyOpRow op (h j)

theorem tableauStabilizes_applyOps (ops : List (CliffordOp n)) {T : Tableau n} {ψ : Qubits n}
    (h : TableauStabilizes T ψ) :
    TableauStabilizes (applyOps ops T) ((opsToCircuit ops).eval ψ) := by
  induction ops generalizing T ψ with
  | nil =>
    simp only [applyOps_nil, opsToCircuit_nil, Circuit.eval_nil]
    exact h
  | cons op ops ih =>
    simp only [applyOps_cons, opsToCircuit_cons, Circuit.eval_cons]
    exact ih (tableauStabilizes_applyOp op h)

/-- Full structural tableau soundness for any canonical quantum circuit over `cliffordGateSet`
run on any computational basis state `|x⟩`. -/
theorem clifford_circuit_tableau_soundness {C : Circuit n} (hC : C.IsOver cliffordGateSet) :
    ∃ ops : List (CliffordOp n),
      ops.length = C.length ∧
      opsToCircuit ops = C ∧
      ∀ x : Fin n → Bool,
        (applyOps ops (Tableau.initBasis x)).IsValid ∧
        TableauStabilizes (applyOps ops (Tableau.initBasis x)) (C.run x) := by
  obtain ⟨ops, hlen, hcirc⟩ := exists_ops_of_isOver_cliffordGateSet hC
  refine ⟨ops, hlen, hcirc, fun x => ⟨applyOps_isValid ops (Tableau.initBasis_isValid x), ?_⟩⟩
  rw [← hcirc, Circuit.run]
  exact tableauStabilizes_applyOps ops (initBasis_tableauStabilizes_ket x)

end Cslib.Quantum.GottesmanKnill
