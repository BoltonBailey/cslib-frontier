/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.BitString.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.Abel

/-!
# Stabilizer–destabilizer tableau algebra (CHP formalism)

This module formalizes the `2n × (2n + 1)` binary stabilizer–destabilizer tableau of
[Gottesman1998] (§2–3) and [AaronsonGottesman2004] (§III) over `𝔽₂`
(`BooleanRing Bool`), together with exact modulo-4 Pauli phase accumulation (`rowsum`),
symplectic group invariance (`Sp(2n, 𝔽₂)`), and computable measurement updates. Lowering the
computable CHP simulator onto canonical `WordRAM` or `MultiTapeTM` for machine-checked running-time
bounds (and `⊕L` membership, [AaronsonGottesman2004], Section V, Theorem 4, p. 7 of
`arXiv:quant-ph/0406196v5`) is out of scope here.

Each row `(x, z, r) : PauliRow n` encodes `(-1)^r ⊗_{j=0}^{n-1} i^{x_j z_j} X_j^{x_j} Z_j^{z_j}`
in the `Y = i X Z` convention. Two rows commute iff `sympInner p q = p.x ⬝ᵥ q.z + p.z ⬝ᵥ q.x`
vanishes. A valid tableau `T : Tableau n` stores `n` destabilizers and `n` stabilizers whose
`2n × 2n` binary check matrix lies in `Sp(2n, 𝔽₂)`:
`T.toSympMatrix * sympForm n * T.toSympMatrixᵀ = sympForm n`.

## Main definitions

* `Cslib.Quantum.GottesmanKnill.PauliRow`, `Cslib.Quantum.GottesmanKnill.sympInner`:
  signed binary Pauli rows and their `𝔽₂`-symplectic inner product.
* `Cslib.Quantum.GottesmanKnill.phaseG`, `Cslib.Quantum.GottesmanKnill.rowsumPhase`,
  `Cslib.Quantum.GottesmanKnill.rowsum`: exact modulo-4 Pauli multiplication.
* `Cslib.Quantum.GottesmanKnill.Tableau`, `Cslib.Quantum.GottesmanKnill.Tableau.IsValid`,
  `Cslib.Quantum.GottesmanKnill.sympForm`, `Cslib.Quantum.GottesmanKnill.Tableau.toSympMatrix`:
  the `2n × (2n + 1)` tableau and its `Sp(2n, 𝔽₂)` characterization.
* `Cslib.Quantum.GottesmanKnill.CliffordOp`, `Cslib.Quantum.GottesmanKnill.applyOpRow`,
  `Cslib.Quantum.GottesmanKnill.applyOp`, `Cslib.Quantum.GottesmanKnill.applyOps`:
  elementary Clifford gates and tableau evolution.
* `Cslib.Quantum.GottesmanKnill.firstAnticommutingStab`,
  `Cslib.Quantum.GottesmanKnill.rowsumSubset`, `Cslib.Quantum.GottesmanKnill.deterministicAcc`,
  `Cslib.Quantum.GottesmanKnill.deterministicSign`,
  `Cslib.Quantum.GottesmanKnill.measureUpdateRandom`:
  deterministic and random measurement update primitives.

## Main results

* `Cslib.Quantum.GottesmanKnill.phaseG_cocycle`,
  `Cslib.Quantum.GottesmanKnill.rowsumPhase_even_of_commute`,
  `Cslib.Quantum.GottesmanKnill.rowsum_assoc_of_commute`:
  modulo-4 cocycle and associativity of `rowsum` on commuting rows.
* `Cslib.Quantum.GottesmanKnill.Tableau.isValid_iff_sympMatrix`,
  `Cslib.Quantum.GottesmanKnill.Tableau.IsValid.sympMatrix_transpose_mul`,
  `Cslib.Quantum.GottesmanKnill.Tableau.IsValid.eq_zero_of_sympInner_all_false`:
  `Sp(2n, 𝔽₂)` characterization and symplectic non-degeneracy.
* `Cslib.Quantum.GottesmanKnill.sympInner_applyOpRow`,
  `Cslib.Quantum.GottesmanKnill.applyOp_isValid`,
  `Cslib.Quantum.GottesmanKnill.applyOps_isValid`:
  Clifford invariance of symplectic inner products and tableau validity.
* `Cslib.Quantum.GottesmanKnill.deterministicAcc_eq_singleZSign`,
  `Cslib.Quantum.GottesmanKnill.measureUpdateRandom_isValid`:
  deterministic Z-reconstruction and validity of random measurement updates.

## References

* [D. Gottesman, *The Heisenberg Representation of Quantum Computers*][Gottesman1998]
* [S. Aaronson and D. Gottesman, *Improved Simulation of Stabilizer Circuits*,
  Phys. Rev. A 70, 052328 (2004)][AaronsonGottesman2004]
-/

public section

open Matrix

namespace Cslib.Quantum.GottesmanKnill

variable {n : ℕ}

/-! ### Signed binary Pauli rows -/

/-- A signed `n`-qubit Pauli row `(x, z, r)` encoding the Hermitian operator
`(-1)^r ⊗_j i^{x_j z_j} X_j^{x_j} Z_j^{z_j}`. -/
@[ext]
structure PauliRow (n : ℕ) where
  /-- The `X`-part bit vector. -/
  x : Fin n → Bool
  /-- The `Z`-part bit vector. -/
  z : Fin n → Bool
  /-- The sign bit (`false` for `+1`, `true` for `-1`). -/
  r : Bool
  deriving DecidableEq

namespace PauliRow

/-- The identity Pauli row `+I`. -/
@[expose] def id : PauliRow n := ⟨0, 0, false⟩

/-- Negation of a Pauli row (`-P`). -/
@[expose] def neg (p : PauliRow n) : PauliRow n := ⟨p.x, p.z, !p.r⟩

/-- The single-qubit Pauli `+X_a`. -/
@[expose] def singleX (a : Fin n) : PauliRow n := ⟨fun j => decide (j = a), 0, false⟩

/-- The single-qubit Pauli `+Z_a`. -/
@[expose] def singleZ (a : Fin n) : PauliRow n := ⟨0, fun j => decide (j = a), false⟩

/-- The signed single-qubit Pauli `(-1)^r Z_a`. -/
@[expose] def singleZSign (a : Fin n) (r : Bool) : PauliRow n := ⟨0, fun j => decide (j = a), r⟩

@[simp] theorem id_x : (PauliRow.id (n := n)).x = 0 := rfl
@[simp] theorem id_z : (PauliRow.id (n := n)).z = 0 := rfl
@[simp] theorem id_r : (PauliRow.id (n := n)).r = false := rfl
@[simp] theorem neg_x (p : PauliRow n) : p.neg.x = p.x := rfl
@[simp] theorem neg_z (p : PauliRow n) : p.neg.z = p.z := rfl
@[simp] theorem neg_r (p : PauliRow n) : p.neg.r = !p.r := rfl
@[simp] theorem singleX_x (a j : Fin n) : (singleX a).x j = decide (j = a) := rfl
@[simp] theorem singleX_z (a : Fin n) : (singleX a).z = 0 := rfl
@[simp] theorem singleX_r (a : Fin n) : (singleX a).r = false := rfl
@[simp] theorem singleZ_x (a : Fin n) : (singleZ a).x = 0 := rfl
@[simp] theorem singleZ_z (a j : Fin n) : (singleZ a).z j = decide (j = a) := rfl
@[simp] theorem singleZ_r (a : Fin n) : (singleZ a).r = false := rfl
@[simp] theorem singleZSign_x (a : Fin n) (r : Bool) : (singleZSign a r).x = 0 := rfl
@[simp] theorem singleZSign_z (a : Fin n) (r : Bool) (j : Fin n) :
    (singleZSign a r).z j = decide (j = a) := rfl
@[simp] theorem singleZSign_r (a : Fin n) (r : Bool) : (singleZSign a r).r = r := rfl

end PauliRow

/-! ### Symplectic inner product over `𝔽₂` -/

/-- The symplectic inner product `p.x · q.z + p.z · q.x` over `𝔽₂` (`BooleanRing Bool`).
It equals `false` iff `p` and `q` commute, and `true` iff they anticommute. -/
@[expose] def sympInner (p q : PauliRow n) : Bool := p.x ⬝ᵥ q.z + p.z ⬝ᵥ q.x

@[local simp] private theorem bool_sum_false {ι : Type*} (s : Finset ι) :
    (∑ _ ∈ s, false) = false := Finset.sum_const_zero
@[local simp] private theorem bool_add_false (b : Bool) : b + false = b := add_zero b
@[local simp] private theorem bool_add_self (b : Bool) : b + b = false := BooleanRing.add_self b
@[local simp] private theorem bool_mul_true (b : Bool) : b * true = b := mul_one b
@[local simp] private theorem bool_mul_false (b : Bool) : b * false = false := mul_zero b
@[local simp] private theorem false_mul_bool (b : Bool) : false * b = false := zero_mul b

private theorem sum_mul_decide (v : Fin n → Bool) (a : Fin n) :
    (∑ j : Fin n, v j * decide (j = a)) = v a := by
  rw [Finset.sum_eq_single a]
  · simp
  · exact fun b _ hba => by simp [hba, Bool.zero_eq_false]
  · exact fun ha => absurd (Finset.mem_univ a) ha

@[simp] theorem sympInner_self (p : PauliRow n) : sympInner p p = false := by
  simp [sympInner, dotProduct_comm p.z p.x]

theorem sympInner_comm (p q : PauliRow n) : sympInner p q = sympInner q p := by
  simp only [sympInner, dotProduct_comm p.x q.z, dotProduct_comm p.z q.x, add_comm]

@[simp] theorem sympInner_id_left (p : PauliRow n) : sympInner PauliRow.id p = false := by
  simp [sympInner, Bool.zero_eq_false]

@[simp] theorem sympInner_id_right (p : PauliRow n) : sympInner p PauliRow.id = false := by
  rw [sympInner_comm, sympInner_id_left]

@[simp] theorem sympInner_neg_left (p q : PauliRow n) : sympInner p.neg q = sympInner p q := rfl

@[simp] theorem sympInner_neg_right (p q : PauliRow n) : sympInner p q.neg = sympInner p q := rfl

@[simp] theorem sympInner_singleZ (p : PauliRow n) (a : Fin n) :
    sympInner p (PauliRow.singleZ a) = p.x a := by
  simpa [sympInner, PauliRow.singleZ, dotProduct] using sum_mul_decide p.x a

@[simp] theorem sympInner_singleZSign (p : PauliRow n) (a : Fin n) (r : Bool) :
    sympInner p (PauliRow.singleZSign a r) = p.x a :=
  sympInner_singleZ p a

@[simp] theorem sympInner_singleX (p : PauliRow n) (a : Fin n) :
    sympInner p (PauliRow.singleX a) = p.z a := by
  simpa [sympInner, PauliRow.singleX, dotProduct, add_comm false] using sum_mul_decide p.z a

/-! ### Exact modulo-4 Pauli phase `phaseG` and `rowsum` -/

/-- Exact single-qubit Aaronson–Gottesman modulo-4 phase exponent `g(x₁, z₁, x₂, z₂) ∈ ℤ/4ℤ`
such that `(i^{x₁ z₁} X^{x₁} Z^{z₁})(i^{x₂ z₂} X^{x₂} Z^{z₂}) = i^{g} (i^{x' z'} X^{x'} Z^{z'})`
with `x' = x₁ ^^ x₂` and `z' = z₁ ^^ z₂`. -/
@[expose] def phaseG (x₁ z₁ x₂ z₂ : Bool) : ZMod 4 :=
  match x₁, z₁, x₂, z₂ with
  | true, false, false, true => 3
  | true, false, true, true => 1
  | false, true, true, false => 1
  | false, true, true, true => 3
  | true, true, true, false => 3
  | true, true, false, true => 1
  | _, _, _, _ => 0

theorem phaseG_self (x z : Bool) : phaseG x z x z = 0 := by
  cases x <;> cases z <;> rfl

theorem phaseG_anti (x₁ z₁ x₂ z₂ : Bool) :
    phaseG x₂ z₂ x₁ z₁ = -phaseG x₁ z₁ x₂ z₂ := by
  cases x₁ <;> cases z₁ <;> cases x₂ <;> cases z₂ <;> decide

theorem phaseG_mod_two (x₁ z₁ x₂ z₂ : Bool) :
    2 * phaseG x₁ z₁ x₂ z₂ = if (x₁ && z₂) ^^ (z₁ && x₂) then 2 else 0 := by
  cases x₁ <;> cases z₁ <;> cases x₂ <;> cases z₂ <;> decide

theorem phaseG_cocycle (x₁ z₁ x₂ z₂ x₃ z₃ : Bool) :
    phaseG x₁ z₁ x₂ z₂ + phaseG (x₁ ^^ x₂) (z₁ ^^ z₂) x₃ z₃ =
      phaseG x₂ z₂ x₃ z₃ + phaseG x₁ z₁ (x₂ ^^ x₃) (z₂ ^^ z₃) := by
  cases x₁ <;> cases z₁ <;> cases x₂ <;> cases z₂ <;> cases x₃ <;> cases z₃ <;> decide

/-- Total modulo-4 phase exponent for the product of two Pauli rows. -/
@[expose] def rowsumPhase (p q : PauliRow n) : ZMod 4 :=
  (if p.r then 2 else 0) + (if q.r then 2 else 0) +
    ∑ j : Fin n, phaseG (p.x j) (p.z j) (q.x j) (q.z j)

private def boolToZMod4 (b : Bool) : ZMod 4 := if b then 2 else 0

private theorem boolToZMod4_add (a b : Bool) :
    boolToZMod4 (a + b) = boolToZMod4 a + boolToZMod4 b := by
  cases a <;> cases b <;> decide

private theorem boolToZMod4_sum {ι : Type*} (s : Finset ι) (f : ι → Bool) :
    boolToZMod4 (∑ i ∈ s, f i) = ∑ i ∈ s, boolToZMod4 (f i) := by
  induction s using Finset.cons_induction_on with
  | empty => rfl
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, boolToZMod4_add, ih]

private theorem two_mul_boolToZMod4 (b : Bool) : (2 : ZMod 4) * (if b then 2 else 0) = 0 := by
  cases b <;> decide

private theorem two_mul_sum_phaseG (p q : PauliRow n) :
    2 * ∑ j : Fin n, phaseG (p.x j) (p.z j) (q.x j) (q.z j) = boolToZMod4 (sympInner p q) := by
  rw [Finset.mul_sum, show sympInner p q = ∑ j : Fin n, (p.x j * q.z j + p.z j * q.x j) from by
    rw [sympInner, dotProduct, dotProduct, ← Finset.sum_add_distrib], boolToZMod4_sum]
  exact Finset.sum_congr rfl fun j _ => phaseG_mod_two ..

private theorem zmod4_eq_zero_or_two_of_two_mul :
    ∀ z : ZMod 4, 2 * z = 0 → z = 0 ∨ z = 2 := by
  decide

theorem rowsumPhase_even_of_commute {p q : PauliRow n} (h : sympInner p q = false) :
    rowsumPhase p q = 0 ∨ rowsumPhase p q = 2 := by
  refine zmod4_eq_zero_or_two_of_two_mul _ ?_
  rw [rowsumPhase, mul_add, mul_add, two_mul_boolToZMod4, two_mul_boolToZMod4, zero_add, zero_add,
    two_mul_sum_phaseG, h]
  rfl

/-- Product of two Pauli rows via exact Aaronson–Gottesman modulo-4 phase tracking.
When `p` and `q` commute, `rowsum p q` represents the exact product `P · Q`. -/
@[expose] def rowsum (p q : PauliRow n) : PauliRow n :=
  ⟨p.x + q.x, p.z + q.z, decide (rowsumPhase p q = 2)⟩

@[simp] theorem rowsum_x (p q : PauliRow n) : (rowsum p q).x = p.x + q.x := rfl
@[simp] theorem rowsum_z (p q : PauliRow n) : (rowsum p q).z = p.z + q.z := rfl
theorem rowsum_r (p q : PauliRow n) : (rowsum p q).r = decide (rowsumPhase p q = 2) := rfl

private theorem phaseG_false_left (x z : Bool) : phaseG false false x z = 0 := by
  cases x <;> cases z <;> rfl

private theorem phaseG_false_right (x z : Bool) : phaseG x z false false = 0 := by
  cases x <;> cases z <;> rfl

theorem rowsum_id_left (p : PauliRow n) : rowsum PauliRow.id p = p := by
  ext j <;> cases hr : p.r <;>
    simp [rowsum_r, rowsumPhase, Bool.zero_eq_false, phaseG_false_left, hr,
      show (0 : ZMod 4) ≠ 2 by decide]

theorem rowsum_id_right (p : PauliRow n) : rowsum p PauliRow.id = p := by
  ext j <;> cases hr : p.r <;>
    simp [rowsum_r, rowsumPhase, Bool.zero_eq_false, phaseG_false_right, hr,
      show (0 : ZMod 4) ≠ 2 by decide]

theorem rowsum_self (p : PauliRow n) : rowsum p p = PauliRow.id := by
  ext j <;> cases hr : p.r <;>
    simp [rowsum_r, rowsumPhase, Bool.zero_eq_false, phaseG_self, hr,
      show (0 : ZMod 4) ≠ 2 by decide, show (2 + 2 : ZMod 4) ≠ 2 by decide]

theorem rowsum_comm_of_commute {p q : PauliRow n} (h : sympInner p q = false) :
    rowsum p q = rowsum q p := by
  have hphase : rowsumPhase p q = rowsumPhase q p := by
    apply sub_eq_zero.mp
    calc
      rowsumPhase p q - rowsumPhase q p
        = ∑ j : Fin n, (phaseG (p.x j) (p.z j) (q.x j) (q.z j) -
            phaseG (q.x j) (q.z j) (p.x j) (p.z j)) := by
          rw [rowsumPhase, rowsumPhase, Finset.sum_sub_distrib]
          abel
      _ = 2 * ∑ j : Fin n, phaseG (p.x j) (p.z j) (q.x j) (q.z j) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [phaseG_anti (p.x j) (p.z j) (q.x j) (q.z j), sub_neg_eq_add, two_mul]
      _ = 0 := by
          rw [two_mul_sum_phaseG, h]
          rfl
  ext j <;> simp [rowsum_r, hphase, add_comm]

theorem sympInner_rowsum_left (p q r : PauliRow n) :
    sympInner (rowsum p q) r = (sympInner p r ^^ sympInner q r) := by
  change (p.x + q.x) ⬝ᵥ r.z + (p.z + q.z) ⬝ᵥ r.x =
    (p.x ⬝ᵥ r.z + p.z ⬝ᵥ r.x) + (q.x ⬝ᵥ r.z + q.z ⬝ᵥ r.x)
  rw [add_dotProduct, add_dotProduct]
  abel

theorem sympInner_rowsum_right (p q r : PauliRow n) :
    sympInner p (rowsum q r) = (sympInner p q ^^ sympInner p r) := by
  rw [sympInner_comm, sympInner_rowsum_left, sympInner_comm q p, sympInner_comm r p]

private theorem if_decide_eq_two_of_even {z : ZMod 4} (hz : z = 0 ∨ z = 2) :
    (if decide (z = 2) then (2 : ZMod 4) else 0) = z := by
  rcases hz with rfl | rfl <;> decide

theorem rowsum_assoc_of_commute {p q r : PauliRow n}
    (hpq : sympInner p q = false) (hqr : sympInner q r = false) :
    rowsum (rowsum p q) r = rowsum p (rowsum q r) := by
  have hphase : rowsumPhase (rowsum p q) r = rowsumPhase p (rowsum q r) := by
    rw [rowsumPhase, rowsumPhase, rowsum_r, rowsum_r,
      if_decide_eq_two_of_even (rowsumPhase_even_of_commute hpq),
      if_decide_eq_two_of_even (rowsumPhase_even_of_commute hqr),
      rowsumPhase, rowsumPhase]
    have hsum :
        (∑ j : Fin n, phaseG (p.x j) (p.z j) (q.x j) (q.z j)) +
            (∑ j : Fin n, phaseG ((rowsum p q).x j) ((rowsum p q).z j) (r.x j) (r.z j)) =
          (∑ j : Fin n, phaseG (q.x j) (q.z j) (r.x j) (r.z j)) +
            (∑ j : Fin n, phaseG (p.x j) (p.z j) ((rowsum q r).x j) ((rowsum q r).z j)) := by
      simp only [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => phaseG_cocycle ..
    rw [add_right_comm _ _ (if r.r then 2 else 0), add_assoc _ (∑ j, _), hsum]
    abel
  ext j <;> simp [rowsum_r, hphase, add_assoc]

/-! ### Aaronson–Gottesman `2n × (2n + 1)` Tableau and `Sp(2n, 𝔽₂)` -/

/-- The `2n × (2n + 1)` stabilizer–destabilizer tableau on `n` qubits. -/
@[ext]
structure Tableau (n : ℕ) where
  /-- The `n` destabilizer rows. -/
  destab : Fin n → PauliRow n
  /-- The `n` stabilizer rows. -/
  stab : Fin n → PauliRow n
  deriving DecidableEq

/-- The standard symplectic form `Ω = [[0, I], [I, 0]]` on `𝔽₂^{2n}`. -/
@[expose] def sympForm (n : ℕ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) Bool :=
  Matrix.of fun r c =>
    match r, c with
    | Sum.inl i, Sum.inr j => decide (i = j)
    | Sum.inr i, Sum.inl j => decide (i = j)
    | _, _ => false

@[simp] theorem sympForm_apply (n : ℕ) (r c : Fin n ⊕ Fin n) :
    sympForm n r c =
      match r, c with
      | Sum.inl i, Sum.inr j => decide (i = j)
      | Sum.inr i, Sum.inl j => decide (i = j)
      | _, _ => false :=
  rfl

namespace Tableau

/-- The initial tableau representing `|0^n⟩`: destabilizers `+X_j` and stabilizers `+Z_j`. -/
@[expose] def init (n : ℕ) : Tableau n := ⟨PauliRow.singleX, PauliRow.singleZ⟩

/-- The computational-basis tableau representing `|x⟩`: destabilizers `+X_j` and
stabilizers `(-1)^{x_j} Z_j`. -/
@[expose] def initBasis (x : Fin n → Bool) : Tableau n :=
  ⟨PauliRow.singleX, fun j => PauliRow.singleZSign j (x j)⟩

/-- Canonical commutation relations characterizing a valid stabilizer–destabilizer tableau. -/
structure IsValid (T : Tableau n) : Prop where
  /-- All destabilizers pairwise commute. -/
  destab_comm : ∀ i j, sympInner (T.destab i) (T.destab j) = false
  /-- All stabilizers pairwise commute. -/
  stab_comm : ∀ i j, sympInner (T.stab i) (T.stab j) = false
  /-- Destabilizer `i` anticommutes with stabilizer `j` iff `i = j`. -/
  destab_stab : ∀ i j, sympInner (T.destab i) (T.stab j) = decide (i = j)

theorem init_isValid (n : ℕ) : (Tableau.init n).IsValid where
  destab_comm i j := by simp [init, Bool.zero_eq_false]
  stab_comm i j := by simp [init, Bool.zero_eq_false]
  destab_stab i j := by simp [init, eq_comm]

theorem initBasis_isValid (x : Fin n → Bool) : (Tableau.initBasis x).IsValid where
  destab_comm i j := by simp [initBasis, Bool.zero_eq_false]
  stab_comm i j := by simp [initBasis, Bool.zero_eq_false]
  destab_stab i j := by simp [initBasis, eq_comm]

/-- The `2n × 2n` binary symplectic check matrix of a tableau `T`, with destabilizers in the
top `n` rows (`Sum.inl`) and stabilizers in the bottom `n` rows (`Sum.inr`). -/
@[expose] def toSympMatrix (T : Tableau n) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) Bool :=
  Matrix.of fun r c =>
    let row := match r with | Sum.inl i => T.destab i | Sum.inr i => T.stab i
    match c with | Sum.inl j => row.x j | Sum.inr j => row.z j

@[simp] theorem toSympMatrix_apply (T : Tableau n) (r c : Fin n ⊕ Fin n) :
    T.toSympMatrix r c =
      match r, c with
      | Sum.inl i, Sum.inl j => (T.destab i).x j
      | Sum.inl i, Sum.inr j => (T.destab i).z j
      | Sum.inr i, Sum.inl j => (T.stab i).x j
      | Sum.inr i, Sum.inr j => (T.stab i).z j := by
  cases r <;> cases c <;> rfl

private theorem sympForm_mul_sympForm (n : ℕ) : sympForm n * sympForm n = 1 := by
  ext r c
  cases r <;> cases c <;>
    simp [sympForm, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_sum_type, sum_mul_decide,
      Matrix.one_apply, Bool.zero_eq_false, Bool.one_eq_true]

private def rowAt (T : Tableau n) : Fin n ⊕ Fin n → PauliRow n
  | Sum.inl i => T.destab i
  | Sum.inr i => T.stab i

private theorem toSympMatrix_mul_sympForm (T : Tableau n) (r c : Fin n ⊕ Fin n) :
    (T.toSympMatrix * sympForm n) r c =
      match c with
      | Sum.inl k => (rowAt T r).z k
      | Sum.inr k => (rowAt T r).x k := by
  cases r <;> cases c <;>
    simp [Matrix.mul_apply, Fintype.sum_sum_type, sum_mul_decide, rowAt, Bool.zero_eq_false]

private theorem toSympMatrix_mul_sympForm_mul_transpose (T : Tableau n)
    (r₁ r₂ : Fin n ⊕ Fin n) :
    (T.toSympMatrix * sympForm n * T.toSympMatrixᵀ) r₁ r₂ =
      sympInner (rowAt T r₁) (rowAt T r₂) := by
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  simp_rw [toSympMatrix_mul_sympForm, Matrix.transpose_apply]
  cases r₂ <;> simp [sympInner, dotProduct, rowAt, add_comm]

/-- A tableau `T` is valid iff its `2n × 2n` binary matrix lies in `Sp(2n, 𝔽₂)`. -/
theorem isValid_iff_sympMatrix (T : Tableau n) :
    T.IsValid ↔ T.toSympMatrix * sympForm n * T.toSympMatrixᵀ = sympForm n := by
  constructor
  · intro hT
    ext r₁ r₂
    rw [toSympMatrix_mul_sympForm_mul_transpose]
    cases r₁ <;> cases r₂
    · exact hT.destab_comm _ _
    · exact hT.destab_stab _ _
    · simp [rowAt, sympInner_comm, hT.destab_stab, eq_comm]
    · exact hT.stab_comm _ _
  · intro hM
    have hAt (r₁ r₂) : sympInner (rowAt T r₁) (rowAt T r₂) = sympForm n r₁ r₂ := by
      rw [← toSympMatrix_mul_sympForm_mul_transpose, hM]
    exact ⟨fun i j => hAt (.inl i) (.inl j), fun i j => hAt (.inr i) (.inr j),
      fun i j => hAt (.inl i) (.inr j)⟩

/-- Transpose invariance of `Sp(2n, 𝔽₂)`: if `M Ω Mᵀ = Ω`, then `Mᵀ Ω M = Ω`. -/
theorem IsValid.sympMatrix_transpose_mul {T : Tableau n} (hT : T.IsValid) :
    T.toSympMatrixᵀ * sympForm n * T.toSympMatrix = sympForm n := by
  have hM := (isValid_iff_sympMatrix T).mp hT
  have hleft : (sympForm n * T.toSympMatrixᵀ * sympForm n) * T.toSympMatrix = 1 :=
    mul_eq_one_comm.mp <| by
      simp only [← Matrix.mul_assoc]
      rw [hM, sympForm_mul_sympForm]
  calc T.toSympMatrixᵀ * sympForm n * T.toSympMatrix
      = sympForm n * ((sympForm n * T.toSympMatrixᵀ * sympForm n) * T.toSympMatrix) := by
        simp only [← Matrix.mul_assoc, sympForm_mul_sympForm, Matrix.one_mul]
    _ = sympForm n := by rw [hleft, Matrix.mul_one]

/-- Symplectic non-degeneracy of a valid tableau: any Pauli row commuting with all `2n`
destabilizers and stabilizers has zero `X` and `Z` bit vectors. -/
theorem IsValid.eq_zero_of_sympInner_all_false {T : Tableau n} (hT : T.IsValid)
    {v : PauliRow n}
    (hd : ∀ i, sympInner (T.destab i) v = false)
    (hs : ∀ i, sympInner (T.stab i) v = false) :
    v.x = 0 ∧ v.z = 0 := by
  let w : Fin n ⊕ Fin n → Bool := Sum.elim v.x v.z
  have hMw : (T.toSympMatrix * sympForm n) *ᵥ w = 0 := by
    ext r
    rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    simp_rw [toSympMatrix_mul_sympForm]
    cases r with
    | inl i => simpa [sympInner, dotProduct, rowAt, w, add_comm, Bool.zero_eq_false] using hd i
    | inr i => simpa [sympInner, dotProduct, rowAt, w, add_comm, Bool.zero_eq_false] using hs i
  have hinv : (T.toSympMatrixᵀ * sympForm n) * (T.toSympMatrix * sympForm n) = 1 := by
    rw [← Matrix.mul_assoc, hT.sympMatrix_transpose_mul, sympForm_mul_sympForm]
  have hw : w = 0 := by
    rw [← Matrix.one_mulVec w, ← hinv, ← Matrix.mulVec_mulVec, hMw, Matrix.mulVec_zero]
  exact ⟨funext fun j => congrFun hw (.inl j), funext fun j => congrFun hw (.inr j)⟩

end Tableau

/-! ### Clifford operations and symplectic invariance -/

/-- Elementary Clifford gates acting on an `n`-qubit stabilizer–destabilizer tableau. -/
inductive CliffordOp (n : ℕ) where
  /-- Hadamard gate `H` on qubit `a`. -/
  | h (a : Fin n)
  /-- Phase gate `S = diag(1, i)` on qubit `a`. -/
  | s (a : Fin n)
  /-- Controlled-NOT gate `CNOT` with control `a` and target `b ≠ a`. -/
  | cnot (a b : Fin n) (hab : a ≠ b)
  /-- Pauli `X` gate on qubit `a`. -/
  | x (a : Fin n)
  /-- Pauli `Y` gate on qubit `a`. -/
  | y (a : Fin n)
  /-- Pauli `Z` gate on qubit `a`. -/
  | z (a : Fin n)
  /-- Controlled-`Z` gate `CZ` on distinct qubits `a` and `b`. -/
  | cz (a b : Fin n) (hab : a ≠ b)
  /-- `SWAP` gate exchanging distinct qubits `a` and `b`. -/
  | swap (a b : Fin n) (hab : a ≠ b)
  deriving DecidableEq

/-- Exact Heisenberg-picture update of a Pauli row `p` under conjugation by a Clifford gate `op`. -/
@[expose] def applyOpRow (op : CliffordOp n) (p : PauliRow n) : PauliRow n :=
  match op with
  | .h a =>
    ⟨fun j => if j = a then p.z a else p.x j,
     fun j => if j = a then p.x a else p.z j,
     p.r ^^ (p.x a && p.z a)⟩
  | .s a =>
    ⟨p.x,
     fun j => if j = a then p.z a ^^ p.x a else p.z j,
     p.r ^^ (p.x a && p.z a)⟩
  | .cnot a b _ =>
    ⟨fun j => if j = b then p.x b ^^ p.x a else p.x j,
     fun j => if j = a then p.z a ^^ p.z b else p.z j,
     p.r ^^ (p.x a && p.z b && (p.x b ^^ !p.z a))⟩
  | .x a => ⟨p.x, p.z, p.r ^^ p.z a⟩
  | .y a => ⟨p.x, p.z, p.r ^^ (p.x a ^^ p.z a)⟩
  | .z a => ⟨p.x, p.z, p.r ^^ p.x a⟩
  | .cz a b _ =>
    ⟨p.x,
     fun j => if j = a then p.z a ^^ p.x b else if j = b then p.z b ^^ p.x a else p.z j,
     p.r ^^ (p.x a && p.x b && (p.z a ^^ p.z b))⟩
  | .swap a b _ =>
    ⟨fun j => if j = a then p.x b else if j = b then p.x a else p.x j,
     fun j => if j = a then p.z b else if j = b then p.z a else p.z j,
     p.r⟩

/-- Apply a single Clifford gate to every row of a tableau `T`. -/
@[expose] def applyOp (op : CliffordOp n) (T : Tableau n) : Tableau n :=
  ⟨fun i => applyOpRow op (T.destab i), fun i => applyOpRow op (T.stab i)⟩

/-- Apply a list of Clifford gates sequentially from left to right. -/
@[expose] def applyOps (ops : List (CliffordOp n)) (T : Tableau n) : Tableau n :=
  ops.foldl (fun acc op => applyOp op acc) T

@[simp] theorem applyOps_nil (T : Tableau n) : applyOps [] T = T := rfl

@[simp] theorem applyOps_cons (op : CliffordOp n) (ops : List (CliffordOp n)) (T : Tableau n) :
    applyOps (op :: ops) T = applyOps ops (applyOp op T) := rfl

theorem applyOps_append (ops₁ ops₂ : List (CliffordOp n)) (T : Tableau n) :
    applyOps (ops₁ ++ ops₂) T = applyOps ops₂ (applyOps ops₁ T) :=
  List.foldl_append

private def sympTerm (p q : PauliRow n) (j : Fin n) : Bool :=
  p.x j * q.z j + p.z j * q.x j

private theorem sympInner_eq_sum (p q : PauliRow n) :
    sympInner p q = ∑ j : Fin n, sympTerm p q j := by
  rw [sympInner, dotProduct, dotProduct, ← Finset.sum_add_distrib]
  rfl

private theorem sum_eq_of_eq_outside_pair {a b : Fin n} (hab : a ≠ b)
    (f g : Fin n → Bool)
    (hrest : ∀ j, j ≠ a → j ≠ b → f j = g j)
    (hpair : f a + f b = g a + g b) :
    (∑ j : Fin n, f j) = ∑ j : Fin n, g j := by
  have split (h : Fin n → Bool) :
      (∑ j : Fin n, h j) = h a + h b + ∑ j ∈ (Finset.univ.erase a).erase b, h j := by
    rw [← Finset.add_sum_erase _ h (Finset.mem_univ a),
      ← Finset.add_sum_erase _ h (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩), add_assoc]
  rw [split f, split g, hpair]
  congr 1
  exact Finset.sum_congr rfl fun j hj =>
    hrest j (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1 (Finset.mem_erase.mp hj).1

/-- Every elementary Clifford gate preserves the symplectic inner product on Pauli rows. -/
theorem sympInner_applyOpRow (op : CliffordOp n) (p q : PauliRow n) :
    sympInner (applyOpRow op p) (applyOpRow op q) = sympInner p q := by
  rw [sympInner_eq_sum, sympInner_eq_sum]
  cases op with
  | x _ | y _ | z _ => rfl
  | h a | s a =>
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hja : j = a
    · subst hja
      simp only [sympTerm, applyOpRow, ite_true]
      generalize p.x j = px, p.z j = pz, q.x j = qx, q.z j = qz
      revert px pz qx qz
      decide
    · simp [sympTerm, applyOpRow, hja]
  | cnot a b hab | cz a b hab | swap a b hab =>
    refine sum_eq_of_eq_outside_pair hab _ _
      (fun j hja hjb => by simp [sympTerm, applyOpRow, hja, hjb]) ?_
    simp only [sympTerm, applyOpRow, ite_true, ite_eq_right hab, ite_eq_right hab.symm]
    generalize p.x a = pxa, p.z a = pza, p.x b = pxb, p.z b = pzb,
      q.x a = qxa, q.z a = qza, q.x b = qxb, q.z b = qzb
    revert pxa pza pxb pzb qxa qza qxb qzb
    decide

/-- Applying an elementary Clifford gate preserves tableau validity. -/
theorem applyOp_isValid {T : Tableau n} (op : CliffordOp n) (hT : T.IsValid) :
    (applyOp op T).IsValid where
  destab_comm i j := by simpa [applyOp, sympInner_applyOpRow] using hT.destab_comm i j
  stab_comm i j := by simpa [applyOp, sympInner_applyOpRow] using hT.stab_comm i j
  destab_stab i j := by simpa [applyOp, sympInner_applyOpRow] using hT.destab_stab i j

/-- Applying any sequence of elementary Clifford gates preserves tableau validity. -/
theorem applyOps_isValid {T : Tableau n} (ops : List (CliffordOp n)) (hT : T.IsValid) :
    (applyOps ops T).IsValid := by
  induction ops generalizing T with
  | nil => exact hT
  | cons op ops ih => exact ih (applyOp_isValid op hT)

/-! ### Combinatorial measurement primitives -/

/-- Find the least stabilizer index `p` anticommuting with `Z_a` (`(T.stab p).x a = true`).
Returns `none` in the deterministic measurement case and `some p` in the random case. -/
@[expose] def firstAnticommutingStab (T : Tableau n) (a : Fin n) : Option (Fin n) :=
  Fin.find? (fun p => (T.stab p).x a)

theorem firstAnticommutingStab_eq_none_iff (T : Tableau n) (a : Fin n) :
    firstAnticommutingStab T a = none ↔ ∀ p : Fin n, (T.stab p).x a = false :=
  Fin.find?_eq_none_iff

theorem firstAnticommutingStab_eq_some_x {T : Tableau n} {a p : Fin n}
    (h : firstAnticommutingStab T a = some p) : (T.stab p).x a = true :=
  (Fin.find?_eq_some_iff.mp h).left

/-- Fold `rowsum` over stabilizer rows `T.stab i` for `i < k` where `(T.destab i).x a = true`,
starting from `PauliRow.id`. In the deterministic case (`∀ p, (T.stab p).x a = false`),
taking `k = n` reconstructs `±Z_a`. -/
@[expose] def rowsumSubset (T : Tableau n) (a : Fin n) : (k : ℕ) → k ≤ n → PauliRow n
  | 0, _ => PauliRow.id
  | k + 1, hk =>
    let prev := rowsumSubset T a k (Nat.le_of_succ_le hk)
    if (T.destab ⟨k, hk⟩).x a then rowsum prev (T.stab ⟨k, hk⟩) else prev

/-- Stabilizer product reconstructed in the deterministic measurement branch on qubit `a`. -/
@[expose] def deterministicAcc (T : Tableau n) (a : Fin n) : PauliRow n :=
  rowsumSubset T a n le_rfl

/-- Deterministic measurement outcome bit on qubit `a` (`false` for `+1`, `true` for `-1`). -/
@[expose] def deterministicSign (T : Tableau n) (a : Fin n) : Bool :=
  (deterministicAcc T a).r

private theorem sympInner_stab_rowsumSubset {T : Tableau n} (hT : T.IsValid) (a : Fin n) :
    ∀ (k : ℕ) (hk : k ≤ n) (j : Fin n), sympInner (T.stab j) (rowsumSubset T a k hk) = false
  | 0, _, j => sympInner_id_right (T.stab j)
  | k + 1, hk, j => by
    simp only [rowsumSubset]
    split_ifs <;>
      simp [sympInner_rowsum_right, sympInner_stab_rowsumSubset hT a k _ j, hT.stab_comm]

private theorem sympInner_destab_rowsumSubset {T : Tableau n} (hT : T.IsValid) (a : Fin n) :
    ∀ (k : ℕ) (hk : k ≤ n) (j : Fin n),
      sympInner (T.destab j) (rowsumSubset T a k hk) =
        if j.val < k then (T.destab j).x a else false
  | 0, _, j => by simp [rowsumSubset]
  | k + 1, hk, j => by
    simp only [rowsumSubset]
    have ih := sympInner_destab_rowsumSubset hT a k (Nat.le_of_succ_le hk) j
    by_cases hjk : j = ⟨k, hk⟩
    · subst hjk
      rw [ite_eq_left (Nat.lt_succ_self k)]
      split_ifs <;> simp [sympInner_rowsum_right, hT.destab_stab, *]
    · have hlt : j.val < k + 1 ↔ j.val < k := by
        have : j.val ≠ k := fun h => hjk (Fin.ext h)
        omega
      simp only [hlt]
      by_cases hcond : (T.destab ⟨k, hk⟩).x a = true <;>
        simp [hcond, sympInner_rowsum_right, ih, hT.destab_stab, hjk]

/-- In the deterministic measurement case (`∀ p, (T.stab p).x a = false`), the folded stabilizer
product `deterministicAcc T a` equals `PauliRow.singleZSign a (deterministicSign T a)`. -/
theorem deterministicAcc_eq_singleZSign {T : Tableau n} (hT : T.IsValid) (a : Fin n)
    (hdet : ∀ p : Fin n, (T.stab p).x a = false) :
    deterministicAcc T a = PauliRow.singleZSign a (deterministicSign T a) := by
  obtain ⟨hwx, hwz⟩ := hT.eq_zero_of_sympInner_all_false
    (v := rowsum (deterministicAcc T a) (PauliRow.singleZ a))
    (fun i => by
      simp [deterministicAcc, sympInner_rowsum_right, sympInner_destab_rowsumSubset hT, i.isLt])
    (fun i => by
      simp [deterministicAcc, sympInner_rowsum_right, sympInner_stab_rowsumSubset hT, hdet])
  have hvz : (deterministicAcc T a).z = (PauliRow.singleZ a).z := by
    have h := congrArg (· + (PauliRow.singleZ a).z) hwz
    simpa only [rowsum_z, Cslib.BitString.add_cancel_right, zero_add] using h
  ext j
  · simpa [rowsum_x] using congrFun hwx j
  · exact congrFun hvz j
  · rfl

/-- Random-branch measurement update of a tableau `T` on qubit `a` using pivot stabilizer `p`
(satisfying `(T.stab p).x a = true`) and measurement outcome `outcome : Bool`. -/
@[expose] def measureUpdateRandom (T : Tableau n) (a p : Fin n) (outcome : Bool) : Tableau n where
  destab i :=
    if i = p then T.stab p
    else if (T.destab i).x a then rowsum (T.destab i) (T.stab p)
    else T.destab i
  stab i :=
    if i = p then PauliRow.singleZSign a outcome
    else if (T.stab i).x a then rowsum (T.stab i) (T.stab p)
    else T.stab i

/-- The random-branch measurement update preserves tableau validity whenever
`(T.stab p).x a = true`. -/
theorem measureUpdateRandom_isValid {T : Tableau n} {a p : Fin n} (outcome : Bool)
    (hT : T.IsValid) (hp : (T.stab p).x a = true) :
    (measureUpdateRandom T a p outcome).IsValid where
  destab_comm i j := by
    simp only [measureUpdateRandom]
    split_ifs <;>
      simp [sympInner_rowsum_left, sympInner_rowsum_right, sympInner_comm (T.stab p),
        hT.destab_stab, hT.destab_comm, *]
  stab_comm i j := by
    simp only [measureUpdateRandom]
    split_ifs <;>
      simp [sympInner_rowsum_left, sympInner_rowsum_right,
        sympInner_comm (PauliRow.singleZSign a outcome), hT.stab_comm, *]
  destab_stab i j := by
    simp only [measureUpdateRandom]
    split_ifs <;>
      simp [sympInner_rowsum_left, sympInner_rowsum_right, hT.destab_stab, hT.stab_comm,
        eq_comm (a := p), *]

end Cslib.Quantum.GottesmanKnill
