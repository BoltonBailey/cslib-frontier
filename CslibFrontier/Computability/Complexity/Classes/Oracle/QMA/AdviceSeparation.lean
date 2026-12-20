/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.Oracle.QMA.Advice
import CslibFrontier.Computability.Complexity.Classes.Oracle.Diagonal
import CslibFrontier.Computability.Complexity.Classes.Oracle.QMA.PhaseConcentration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import CslibFrontier.Tactic.LinarithCast

/-!
# Aaronson–Kuperberg Quantum Advice Separation (`BQP^U/qpoly ⊄ QCMA^U/poly`)

Constructs a single non-unary block-reflection unitary oracle `U : Cslib.Quantum.UnitaryOracle`
(`Cslib.Quantum.IsBlockReflectionOracle U`) whose canonical language
`Cslib.Quantum.unitaryBlockMarkedLanguage U` lies simultaneously in
`BQPWithUnitaryOracleQPoly U encBits` (`BQP^U/qpoly`) and `QMAWithUnitaryOracle U encBits`
(`QMA^U`), yet outside `QCMAWithUnitaryOraclePoly U encBits` (`QCMA^U/poly`), following
[Aaronson and Kuperberg][AaronsonKuperberg2007].

## Why a non-unary block-reflection oracle is required

Every unary (tally) language `L ⊆ {1^n}` lies in `P/1 ⊆ BQP^U/poly ⊆ QCMA^U/poly` via a single
classical advice bit per input length, so the unary marked-state language `unitaryMarkedLanguage U`
cannot separate `BQP^U/qpoly` from `BQP^U/poly` or `QCMA^U/poly`. Instead, at each input length
`n ≥ 1`, a secret Boolean predicate `g : (Fin n → Bool) → Bool` and unit state `ψ : Qubits n`
define the `(2 * n)`-qubit block-diagonal reflection unitary
`Cslib.Quantum.blockReflectGate g ψ hψ`, acting on `|x, z⟩` as `|x⟩ ⊗ R_ψ |z⟩` when `g x = true`
and as the identity `|x, z⟩` when `g x = false`.

## Proof outline

1. **Block-reflection BBBV hybrid bound:**
   Because `blockReflectGate g ψ hψ` is block-diagonal in the first `n` control qubits, any
   uncontrolled or controlled (forward or inverse) query on `2 * n` qubits perturbs a state `φ` by
   at most `2 √(queryWeight A_tgt ψ φ)`, where `A_tgt` selects the second `n` target wires,
   uniformly in `g`. Telescoping along the base `V`-trajectory (`V (2 * n) = 1`) yields the BBBV
   hybrid inequality of [Bennett, Bernstein, Brassard and Vazirani][BBBV1997].
2. **Phase concentration:**
   Combining the block-reflection hybrid bound with
   `Cslib.Quantum.exists_phaseState_forall_lt_of_sq_le_queryWeight` and union-bounding over any
   finite family `ι` of cardinality `≤ 2 ^ M` shows that whenever
   `32 * T ^ 2 * (M + 1) < ε ^ 2 * 2 ^ n`, some Boolean phase state `phaseState f` shifts
   acceptance probabilities by `< ε` across all `i : ι`.
3. **1-query `BQP^U/qpoly` and `QMA^U` verifier:**
   Uses one controlled `U_{2n}` phase-kickback query on wires `0, …, 2n - 1` controlled by qubit
   `2n`, achieving exact completeness `1` with the length-dependent `n`-qubit state `ψ_n` and exact
   soundness `0` for every witness when `g x = false` or `x = []`.
4. **Stage diagonalization:** Applying `Cslib.Complexity.exists_forall_of_blocks` over
   `UniformUnitaryOracleVerifierFamily`, at a stage for `V` with protected bound `m` we pick
   `n ≥ 1` with `m < 2 * n`, `W_n + 1 ≤ 2 ^ n`, and `1152 * T_n ^ 2 * (2 * W_n + 2) < 2 ^ n`, and
   pick `W_n + 1` distinct length-`n` inputs. Since `∑_{a=0}^{W_n} 2^a = 2^{W_n + 1} - 1 <
   2^{W_n + 1}`, pigeonhole gives a predicate `g` disagreeing with the base-oracle `1 / 2`-threshold
   behavior of `V` for every advice length `a ≤ W_n` and every classical advice string
   `s : Fin a → Bool`. Applying phase concentration at `ε = 1 / 6` across all
   `(W_n + 1) * 2^{W_n} ≤ 2^{2 * W_n + 1}` pairs `(inp i, z)` defeats every `(a, s)` simultaneously.

## Main definitions

* `Cslib.Quantum.leftHalf`, `Cslib.Quantum.rightHalf`, `Cslib.Quantum.blockPair`,
  `Cslib.Quantum.blockReflectGate`: `(2 * n)`-qubit block-diagonal Householder reflection
  controlled by a Boolean predicate `g`.
* `Cslib.Quantum.IsBlockReflectionOracle`, `Cslib.Quantum.unitaryBlockMarkedLanguage`:
  block-reflection oracles and their canonical language.

## Main results

* `Cslib.Quantum.mem_unitaryBlockMarkedLanguage_iff`: canonical membership characterization.
* `Cslib.Complexity.unitaryBlockMarkedLanguage_mem_BQPWithUnitaryOracleQPoly`,
  `Cslib.Complexity.unitaryBlockMarkedLanguage_mem_QMAWithUnitaryOracle`: 1-query upper bounds.
* `Cslib.Complexity.exists_blockReflectionOracle_advice_and_proof_separation`: single
  block-reflection oracle separating `BQP^U/qpoly` and `QMA^U` from `QCMA^U/poly`.
* `Cslib.Complexity.exists_BQPWithUnitaryOraclePoly_ssubset_QPoly`: `∃ U, BQP^U/poly ⊂ BQP^U/qpoly`.
* `Cslib.Complexity.exists_simultaneous_advice_and_proof_separations`: single unitary oracle
  witnessing `BQP^U/poly ⊂ BQP^U/qpoly`, `QCMA^U ⊂ QMA^U`, and `BQP^U/qpoly ⊄ QCMA^U/poly`
  [Aaronson and Kuperberg][AaronsonKuperberg2007].

## References

* [S. Aaronson, G. Kuperberg, *Quantum Versus Classical Proofs and Advice*][AaronsonKuperberg2007]
* [C. H. Bennett, E. Bernstein, G. Brassard, U. Vazirani, *Strengths and Weaknesses of Quantum
  Computing*][BBBV1997]
-/

public section

namespace Cslib.Quantum

open Finset Matrix Turing.MultiTapeTM

/-! ### Splitting `(2 * n)`-bit strings and block-diagonal Householder reflections -/

/-- First `n` bits of a `(2 * n)`-bit string. -/
@[expose] def leftHalf {n : ℕ} (u : Fin (2 * n) → Bool) : Fin n → Bool :=
  fun i => u ⟨i.val, by omega⟩

/-- Second `n` bits of a `(2 * n)`-bit string. -/
@[expose] def rightHalf {n : ℕ} (u : Fin (2 * n) → Bool) : Fin n → Bool :=
  fun i => u ⟨n + i.val, by omega⟩

/-- Concatenate two `n`-bit strings into a `(2 * n)`-bit string. -/
@[expose] def blockPair {n : ℕ} (x z : Fin n → Bool) : Fin (2 * n) → Bool :=
  Fin.append x z ∘ Fin.cast (two_mul n)

@[simp] theorem leftHalf_blockPair {n : ℕ} (x z : Fin n → Bool) :
    leftHalf (blockPair x z) = x := by
  funext i
  have hcast : Fin.cast (two_mul n) ⟨i.val, by omega⟩ = Fin.castAdd n i := Fin.ext rfl
  simp only [leftHalf, blockPair, Function.comp_apply, hcast, Fin.append_left]

@[simp] theorem rightHalf_blockPair {n : ℕ} (x z : Fin n → Bool) :
    rightHalf (blockPair x z) = z := by
  funext i
  have hcast : Fin.cast (two_mul n) ⟨n + i.val, by omega⟩ = Fin.natAdd n i := Fin.ext rfl
  simp only [rightHalf, blockPair, Function.comp_apply, hcast, Fin.append_right]

@[simp] theorem blockPair_leftHalf_rightHalf {n : ℕ} (u : Fin (2 * n) → Bool) :
    blockPair (leftHalf u) (rightHalf u) = u := by
  funext j
  by_cases hj : j.val < n
  · have hcast : Fin.cast (two_mul n) j = Fin.castAdd n ⟨j.val, hj⟩ := Fin.ext rfl
    simp only [blockPair, Function.comp_apply, hcast, Fin.append_left, leftHalf, Fin.eta]
  · have hcast : Fin.cast (two_mul n) j = Fin.natAdd n ⟨j.val - n, by omega⟩ :=
      Fin.ext (by dsimp only [Fin.cast, Fin.natAdd]; omega)
    simp only [blockPair, Function.comp_apply, hcast, Fin.append_right, rightHalf]
    exact congrArg u (Fin.ext (by dsimp only; omega))

private def blockPairEquiv (n : ℕ) : (Fin n → Bool) × (Fin n → Bool) ≃ (Fin (2 * n) → Bool) where
  toFun p := blockPair p.1 p.2
  invFun u := (leftHalf u, rightHalf u)
  left_inv p := Prod.ext (leftHalf_blockPair p.1 p.2) (rightHalf_blockPair p.1 p.2)
  right_inv u := blockPair_leftHalf_rightHalf u

/-- Matrix entries of the `(2 * n)`-qubit block-diagonal reflection unitary acting as `R_ψ` on the
second `n` qubits when `g` holds on the first `n` qubits, and as the identity otherwise. -/
private noncomputable def blockReflectMatrix {n : ℕ} (g : (Fin n → Bool) → Bool)
    (ψ : Qubits n) (hψ : ‖ψ‖ = 1) : Matrix (Fin (2 * n) → Bool) (Fin (2 * n) → Bool) ℂ :=
  fun y x =>
    if leftHalf y ≠ leftHalf x then 0
    else if g (leftHalf x) = false then (if y = x then 1 else 0)
    else (reflectGate ψ hψ : Matrix _ _ ℂ) (rightHalf y) (rightHalf x)

private theorem reflectGate_conjTranspose {n : ℕ} {ψ : Qubits n} (hψ : ‖ψ‖ = 1) :
    (reflectGate ψ hψ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ =
      (reflectGate ψ hψ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :=
  congrArg Subtype.val (reflectGate_inv ψ hψ)

private theorem reflectGate_mul_self {n : ℕ} {ψ : Qubits n} (hψ : ‖ψ‖ = 1) :
    (reflectGate ψ hψ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) *
      (reflectGate ψ hψ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = 1 := by
  simpa only [reflectGate_inv, Submonoid.coe_mul, Submonoid.coe_one] using
    congrArg Subtype.val (mul_inv_cancel (reflectGate ψ hψ))

private theorem blockReflectMatrix_conjTranspose {n : ℕ} (g : (Fin n → Bool) → Bool)
    {ψ : Qubits n} (hψ : ‖ψ‖ = 1) :
    (blockReflectMatrix g ψ hψ)ᴴ = blockReflectMatrix g ψ hψ := by
  ext y x
  simp only [conjTranspose_apply, blockReflectMatrix]
  by_cases hl : leftHalf y = leftHalf x
  · rw [ite_eq_right (not_not.mpr hl.symm), ite_eq_right (not_not.mpr hl), hl]
    cases g (leftHalf x)
    · by_cases hyx : y = x <;> simp [hyx, eq_comm]
    · simpa only [Bool.true_eq_false, ↓reduceIte, conjTranspose_apply] using
        congrFun (congrFun (reflectGate_conjTranspose hψ) (rightHalf y)) (rightHalf x)
  · simp [hl, Ne.symm hl]

private theorem blockReflectMatrix_mul_self {n : ℕ} (g : (Fin n → Bool) → Bool)
    {ψ : Qubits n} (hψ : ‖ψ‖ = 1) :
    blockReflectMatrix g ψ hψ * blockReflectMatrix g ψ hψ = 1 := by
  ext y x
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hl : leftHalf y = leftHalf x
  · cases hg : g (leftHalf x)
    · rw [Finset.sum_eq_single x]
      · by_cases hyx : y = x <;> simp [blockReflectMatrix, hl, hg, hyx]
      · intro z _ hzx
        by_cases hlz : leftHalf z = leftHalf x <;> simp [blockReflectMatrix, hlz, hg, hzx]
      · simp
    · have hsum :
          ∑ z : Fin (2 * n) → Bool,
              blockReflectMatrix g ψ hψ y z * blockReflectMatrix g ψ hψ z x =
            ∑ w : Fin n → Bool,
              (reflectGate ψ hψ : Matrix _ _ ℂ) (rightHalf y) w *
                (reflectGate ψ hψ : Matrix _ _ ℂ) w (rightHalf x) := by
        rw [← Fintype.sum_equiv (blockPairEquiv n) _ _ (fun _ => rfl), Fintype.sum_prod_type,
          Finset.sum_eq_single (leftHalf x)]
        · exact Finset.sum_congr rfl fun w _ => by
            simp [blockReflectMatrix, blockPairEquiv, hl, hg]
        · intro u _ hux
          exact Finset.sum_eq_zero fun w _ => by simp [blockReflectMatrix, blockPairEquiv, hux]
        · simp
      rw [hsum, ← Matrix.mul_apply, reflectGate_mul_self hψ, Matrix.one_apply]
      by_cases hyx : y = x
      · subst hyx
        simp
      · have hryx : rightHalf y ≠ rightHalf x := fun hreq => hyx <| by
          rw [← blockPair_leftHalf_rightHalf y, ← blockPair_leftHalf_rightHalf x, hl, hreq]
        simp [hyx, hryx]
  · rw [ite_eq_right fun h => hl (congrArg leftHalf h)]
    refine Finset.sum_eq_zero fun z _ => ?_
    by_cases hyz : leftHalf y = leftHalf z
    · simp [blockReflectMatrix, hyz ▸ hl]
    · simp [blockReflectMatrix, hyz]

/-- The `(2 * n)`-qubit **block-diagonal Householder reflection gate** acting on `|x, z⟩` as
`|x⟩ ⊗ R_ψ |z⟩` when `g x = true` and `|x, z⟩` when `g x = false`
[Aaronson and Kuperberg][AaronsonKuperberg2007]. -/
noncomputable def blockReflectGate {n : ℕ} (g : (Fin n → Bool) → Bool)
    (ψ : Qubits n) (hψ : ‖ψ‖ = 1) : Gate (2 * n) :=
  ⟨blockReflectMatrix g ψ hψ, by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, blockReflectMatrix_conjTranspose,
      blockReflectMatrix_mul_self g hψ]⟩

@[simp] theorem blockReflectGate_apply {n : ℕ} (g : (Fin n → Bool) → Bool)
    (ψ : Qubits n) (hψ : ‖ψ‖ = 1) (y x : Fin (2 * n) → Bool) :
    (blockReflectGate g ψ hψ : Matrix _ _ ℂ) y x =
      if leftHalf y ≠ leftHalf x then 0
      else if g (leftHalf x) = false then (if y = x then 1 else 0)
      else (reflectGate ψ hψ : Matrix _ _ ℂ) (rightHalf y) (rightHalf x) := by
  unfold blockReflectGate blockReflectMatrix
  rfl

@[simp] theorem blockReflectGate_inv {n : ℕ} (g : (Fin n → Bool) → Bool)
    (ψ : Qubits n) (hψ : ‖ψ‖ = 1) :
    (blockReflectGate g ψ hψ)⁻¹ = blockReflectGate g ψ hψ :=
  inv_eq_of_mul_eq_one_right (Subtype.ext (blockReflectMatrix_mul_self g hψ))

theorem blockReflectGate_const_false {n : ℕ} (ψ : Qubits n) (hψ : ‖ψ‖ = 1) :
    blockReflectGate (fun _ => false) ψ hψ = 1 := by
  apply Subtype.ext
  ext y x
  simp only [blockReflectGate_apply, Submonoid.coe_one, Matrix.one_apply, ↓reduceIte]
  by_cases hyx : y = x
  · subst hyx
    simp
  · by_cases hl : leftHalf y = leftHalf x
    · simp [hl, hyx]
    · simp [hl, hyx]

/-- Action of `blockReflectGate g ψ hψ` on a computational basis state `ket (blockPair x z)`. -/
private theorem unitaryEquiv_blockReflectGate_append {n : ℕ} (g : (Fin n → Bool) → Bool)
    (ψ : Qubits n) (hψ : ‖ψ‖ = 1) (x z : Fin n → Bool) (u : Fin (2 * n) → Bool) :
    (unitaryEquiv (blockReflectGate g ψ hψ) (ket (blockPair x z))).ofLp u =
      if leftHalf u ≠ x then 0
      else if g x = false then (if u = blockPair x z then 1 else 0)
      else (unitaryEquiv (reflectGate ψ hψ) (ket z)).ofLp (rightHalf u) := by
  rw [unitaryEquiv_apply, mulVec, dotProduct, Finset.sum_eq_single (blockPair x z)]
  · rw [ket_apply, ite_eq_left rfl, mul_one, blockReflectGate_apply, leftHalf_blockPair,
      rightHalf_blockPair]
    by_cases hl : leftHalf u ≠ x
    · rw [ite_eq_left hl, ite_eq_left hl]
    · rw [ite_eq_right hl, ite_eq_right hl]
      by_cases hgx : g x = false
      · rw [ite_eq_left hgx, ite_eq_left hgx]
      · rw [ite_eq_right hgx, ite_eq_right hgx, unitaryEquiv_apply, mulVec, dotProduct,
          Finset.sum_eq_single z]
        · simp [ket_apply]
        · intro w _ hwz
          simp [ket_apply, hwz]
        · simp
  · intro w _ hw
    simp [ket_apply, hw]
  · simp

/-- Replace arity `2 * n` of a unitary oracle `V` by `blockReflectGate g ψ hψ`. -/
private noncomputable def plantBlockReflection (V : UnitaryOracle) (n : ℕ)
    (g : (Fin n → Bool) → Bool) (ψ : Qubits n) (hψ : ‖ψ‖ = 1) : UnitaryOracle :=
  fun k => if h : k = 2 * n then h ▸ blockReflectGate g ψ hψ else V k

private theorem plantBlockReflection_self (V : UnitaryOracle) (n : ℕ)
    (g : (Fin n → Bool) → Bool) (ψ : Qubits n) (hψ : ‖ψ‖ = 1) :
    plantBlockReflection V n g ψ hψ (2 * n) = blockReflectGate g ψ hψ := by
  simp [plantBlockReflection]

private theorem plantBlockReflection_ne (V : UnitaryOracle) {n k : ℕ}
    (g : (Fin n → Bool) → Bool) (ψ : Qubits n) (hψ : ‖ψ‖ = 1) (h : k ≠ 2 * n) :
    plantBlockReflection V n g ψ hψ k = V k := by
  simp [plantBlockReflection, h]

/-- A unitary oracle `U` is a **block-reflection oracle** if every even arity `2 * n` (`n ≥ 1`) is
a block-diagonal Householder reflection `blockReflectGate g ψ hψ`, and arity `0` and all odd
arities act as the identity. -/
@[expose] def IsBlockReflectionOracle (U : UnitaryOracle) : Prop :=
  (∀ n : ℕ, 1 ≤ n →
    ∃ (g : (Fin n → Bool) → Bool) (ψ : Qubits n) (hψ : ‖ψ‖ = 1),
      U (2 * n) = blockReflectGate g ψ hψ) ∧
  (∀ r : ℕ, r = 0 ∨ r % 2 = 1 → U r = 1)

/-- Canonical non-unary language determined solely by a unitary oracle `U`: a nonempty string `x`
of length `n ≥ 1` belongs to `unitaryBlockMarkedLanguage U` iff `U (2 * n)` acts nontrivially on
the `|x⟩`-block `|x, z⟩` for some `z : Fin n → Bool`. -/
@[expose] def unitaryBlockMarkedLanguage (U : UnitaryOracle) : Set (List Bool) :=
  {x | 1 ≤ x.length ∧
    ∃ z : Fin x.length → Bool,
      unitaryEquiv (U (2 * x.length))
        (ket (blockPair (fun i : Fin x.length => x[i.val]) z)) ≠
      ket (blockPair (fun i : Fin x.length => x[i.val]) z)}

/-- When `U (2 * n) = blockReflectGate g ψ hψ`, membership of a length-`n` string `x` (`n ≥ 1`) in
`unitaryBlockMarkedLanguage U` coincides with `g x = true`. -/
theorem mem_unitaryBlockMarkedLanguage_iff {U : UnitaryOracle} {n : ℕ} (hn : 1 ≤ n)
    {g : (Fin n → Bool) → Bool} {ψ : Qubits n} (hψ : ‖ψ‖ = 1)
    (hUn : U (2 * n) = blockReflectGate g ψ hψ)
    (x : List Bool) (hx : x.length = n) :
    x ∈ unitaryBlockMarkedLanguage U ↔ g (fun i : Fin n => x[i.val]'(by omega)) = true := by
  subst hx
  set xv : Fin x.length → Bool := fun i => x[i.val]
  constructor
  · rintro ⟨_, z, hne⟩
    by_contra hgf
    have hfalse : g xv = false := Bool.eq_false_iff.mpr hgf
    apply hne
    rw [hUn]
    ext u
    rw [unitaryEquiv_blockReflectGate_append g ψ hψ xv z u, ket_apply]
    by_cases hl : leftHalf u ≠ xv
    · rw [ite_eq_left hl]
      have hne_u : u ≠ blockPair xv z := fun h => hl (by rw [h, leftHalf_blockPair])
      rw [ite_eq_right hne_u]
    · rw [ite_eq_right hl, ite_eq_left hfalse]
  · intro hgt
    refine ⟨hn, ?_⟩
    have hex : ∃ z : Fin x.length → Bool, ψ.ofLp z ≠ 0 := by
      by_contra hall
      push Not at hall
      have hsq : ‖ψ‖ ^ 2 = 0 := by
        rw [EuclideanSpace.norm_sq_eq]
        exact Finset.sum_eq_zero fun z _ => by rw [hall z, norm_zero, zero_pow two_ne_zero]
      rw [hψ, one_pow] at hsq
      norm_num at hsq
    obtain ⟨z, hz⟩ := hex
    refine ⟨z, ?_⟩
    rw [hUn]
    intro heq
    have hpt := congrArg (fun v : Qubits (2 * x.length) => v.ofLp (blockPair xv z)) heq
    rw [unitaryEquiv_blockReflectGate_append g ψ hψ xv z (blockPair xv z),
      leftHalf_blockPair, rightHalf_blockPair, ite_eq_right (not_not.mpr rfl),
      hgt, ite_eq_right (by decide : ¬(true = false)), unitaryEquiv_reflectGate,
      WithLp.ofLp_sub, Pi.sub_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      ket_apply, ket_apply, ite_eq_left rfl, ite_eq_left rfl] at hpt
    have hinner : inner ℂ ψ (ket z) = star (ψ.ofLp z) := by
      rw [PiLp.inner_apply, Finset.sum_eq_single z]
      · simp [ket_apply]
      · intro w _ hwz; simp [ket_apply, hwz]
      · intro hm; exact absurd (mem_univ z) hm
    rw [hinner] at hpt
    have hzero : (2 : ℂ) * star (ψ.ofLp z) * ψ.ofLp z = 0 := by
      linear_combination -hpt
    have hprod : star (ψ.ofLp z) * ψ.ofLp z = 0 := by
      rcases mul_eq_zero.mp hzero with h2 | h2
      · rcases mul_eq_zero.mp h2 with h2' | h2'
        · norm_num at h2'
        · rw [h2', zero_mul]
      · rw [h2, mul_zero]
    rcases mul_eq_zero.mp hprod with hs | hs
    · exact hz (star_eq_zero.mp hs)
    · exact hz hs

/-! ### Single-step block-reflection perturbation and BBBV hybrid bound -/

/-- The first `n` (predicate-control) wires of a `(2 * n)`-wire placement `A`. -/
private def sourceHalfEmb {n W : ℕ} (A : Fin (2 * n) ↪ Fin W) : Fin n ↪ Fin W where
  toFun i := A ⟨i.val, by omega⟩
  inj' i j h := Fin.ext (by
    have := congrArg Fin.val (A.injective h)
    dsimp only at this
    exact this)

/-- The second `n` (reflection-target) wires of a `(2 * n)`-wire placement `A`. -/
private def targetHalfEmb {n W : ℕ} (A : Fin (2 * n) ↪ Fin W) : Fin n ↪ Fin W where
  toFun i := A ⟨n + i.val, by omega⟩
  inj' i j h := Fin.ext (by
    have := congrArg Fin.val (A.injective h)
    dsimp only at this
    omega)

private theorem sourceHalfEmb_not_mem_targetHalfEmb {n W : ℕ} (A : Fin (2 * n) ↪ Fin W)
    (i : Fin n) : ¬∃ j : Fin n, targetHalfEmb A j = sourceHalfEmb A i := by
  rintro ⟨j, hj⟩
  have := congrArg Fin.val (A.injective hj)
  dsimp only at this
  omega

/-- Extract the `n`-bit control prefix on `sourceHalfEmb A` from a workspace slice `r` off
`targetHalfEmb A`. -/
private def inputOfSlice {n W : ℕ} (A : Fin (2 * n) ↪ Fin W)
    (r : {j // ¬∃ i, targetHalfEmb A i = j} → Bool) : Fin n → Bool :=
  fun i => r ⟨sourceHalfEmb A i, sourceHalfEmb_not_mem_targetHalfEmb A i⟩

private theorem leftHalf_splitEquiv_symm {n W : ℕ} (A : Fin (2 * n) ↪ Fin W)
    (z : Fin n → Bool) (r : {j // ¬∃ i, targetHalfEmb A i = j} → Bool) :
    leftHalf ((splitEquiv (targetHalfEmb A)).symm (z, r) ∘ A) = inputOfSlice A r := by
  funext i
  exact splitEquiv_symm_apply_of_not (targetHalfEmb A) z r (sourceHalfEmb A i)
    (sourceHalfEmb_not_mem_targetHalfEmb A i)

private theorem rightHalf_splitEquiv_symm {n W : ℕ} (A : Fin (2 * n) ↪ Fin W)
    (z : Fin n → Bool) (r : {j // ¬∃ i, targetHalfEmb A i = j} → Bool) :
    rightHalf ((splitEquiv (targetHalfEmb A)).symm (z, r) ∘ A) = z := by
  funext i
  exact splitEquiv_symm_apply_wire (targetHalfEmb A) z r i

private theorem norm_place_blockReflectGate_sub_sq_le {n W : ℕ} (A : Fin (2 * n) ↪ Fin W)
    (g : (Fin n → Bool) → Bool) (ψ : Qubits n) (hψ : ‖ψ‖ = 1) (φ : Qubits W) :
    ‖unitaryEquiv (place A (blockReflectGate g ψ hψ)) φ - φ‖ ^ 2 ≤
      4 * queryWeight (targetHalfEmb A) ψ φ := by
  set At := targetHalfEmb A
  refine norm_sq_sub_le_of_slice_reflect At (place A (blockReflectGate g ψ hψ))
    (fun r => g (inputOfSlice A r) = true) ψ hψ φ fun z z' r => ?_
  set u := (splitEquiv At).symm (z, r)
  set v := (splitEquiv At).symm (z', r)
  have hoff : ∀ q, (¬∃ k, A k = q) → u q = v q := fun q hq => by
    have hqt : ¬∃ i, At i = q := fun ⟨i, hi⟩ => hq ⟨⟨n + i.val, by omega⟩, hi⟩
    simp only [u, v, splitEquiv_symm_apply_of_not At z r q hqt,
      splitEquiv_symm_apply_of_not At z' r q hqt]
  rw [place_apply, ite_eq_left hoff, blockReflectGate_apply,
    leftHalf_splitEquiv_symm A z r, leftHalf_splitEquiv_symm A z' r,
    rightHalf_splitEquiv_symm A z r, rightHalf_splitEquiv_symm A z' r,
    ite_eq_right (not_not.mpr rfl)]
  cases g (inputOfSlice A r)
  · simp only [↓reduceIte, Bool.false_eq_true]
    by_cases hzz : z = z'
    · subst hzz
      simp [u, v]
    · have huv : u ∘ A ≠ v ∘ A := fun h =>
        hzz (by rw [← rightHalf_splitEquiv_symm A z r, ← rightHalf_splitEquiv_symm A z' r, h])
      simp [hzz, huv]
  · simp only [Bool.true_eq_false, ↓reduceIte]

/-- **Squared acceptance-probability BBBV hybrid bound for block reflections**: for any well-formed
unitary-oracle circuit on `W` qubits making `T = codes.queryCountAt (2 * n)` queries at arity
`2 * n`, there exist `T` `n`-qubit wire embeddings `A` and unit states `φ` along the base
`V`-trajectory (independent of `g` and `ψ`) such that for every predicate `g` and unit `ψ`,
`(p_{U} - p_{V})² ≤ 4 T ∑_{t : Fin T} queryWeight (A t) ψ (φ t)`. -/
private theorem exists_querySteps_sq_acceptProb_plantBlockReflection_sub_le {W n : ℕ}
    {V : UnitaryOracle}
    (hVn : V (2 * n) = 1) (codes : UnitaryOracleCircuit) (hcodes : ∀ g ∈ codes, g.WellFormed W)
    (φ₀ : Qubits W) (hφ₀ : ‖φ₀‖ = 1) :
    ∃ (A : Fin (codes.queryCountAt (2 * n)) → (Fin n ↪ Fin W))
      (φ : Fin (codes.queryCountAt (2 * n)) → Qubits W),
      (∀ t, ‖φ t‖ = 1) ∧
      ∀ (g : (Fin n → Bool) → Bool) (ψ : Qubits n) (hψ : ‖ψ‖ = 1),
        (measureProb
            ((UnitaryOracleCircuit.toCircuit W (plantBlockReflection V n g ψ hψ) codes).eval φ₀)
            (accepting W) -
          measureProb ((UnitaryOracleCircuit.toCircuit W V codes).eval φ₀) (accepting W)) ^ 2 ≤
          4 * (codes.queryCountAt (2 * n) : ℝ) *
            ∑ t : Fin (codes.queryCountAt (2 * n)), queryWeight (A t) ψ (φ t) := by
  obtain ⟨A, φ, hnorm, hbound⟩ :=
    exists_querySteps_sq_measureProb_sub_le hVn codes hcodes φ₀ hφ₀
  refine ⟨fun t => targetHalfEmb (A t), φ, hnorm, fun g ψ hψ => ?_⟩
  refine (hbound (plantBlockReflection V n g ψ hψ)
    (fun _ hk => plantBlockReflection_ne V g ψ hψ hk) (accepting W)).trans ?_
  rw [mul_comm (4 : ℝ), mul_assoc]
  gcongr
  rw [Finset.mul_sum]
  gcongr with t
  rw [plantBlockReflection_self]
  exact norm_place_blockReflectGate_sub_sq_le (A t) g ψ hψ (φ t)

/-! ### Phase concentration for block reflections -/

/-- **Phase concentration for block reflections**: given `V (2 * n) = 1`, a predicate
`g : (Fin n → Bool) → Bool`, a finite index set `ι` of cardinality `≤ 2 ^ M`, a family of unit
initial states `init : ι → Qubits W`, and `ε > 0` with
`32 * T ^ 2 * (M + 1) < ε ^ 2 * 2 ^ n` (`T = codes.queryCountAt (2 * n)`), there exists a Boolean
phase state `phaseState f` whose planted block reflection shifts the acceptance probability by
strictly less than `ε` for every `i : ι`. -/
private theorem exists_phaseState_forall_blockReflection_acceptProb_close {W n M : ℕ} {ι : Type*}
    [Fintype ι] {V : UnitaryOracle} (hVn : V (2 * n) = 1) (codes : UnitaryOracleCircuit)
    (hcodes : ∀ g ∈ codes, g.WellFormed W) (g : (Fin n → Bool) → Bool)
    (hcard : Fintype.card ι ≤ 2 ^ M) (init : ι → Qubits W) (hinit : ∀ i, ‖init i‖ = 1)
    {ε : ℝ} (hε : 0 < ε)
    (hparam : 32 * (codes.queryCountAt (2 * n) : ℝ) ^ 2 * (M + 1 : ℝ) < ε ^ 2 * (2 : ℝ) ^ n) :
    ∃ f : (Fin n → Bool) → Bool,
      ∀ i : ι,
        |measureProb ((UnitaryOracleCircuit.toCircuit W
              (plantBlockReflection V n g (phaseState f) (norm_phaseState f)) codes).eval
                (init i))
            (accepting W) -
          measureProb ((UnitaryOracleCircuit.toCircuit W V codes).eval (init i)) (accepting W)| <
          ε := by
  by_cases hT0 : codes.queryCountAt (2 * n) = 0
  · refine ⟨fun _ => false, fun i => ?_⟩
    have hnoq : ∀ q, UnitaryOracleGateCode.query q ∈ codes → q.wires.length ≠ 2 * n := by
      intro q hq hlen
      have hpos : 0 < codes.queryCountAt (2 * n) := by
        rw [UnitaryOracleCircuit.queryCountAt, List.countP_pos_iff]
        exact ⟨.query q, hq, by simp [UnitaryOracleGateCode.isQueryAt, hlen]⟩
      omega
    have hcirc :
        UnitaryOracleCircuit.toCircuit W
            (plantBlockReflection V n g (phaseState fun _ => false) (norm_phaseState _)) codes =
          UnitaryOracleCircuit.toCircuit W V codes :=
      UnitaryOracleCircuit.toCircuit_congr fun q hq =>
        plantBlockReflection_ne V g _ _ (hnoq q hq)
    rw [hcirc, sub_self, abs_zero]
    exact hε
  · refine exists_phaseState_forall_lt_of_sq_le_queryWeight (W := W) (Nat.pos_of_ne_zero hT0)
      hcard _ (fun i => ?_) hε hparam
    obtain ⟨A, φ, hnorm, hbound⟩ :=
      exists_querySteps_sq_acceptProb_plantBlockReflection_sub_le hVn codes hcodes
        (init i) (hinit i)
    exact ⟨A, φ, hnorm, fun f => by
      rw [sq_abs]
      exact hbound g (phaseState f) (norm_phaseState f)⟩

/-! ### 1-Query `blockMarkedStateVerifier` for `BQP^U/qpoly` and `QMA^U` -/

private def blockVerifierInstructions (n : ℕ) : UnitaryOracleCircuit :=
  hadamardTestCodes (2 * n) (List.range (2 * n)) ++
    (GateCode.swapWireCodes 0 (2 * n)).map fun g => .gate ⟨false, g⟩

private def blockVerifierDesc (ℓ : ℕ) : UnitaryOracleCircuitDescription :=
  if ℓ = 0 then
    { width := 1, witnessLength := 0, instructions := [] }
  else
    { width := 2 * ℓ + 1, witnessLength := ℓ, instructions := blockVerifierInstructions ℓ }

private theorem blockQuery_wellFormed (n : ℕ) :
    (UnitaryOracleQueryCode.mk false (some (2 * n)) (List.range (2 * n))).WellFormed
      (2 * n + 1) := by
  refine ⟨List.nodup_range, fun w hw => by rw [List.mem_range] at hw; omega, fun c hc => ?_⟩
  cases hc
  exact ⟨by omega, fun hmem => by rw [List.mem_range] at hmem; omega⟩

private theorem blockVerifierDesc_wellFormed (ℓ : ℕ) : (blockVerifierDesc ℓ).WellFormed ℓ := by
  unfold blockVerifierDesc
  split_ifs with h0
  · subst h0
    exact ⟨by dsimp only; omega, by dsimp only; omega, fun _ h => by cases h⟩
  · refine ⟨by dsimp only; omega, by dsimp only; omega, fun g hg => ?_⟩
    dsimp only at hg ⊢
    unfold blockVerifierInstructions at hg
    rcases List.mem_append.mp hg with hg1 | hg2
    · exact wellFormed_hadamardTestCodes (blockQuery_wellFormed ℓ) g hg1
    · obtain ⟨gc, hgc, rfl⟩ := List.mem_map.mp hg2
      exact (GateCode.isClassical_swapWireCodes (by omega) (by omega) (by omega) gc hgc).2

/-- **1-query polynomial-time uniform verifier family** for `unitaryBlockMarkedLanguage U`: on
inputs of length `n ≥ 1`, applies `H(2n)`, controlled-`U_{2n}` on wires `0, …, 2n - 1` controlled
by qubit `2n`, `H(2n)`, and `SWAP(0, 2n)`. -/
private def blockMarkedStateVerifier : UniformUnitaryOracleVerifierFamily where
  description := blockVerifierDesc
  computableInPolyTime_description := by
    open scoped UnitaryOracleCircuitDescription UnitaryOracleQueryCode in
    have hswap : ComputableInPolyTime (fun n : ℕ => GateCode.swapWireCodes 0 (2 * n))
        encUnary (encList encGateCode) := by
      unfold GateCode.swapWireCodes
      fun_prop
    have hmid : ComputableInPolyTime
        (fun n : ℕ => hadamardTestCodes (2 * n) (List.range (2 * n)))
        encUnary (encList encUnitaryOracleGateCode) := by
      unfold hadamardTestCodes
      fun_prop
    have hinst : ComputableInPolyTime blockVerifierInstructions encUnary
        (encList encUnitaryOracleGateCode) := by
      unfold blockVerifierInstructions
      fun_prop
    have hcond : ComputableInPolyTime (fun ℓ : ℕ => decide (ℓ = 0)) encUnary encBool :=
      (ComputableInPolyTime.unary_lt.comp
        ((ComputableInPolyTime.id' (α := ℕ)).prod (.const 1))).of_enc_eq fun ℓ =>
        congrArg encBool (by by_cases h : ℓ = 0 <;> simp [h])
    unfold blockVerifierDesc
    exact ComputableInPolyTime.ite_decide hcond (.const _) (by fun_prop)
  wellFormed := blockVerifierDesc_wellFormed

/-- Action of uncontrolled `blockReflectGate g ψ hψ` placed on wires `0, …, 2n - 1` of a
`(2 * n + 1)`-qubit register on `embedState (blockEmb n _) (inputState W x) φ`. -/
private theorem eval_place_blockReflectGate_embedState {n : ℕ}
    (g : (Fin n → Bool) → Bool) (ψ : Qubits n) (hψ : ‖ψ‖ = 1)
    (x : List Bool) (hx : x.length = n) (φ : Qubits n) :
    let W := 2 * n + 1
    let A : Fin (2 * n) ↪ Fin W := blockEmb 0 (by omega : 0 + 2 * n ≤ W)
    let e : Fin n ↪ Fin W := blockEmb n (by omega : n + n ≤ W)
    unitaryEquiv (place A (blockReflectGate g ψ hψ)) (embedState e (inputState W x) φ) =
      embedState e (inputState W x)
        (if g (fun i : Fin n => x[i.val]'(by omega)) = true then
          unitaryEquiv (reflectGate ψ hψ) φ
        else φ) := by
  subst hx
  intro W A e
  let xv : Fin x.length → Bool := fun i => x[i.val]
  have hlow (i : Fin x.length) : inputState W x ⟨i.val, by omega⟩ = xv i := by
    have hbit := readBit_inputState (m := W) (x := x) (by omega : x.length ≤ W) i.val
    rwa [readBit_of_lt _ (by omega : i.val < W), List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem i.isLt, Option.getD_some] at hbit
  have hrt (u : Fin W → Bool) : rightHalf (u ∘ A) = u ∘ e :=
    funext fun i => congrArg u (Fin.ext (by simp only [A, e, blockEmb_apply_val]; omega))
  have hagree_iff (u : Fin W → Bool) :
      AgreeOff e u (inputState W x) ↔
        u ⟨2 * x.length, by omega⟩ = inputState W x ⟨2 * x.length, by omega⟩ ∧
        leftHalf (u ∘ A) = xv :=
    ⟨fun h => ⟨h _ fun i hi => by
          have := congrArg Fin.val hi
          simp only [e, blockEmb_apply_val] at this
          omega,
        funext fun i => (congrArg u (Fin.ext (by simp [A]))).trans
          ((h ⟨i.val, by omega⟩ fun j hj => by
            have := congrArg Fin.val hj
            simp only [e, blockEmb_apply_val] at this
            omega).trans (hlow i))⟩,
      fun ⟨h2n, hl⟩ j hj => by
        by_cases hlt : j.val < x.length
        · exact ((congrArg u (Fin.ext (by simp [A]))).symm.trans
            (congrFun hl ⟨j.val, hlt⟩)).trans (hlow ⟨j.val, hlt⟩).symm
        · by_cases hlt2 : j.val < 2 * x.length
          · exact absurd (Fin.ext (by simp only [e, blockEmb_apply_val]; omega))
              (hj ⟨j.val - x.length, by omega⟩)
          · rw [show j = ⟨2 * x.length, by omega⟩ from Fin.ext (by dsimp only; omega), h2n]⟩
  have hket (z : Fin x.length → Bool) :
      unitaryEquiv (place A (blockReflectGate g ψ hψ)) (ket (glue e z (inputState W x))) =
        embedState e (inputState W x)
          (if g xv = true then unitaryEquiv (reflectGate ψ hψ) (ket z) else ket z) := by
    set x₀ := glue e z (inputState W x)
    obtain ⟨hx2n, hxl⟩ := (hagree_iff x₀).mp (agreeOff_glue e z (inputState W x))
    have hxr : rightHalf (x₀ ∘ A) = z := (hrt x₀).trans (glue_comp e z (inputState W x))
    ext u
    have hpg := PlacedGate.eval_ket_apply ⟨2 * x.length, blockReflectGate g ψ hψ, A⟩ x₀ u
    simp only [PlacedGate.eval, PlacedGate.matrix] at hpg
    have hoff_iff : (∀ j, (¬∃ i, A i = j) → u j = x₀ j) ↔
        u ⟨2 * x.length, by omega⟩ = inputState W x ⟨2 * x.length, by omega⟩ :=
      ⟨fun h => (h ⟨2 * x.length, by omega⟩ fun ⟨i, hi⟩ => by
            have := congrArg Fin.val hi
            simp only [A, blockEmb_apply_val] at this
            omega).trans hx2n,
        fun h j hj => by
          have hj2n : j = ⟨2 * x.length, by omega⟩ := Fin.ext (by
            by_contra hne
            dsimp only at hne
            exact hj ⟨⟨j.val, by omega⟩, Fin.ext (by simp [A])⟩)
          rw [hj2n, h, hx2n]⟩
    rw [hpg, place_apply, embedState_apply, if_congr (hagree_iff u) rfl rfl,
      if_congr hoff_iff rfl rfl]
    by_cases h2n : u ⟨2 * x.length, by omega⟩ = inputState W x ⟨2 * x.length, by omega⟩
    · rw [ite_eq_left h2n, blockReflectGate_apply, hxl]
      by_cases hl : leftHalf (u ∘ A) = xv
      · rw [ite_eq_right (not_not.mpr hl)]
        simp only [h2n, hl, and_self, ↓reduceIte]
        cases hgx : g xv
        · simp only [↓reduceIte, Bool.false_eq_true, ket_apply]
          refine if_congr ⟨fun h => by rw [← hrt u, h, hxr], fun h => ?_⟩ rfl rfl
          rw [← blockPair_leftHalf_rightHalf (u ∘ A), ← blockPair_leftHalf_rightHalf (x₀ ∘ A),
            hl, hxl, hrt, hxr, h]
        · simp only [Bool.true_eq_false, ↓reduceIte, hrt, x₀, glue_comp, unitaryEquiv_apply, mulVec,
            dotProduct, ket_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ]
      · rw [ite_eq_left hl, ite_eq_right (fun h => hl h.2)]
    · rw [ite_eq_right h2n, ite_eq_right (fun h => h2n h.1)]
  rw [embedState_eq_sum, map_sum]
  simp_rw [map_smul, hket, ← map_smul (embedState e (inputState W x))]
  rw [← map_sum]
  congr 1
  split_ifs
  · simp_rw [← map_smul, ← map_sum, sum_smul_ket]
  · exact sum_smul_ket φ

private theorem measureProb_swapWireCodes_embedState {n : ℕ} (hn : 1 ≤ n)
    (s : Fin (2 * n + 1) → Bool) (φ : Qubits n) :
    let W := 2 * n + 1
    let e : Fin n ↪ Fin W := blockEmb n (by omega : n + n ≤ W)
    measureProb ((Circuit.ofCodes W (GateCode.swapWireCodes 0 (2 * n))).eval (embedState e s φ))
      (accepting W) =
      if s ⟨2 * n, by omega⟩ then ‖φ‖ ^ 2 else 0 := by
  intro W e
  have hcl := GateCode.isClassical_swapWireCodes (width := W) (by omega : 0 ≠ 2 * n)
    (by omega : 0 < W) (by omega : 2 * n < W)
  rw [Circuit.measureProb_eval_ofCodes hcl]
  have hk_disj : ∀ i : Fin n, e i ≠ ⟨2 * n, by omega⟩ := fun i hi => by
    have := congrArg Fin.val hi
    simp only [e, blockEmb_apply_val] at this
    omega
  have hbit (z : Fin W → Bool) (hz : AgreeOff e z s) :
      (GateCode.classicalRun (GateCode.swapWireCodes 0 (2 * n)) z ∈ accepting W) ↔
        s ⟨2 * n, by omega⟩ = true := by
    rw [mem_accepting (by omega : 0 < W),
      ← readBit_of_lt (GateCode.classicalRun (GateCode.swapWireCodes 0 (2 * n)) z)
        (by omega : 0 < W),
      GateCode.readBit_classicalRun_swapWireCodes (by omega : 0 ≠ 2 * n) (by omega : 0 < W)
        (by omega : 2 * n < W),
      readBit_of_lt _ (by omega : 2 * n < W), hz ⟨2 * n, by omega⟩ hk_disj]
  cases hsk : s ⟨2 * n, by omega⟩
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine Finset.sum_eq_zero fun z _ => ?_
    by_cases hz : AgreeOff e z s
    · rw [ite_eq_right (by rw [hbit z hz, hsk]; decide)]
    · simp [embedState_apply, hz]
  · simp only [↓reduceIte]
    have hsum :
        ∑ z : Fin W → Bool,
            (if GateCode.classicalRun (GateCode.swapWireCodes 0 (2 * n)) z ∈ accepting W then
              ‖(embedState e s φ).ofLp z‖ ^ 2 else 0) =
          ∑ z : Fin W → Bool, ‖(embedState e s φ).ofLp z‖ ^ 2 := by
      refine Finset.sum_congr rfl fun z _ => ?_
      by_cases hz : AgreeOff e z s
      · rw [ite_eq_left ((hbit z hz).mpr hsk)]
      · simp [embedState_apply, hz]
    rw [hsum, ← EuclideanSpace.norm_sq_eq, LinearIsometry.norm_map]

private theorem blockMarkedStateVerifier_witnessLength_pos {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    (blockMarkedStateVerifier.description ℓ).witnessLength = ℓ := by
  change (blockVerifierDesc ℓ).witnessLength = ℓ
  unfold blockVerifierDesc
  rw [ite_eq_right (by omega)]

private theorem blockMarkedStateVerifier_acceptProb_eq_of_pos (U : UnitaryOracle)
    (x : List Bool) (hx : 1 ≤ x.length)
    (w : Qubits (blockMarkedStateVerifier.description x.length).witnessLength) :
    let n := x.length
    let W := 2 * n + 1
    let φ : Qubits n :=
      WithLp.toLp 2 fun z => w.ofLp (z ∘ Fin.cast (blockMarkedStateVerifier_witnessLength_pos hx))
    blockMarkedStateVerifier.acceptProb U x w =
      measureProb
        ((UnitaryOracleCircuit.toCircuit W U (blockVerifierInstructions n)).eval
          (embedState (blockEmb n (by omega : n + n ≤ W)) (inputState W x) φ))
        (accepting W) := by
  exact blockMarkedStateVerifier.acceptProb_eq_of_description_eq U x
    (blockVerifierInstructions x.length)
    (by
      change blockVerifierDesc x.length = _
      unfold blockVerifierDesc
      rw [ite_eq_right (by omega)]) w

private theorem eval_blockVerifier_hadamardTest {n : ℕ} (hn : 1 ≤ n) {U : UnitaryOracle}
    (x : List Bool) (hx : x.length = n) (φ φ' : Qubits n)
    (hact :
      let W := 2 * n + 1
      unitaryEquiv (place (blockEmb 0 (by omega : 0 + 2 * n ≤ W)) (U (2 * n)))
        (embedState (blockEmb n (by omega : n + n ≤ W)) (inputState W x) φ) =
      embedState (blockEmb n (by omega : n + n ≤ W)) (inputState W x) φ') :
    let W := 2 * n + 1
    let e : Fin n ↪ Fin W := blockEmb n (by omega : n + n ≤ W)
    let k : Fin W := ⟨2 * n, by omega⟩
    (UnitaryOracleCircuit.toCircuit W U (hadamardTestCodes k.val (List.range (2 * n)))).eval
        (embedState e (inputState W x) φ) =
      embedState e (inputState W x) (((2 : ℂ)⁻¹) • (φ + φ')) +
      embedState e (Function.update (inputState W x) k true) (((2 : ℂ)⁻¹) • (φ - φ')) := by
  subst hx
  intro W e k
  have hs₀k : inputState W x k = false := by
    have := readBit_inputState_of_le (m := W) (x := x) (c := 2 * x.length) (by omega)
    rwa [readBit_of_lt _ (by omega : 2 * x.length < W)] at this
  exact eval_hadamardTestCodes_embedState U e k
    (fun i hi => by
      have := congrArg Fin.val hi
      simp only [e, blockEmb_apply_val, k] at this
      omega)
    (List.range (2 * x.length)) (blockQuery_wellFormed x.length)
    (blockEmb 0 (by omega : 0 + 2 * x.length ≤ W)) List.length_range
    (fun i => by simp [blockEmb_apply_val]) (inputState W x) hs₀k φ φ' hact

/-- Exact completeness `= 1`: on any length-`n` input `x` (`n ≥ 1`) with
`U (2 * n) = blockReflectGate g ψ hψ` and `g x = true`, `blockMarkedStateVerifier` accepts with
probability `1` given the length-dependent quantum state `ψ` (cast to `witnessLength`). -/
private theorem blockMarkedStateVerifier_acceptProb_yes {n : ℕ} (hn : 1 ≤ n) {U : UnitaryOracle}
    {g : (Fin n → Bool) → Bool} {ψ : Qubits n} (hψ : ‖ψ‖ = 1)
    (hUn : U (2 * n) = blockReflectGate g ψ hψ)
    (x : List Bool) (hx : x.length = n)
    (hgx : g (fun i : Fin n => x[i.val]'(by omega)) = true)
    (w : Qubits (blockMarkedStateVerifier.description x.length).witnessLength)
    (hw : ∀ z : Fin n → Bool,
      ψ.ofLp z =
        w.ofLp (z ∘ Fin.cast ((blockMarkedStateVerifier_witnessLength_pos (by omega)).trans hx))) :
    blockMarkedStateVerifier.acceptProb U x w = 1 := by
  subst hx
  rw [blockMarkedStateVerifier_acceptProb_eq_of_pos U x hn w]
  have hφ_eq :
      (WithLp.toLp 2 fun z =>
        w.ofLp (z ∘ Fin.cast (blockMarkedStateVerifier_witnessLength_pos hn)) : Qubits x.length) =
      ψ := by
    ext z
    exact (hw z).symm
  rw [hφ_eq, blockVerifierInstructions, UnitaryOracleCircuit.toCircuit_append, Circuit.eval_append,
    UnitaryOracleCircuit.toCircuit_map_gateCode,
    eval_blockVerifier_hadamardTest hn x rfl ψ (-ψ) (by
      dsimp only
      rw [hUn, eval_place_blockReflectGate_embedState g ψ hψ x rfl ψ, ite_eq_left hgx,
        unitaryEquiv_reflectGate_self])]
  simp only [add_neg_cancel, smul_zero, map_zero, zero_add, sub_neg_eq_add, ← two_smul ℂ ψ,
    smul_smul, inv_mul_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0), one_smul]
  rw [measureProb_swapWireCodes_embedState hn, Function.update_self, ite_eq_left rfl, hψ, one_pow]

/-- Exact soundness `= 0` on the empty string `x = []` for any oracle `U` and any witness `w`. -/
private theorem blockMarkedStateVerifier_acceptProb_nil (U : UnitaryOracle)
    (w : Qubits (blockMarkedStateVerifier.description 0).witnessLength) :
    blockMarkedStateVerifier.acceptProb U [] w = 0 :=
  blockMarkedStateVerifier.acceptProb_nil_of_description_eq U rfl w

/-- Exact soundness `= 0` when `g x = false` (for any witness state `w`). -/
private theorem blockMarkedStateVerifier_acceptProb_no {n : ℕ} (hn : 1 ≤ n) {U : UnitaryOracle}
    {g : (Fin n → Bool) → Bool} {ψ : Qubits n} (hψ : ‖ψ‖ = 1)
    (hUn : U (2 * n) = blockReflectGate g ψ hψ)
    (x : List Bool) (hx : x.length = n)
    (hgx : g (fun i : Fin n => x[i.val]'(by omega)) = false)
    (w : Qubits (blockMarkedStateVerifier.description x.length).witnessLength) :
    blockMarkedStateVerifier.acceptProb U x w = 0 := by
  subst hx
  rw [blockMarkedStateVerifier_acceptProb_eq_of_pos U x hn w]
  set φ : Qubits x.length :=
    WithLp.toLp 2 fun z => w.ofLp (z ∘ Fin.cast (blockMarkedStateVerifier_witnessLength_pos hn))
  have hs₀k : inputState (2 * x.length + 1) x ⟨2 * x.length, by omega⟩ = false := by
    have := readBit_inputState_of_le (m := 2 * x.length + 1) (x := x) (c := 2 * x.length) (by omega)
    rwa [readBit_of_lt _ (by omega : 2 * x.length < 2 * x.length + 1)] at this
  rw [blockVerifierInstructions, UnitaryOracleCircuit.toCircuit_append, Circuit.eval_append,
    UnitaryOracleCircuit.toCircuit_map_gateCode,
    eval_blockVerifier_hadamardTest hn x rfl φ φ (by
      dsimp only
      rw [hUn, eval_place_blockReflectGate_embedState g ψ hψ x rfl φ, hgx,
        ite_eq_right Bool.false_ne_true])]
  simp only [sub_self, smul_zero, map_zero, add_zero, ← two_smul ℂ φ, smul_smul,
    inv_mul_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0), one_smul]
  rw [measureProb_swapWireCodes_embedState hn, hs₀k, ite_eq_right Bool.false_ne_true]

private theorem blockMarkedStateVerifier_acceptProb_not_mem {U : UnitaryOracle}
    (hU : IsBlockReflectionOracle U) {x : List Bool} (hx : x ∉ unitaryBlockMarkedLanguage U)
    (w : Qubits (blockMarkedStateVerifier.description x.length).witnessLength) :
    blockMarkedStateVerifier.acceptProb U x w = 0 := by
  by_cases hx0 : x.length = 0
  · obtain rfl := List.eq_nil_of_length_eq_zero hx0
    exact blockMarkedStateVerifier_acceptProb_nil U w
  · have hn : 1 ≤ x.length := by omega
    obtain ⟨g, ψ, hψ, hUn⟩ := hU.1 x.length hn
    have hgx : g (fun i : Fin x.length => x[i.val]) = false := by
      by_contra hne
      exact hx ((mem_unitaryBlockMarkedLanguage_iff hn hψ hUn x rfl).mpr
        (Bool.eq_true_of_not_eq_false hne))
    exact blockMarkedStateVerifier_acceptProb_no hn hψ hUn x rfl hgx w

end Cslib.Quantum

namespace Cslib.Complexity

open Finset Filter Quantum Turing.MultiTapeTM

/-! ### 1-Query `BQP^U/qpoly` and `QMA^U` upper bounds for `unitaryBlockMarkedLanguage U` -/

/-- **1-Query `BQP^U/qpoly` Upper Bound** [Aaronson and Kuperberg][AaronsonKuperberg2007]:
for every block-reflection oracle `U` (`IsBlockReflectionOracle U`),
`unitaryBlockMarkedLanguage U` lies in `BQPWithUnitaryOracleQPoly U encBits`, decided by
`blockMarkedStateVerifier` with exact completeness `1`, exact soundness `0`, and a single
length-dependent `n`-qubit quantum advice state `ψ n`. -/
theorem unitaryBlockMarkedLanguage_mem_BQPWithUnitaryOracleQPoly {U : UnitaryOracle}
    (hU : IsBlockReflectionOracle U) :
    unitaryBlockMarkedLanguage U ∈ BQPWithUnitaryOracleQPoly U encBits := by
  classical
  let adv : (n : ℕ) → Qubits (blockMarkedStateVerifier.description n).witnessLength := fun n =>
    if h : 1 ≤ n then
      let ψ := Classical.choose (Classical.choose_spec (hU.1 n h))
      WithLp.toLp 2 fun z =>
        ψ.ofLp (z ∘ Fin.cast (blockMarkedStateVerifier_witnessLength_pos h).symm)
    else
      ket (fun _ => false)
  have hadv_norm : ∀ n, ‖adv n‖ = 1 := fun n => by
    dsimp only [adv]
    split_ifs with h
    · exact (norm_recastQubits (blockMarkedStateVerifier_witnessLength_pos h).symm _).trans
        (Classical.choose (Classical.choose_spec (Classical.choose_spec (hU.1 n h))))
    · exact norm_ket _
  refine ⟨blockMarkedStateVerifier, adv, hadv_norm, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · have hn : 1 ≤ x.length := hx.1
    set g := Classical.choose (hU.1 x.length hn)
    set ψ := Classical.choose (Classical.choose_spec (hU.1 x.length hn))
    have hψ : ‖ψ‖ = 1 :=
      Classical.choose (Classical.choose_spec (Classical.choose_spec (hU.1 x.length hn)))
    have hUn : U (2 * x.length) = blockReflectGate g ψ hψ :=
      Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hU.1 x.length hn)))
    have hgx := (mem_unitaryBlockMarkedLanguage_iff hn hψ hUn x rfl).mp hx
    change 2 / 3 ≤ blockMarkedStateVerifier.acceptProb U x (adv x.length)
    rw [blockMarkedStateVerifier_acceptProb_yes hn hψ hUn x rfl hgx (adv x.length) (fun z => by
      simp only [adv, dite_eq_left hn]
      exact congrArg ψ.ofLp (by funext i; simp))]
    norm_num
  · change blockMarkedStateVerifier.acceptProb U x (adv x.length) ≤ 1 / 3
    rw [blockMarkedStateVerifier_acceptProb_not_mem hU hx]
    norm_num

/-- **1-Query `QMA^U` Upper Bound**: for every block-reflection oracle `U`,
`unitaryBlockMarkedLanguage U ∈ QMAWithUnitaryOracle U encBits`. -/
theorem unitaryBlockMarkedLanguage_mem_QMAWithUnitaryOracle {U : UnitaryOracle}
    (hU : IsBlockReflectionOracle U) :
    unitaryBlockMarkedLanguage U ∈ QMAWithUnitaryOracle U encBits := by
  refine ⟨blockMarkedStateVerifier, fun x => ⟨fun hx => ?_, fun hx w _ => ?_⟩⟩
  · have hn : 1 ≤ x.length := hx.1
    obtain ⟨g, φ, hφ, hUn⟩ := hU.1 x.length hn
    let w : Qubits (blockMarkedStateVerifier.description x.length).witnessLength :=
      WithLp.toLp 2 fun z =>
        φ.ofLp (z ∘ Fin.cast (blockMarkedStateVerifier_witnessLength_pos hn).symm)
    refine ⟨w, (norm_recastQubits (blockMarkedStateVerifier_witnessLength_pos hn).symm φ).trans hφ,
      ?_⟩
    change 2 / 3 ≤ blockMarkedStateVerifier.acceptProb U x w
    rw [blockMarkedStateVerifier_acceptProb_yes hn hφ hUn x rfl
      ((mem_unitaryBlockMarkedLanguage_iff hn hφ hUn x rfl).mp hx) w
      (fun z => congrArg φ.ofLp (by funext i; simp))]
    norm_num
  · simp only [encBits_apply] at w ⊢
    rw [blockMarkedStateVerifier_acceptProb_not_mem hU hx]
    norm_num

/-! ### Stage diagonalization defeating every `QCMA^U/poly` verifier -/

private theorem exists_blockStageLen (V : UniformUnitaryOracleVerifierFamily) (B : ℕ) :
    ∃ n : ℕ, 1 ≤ n ∧ B < 2 * n ∧
      (V.description n).witnessLength + 1 ≤ 2 ^ n ∧
      1152 * (((V.description n).instructions.queryCountAt (2 * n) : ℝ) ^ 2) *
        (2 * ((V.description n).witnessLength : ℝ) + 2) < (2 : ℝ) ^ n := by
  obtain ⟨c, d, hpoly⟩ := V.exists_poly_bound
  let g : ℕ → ℕ := fun n =>
    (c * (n + 1) ^ d + 1) +
      1152 * (c * (n + 1) ^ d) ^ 2 * (2 * (c * (n + 1) ^ d) + 2)
  have hg : Cslib.PolynomiallyBounded g := by
    dsimp only [g]
    fun_prop
  have hev := hg.eventually_lt_two_pow
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  refine ⟨max (B + 1) N, by omega, by omega, ?_, ?_⟩
  · set n := max (B + 1) N
    have hlt_nat : g n < 2 ^ n := hN n (le_max_right _ _)
    have hbound := hpoly n
    have hm : (V.description n).witnessLength ≤ c * (n + 1) ^ d := by omega
    dsimp only [g] at hlt_nat
    omega
  · set n := max (B + 1) N
    have hlt_nat : g n < 2 ^ n := hN n (le_max_right _ _)
    have hbound := hpoly n
    have hT : (V.description n).instructions.queryCountAt (2 * n) ≤ c * (n + 1) ^ d :=
      (UnitaryOracleCircuit.queryCountAt_le_length (2 * n) _).trans (by omega)
    have hm : (V.description n).witnessLength ≤ c * (n + 1) ^ d := by omega
    have hnat :
        1152 * (V.description n).instructions.queryCountAt (2 * n) ^ 2 *
          (2 * (V.description n).witnessLength + 2) < 2 ^ n := by
      have hle :
          1152 * (V.description n).instructions.queryCountAt (2 * n) ^ 2 *
            (2 * (V.description n).witnessLength + 2) ≤
          1152 * (c * (n + 1) ^ d) ^ 2 * (2 * (c * (n + 1) ^ d) + 2) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 1152 (Nat.pow_le_pow_left hT 2)) (by omega)
      dsimp only [g] at hlt_nat
      omega
    exact_mod_cast hnat

private theorem sum_range_two_pow_lt (m : ℕ) :
    ∑ a ∈ Finset.range m, 2 ^ a < 2 ^ m := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

private theorem acceptProb_concatBits_cast (V : UniformUnitaryOracleVerifierFamily)
    (O : UnitaryOracle) {n a : ℕ} (ha : a ≤ (V.description n).witnessLength)
    (s : Fin a → Bool) {x : List Bool} (hx : x.length = n)
    (y : Fin ((V.description x.length).witnessLength - a) → Bool) :
    let y' : Fin ((V.description n).witnessLength - a) → Bool := y ∘ Fin.cast (by rw [hx])
    V.acceptProb O x (ket (concatBits (hx.symm ▸ ha) s y)) =
      measureProb
        ((UnitaryOracleCircuit.toCircuit (V.description n).width O
            (V.description n).instructions).eval
          (embedState (V.witnessQubits n) (inputState (V.description n).width x)
            (ket (concatBits ha s y'))))
        (accepting (V.description n).width) := by
  subst hx
  rfl

/-- Given a base oracle `O` with `O (2 * n) = 1` at a sufficiently large length `n`, construct a
predicate `g` and phase function `f` such that planting `blockReflectGate g (phaseState f)` at arity
`2 * n` defeats every classical advice length `a ≤ W_n` and every classical advice string
`s : Fin a → Bool` simultaneously. -/
private theorem exists_blockDiagOracle (V : UniformUnitaryOracleVerifierFamily)
    (O : UnitaryOracle) {n : ℕ} (hOn : O (2 * n) = 1)
    (hWle : (V.description n).witnessLength + 1 ≤ 2 ^ n)
    (hparam : 1152 * (((V.description n).instructions.queryCountAt (2 * n) : ℝ) ^ 2) *
      (2 * ((V.description n).witnessLength : ℝ) + 2) < (2 : ℝ) ^ n) :
    ∃ (g : (Fin n → Bool) → Bool) (f : (Fin n → Bool) → Bool),
      let U' := plantBlockReflection O n g (phaseState f) (norm_phaseState f)
      ∀ (a : ℕ) (ha : a ≤ (V.description n).witnessLength) (s : Fin a → Bool),
        ∃ x : List Bool, ∃ hx : x.length = n,
          (g (fun i : Fin n => x[i.val]'(by omega)) = false ∧
            ∃ y : Fin ((V.description x.length).witnessLength - a) → Bool,
              (1 / 3 : ℝ) <
                V.acceptProb U' x (ket (concatBits (hx.symm ▸ ha) s y))) ∨
          (g (fun i : Fin n => x[i.val]'(by omega)) = true ∧
            ∀ y : Fin ((V.description x.length).witnessLength - a) → Bool,
              V.acceptProb U' x (ket (concatBits (hx.symm ▸ ha) s y)) < 2 / 3) := by
  classical
  set Wn : ℕ := (V.description n).witnessLength
  have hcard_n : Fintype.card (Fin n → Bool) = 2 ^ n := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  let inp : Fin (Wn + 1) ↪ (Fin n → Bool) :=
    (Fin.castLEEmb hWle).trans
      ((Fintype.equivFin (Fin n → Bool)).trans (Fin.castOrderIso hcard_n).toEquiv).symm.toEmbedding
  let baseProb (i : Fin (Wn + 1)) (z : Fin Wn → Bool) : ℝ :=
    measureProb
      ((UnitaryOracleCircuit.toCircuit (V.description n).width O
          (V.description n).instructions).eval
        (embedState (V.witnessQubits n) (inputState (V.description n).width (List.ofFn (inp i)))
          (ket z)))
      (accepting (V.description n).width)
  let hpred (p : Σ a : Fin (Wn + 1), (Fin a.val → Bool)) (i : Fin (Wn + 1)) : Bool :=
    decide (∃ y : Fin (Wn - p.1.val) → Bool,
      (1 / 2 : ℝ) ≤ baseProb i (concatBits (Nat.le_of_lt_succ p.1.isLt) p.2 y))
  have hcard_img :
      (Finset.univ.image hpred).card < (Finset.univ : Finset (Fin (Wn + 1) → Bool)).card := by
    refine Finset.card_image_le.trans_lt ?_
    rw [Finset.card_univ, Finset.card_univ, Fintype.card_sigma, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]
    have hsum : ∑ a : Fin (Wn + 1), Fintype.card (Fin a.val → Bool) =
        ∑ a ∈ Finset.range (Wn + 1), 2 ^ a := by
      simp_rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      exact Fin.sum_univ_eq_sum_range (fun a => 2 ^ a) (Wn + 1)
    rw [hsum]
    exact sum_range_two_pow_lt (Wn + 1)
  obtain ⟨g₀, _, hg₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_img
  let g : (Fin n → Bool) → Bool := Function.extend inp g₀ fun _ => false
  have hg_inp (i : Fin (Wn + 1)) : g (inp i) = g₀ i := inp.injective.extend_apply g₀ _ i
  have hcard_idx : Fintype.card (Fin (Wn + 1) × (Fin Wn → Bool)) ≤ 2 ^ (2 * Wn + 1) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    calc (Wn + 1) * 2 ^ Wn
        ≤ 2 ^ Wn * 2 ^ Wn := Nat.mul_le_mul_right _ Nat.lt_two_pow_self
      _ = 2 ^ (2 * Wn) := by rw [← pow_add, two_mul]
      _ ≤ 2 ^ (2 * Wn + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  let init : (Fin (Wn + 1) × (Fin Wn → Bool)) → Qubits (V.description n).width := fun p =>
    embedState (V.witnessQubits n) (inputState (V.description n).width (List.ofFn (inp p.1)))
      (ket p.2)
  have hparam' :
      32 * ((V.description n).instructions.queryCountAt (2 * n) : ℝ) ^ 2 *
        ((2 * Wn + 1 : ℕ) + 1 : ℝ) < (1 / 6 : ℝ) ^ 2 * (2 : ℝ) ^ n := by
    cast_linarith
  obtain ⟨f, hf⟩ := exists_phaseState_forall_blockReflection_acceptProb_close
    hOn (V.description n).instructions (V.wellFormed n).instructions
    g hcard_idx init (fun _ => by rw [LinearIsometry.norm_map, norm_ket])
    (by norm_num : (0 : ℝ) < 1 / 6) hparam'
  refine ⟨g, f, fun a ha s => ?_⟩
  set U' := plantBlockReflection O n g (phaseState f) (norm_phaseState f)
  have hne_pred : hpred ⟨⟨a, Nat.lt_succ_of_le ha⟩, s⟩ ≠ g₀ := fun heq =>
    hg₀ (Finset.mem_image.mpr ⟨⟨⟨a, Nat.lt_succ_of_le ha⟩, s⟩, Finset.mem_univ _, heq⟩)
  have ⟨i, hi⟩ : ∃ i : Fin (Wn + 1), hpred ⟨⟨a, Nat.lt_succ_of_le ha⟩, s⟩ i ≠ g₀ i := by
    by_contra hall
    push Not at hall
    exact hne_pred (funext hall)
  set x : List Bool := List.ofFn (inp i)
  have hx : x.length = n := List.length_ofFn
  refine ⟨x, hx, ?_⟩
  rw [show (fun j : Fin n => x[j.val]'(by omega)) = inp i from funext fun j => by
    simp only [x, List.getElem_ofFn], hg_inp i]
  cases hg0i : g₀ i
  · left
    refine ⟨rfl, ?_⟩
    rw [hg0i] at hi
    have hpt := Bool.eq_true_of_not_eq_false hi
    simp only [hpred, decide_eq_true_eq] at hpt
    obtain ⟨y', hy'⟩ := hpt
    let y : Fin ((V.description x.length).witnessLength - a) → Bool := y' ∘ Fin.cast (by rw [hx])
    refine ⟨y, ?_⟩
    have htr := acceptProb_concatBits_cast V U' ha s hx y
    rw [show y ∘ Fin.cast (by rw [hx]) = y' from funext fun j => by
      simp only [y, Function.comp_apply, Fin.cast_cast, Fin.cast_refl, id_eq]] at htr
    rw [htr]
    have hclose := (abs_lt.mp (hf (i, concatBits ha s y'))).1
    dsimp only [init, baseProb] at hclose hy'
    linarith
  · right
    refine ⟨rfl, fun y => ?_⟩
    rw [hg0i] at hi
    have hpf := Bool.eq_false_iff.mpr hi
    simp only [hpred, decide_eq_false_iff_not, not_exists, not_le] at hpf
    rw [acceptProb_concatBits_cast V U' ha s hx y]
    have hbase := hpf (y ∘ Fin.cast (by rw [hx]))
    have hclose := (abs_lt.mp (hf (i, concatBits ha s (y ∘ Fin.cast (by rw [hx]))))).2
    dsimp only [init, baseProb] at hclose hbase
    linarith

/-! ### Headline separation theorems -/

/-- **Aaronson–Kuperberg Block-Reflection Oracle Separation**
[Aaronson and Kuperberg][AaronsonKuperberg2007]: there exists a single block-reflection unitary
oracle `U` whose canonical language `unitaryBlockMarkedLanguage U` lies simultaneously in
`BQP^U/qpoly` and `QMA^U`, yet outside `QCMA^U/poly`. -/
theorem exists_blockReflectionOracle_advice_and_proof_separation :
    ∃ U : UnitaryOracle,
      IsBlockReflectionOracle U ∧
      unitaryBlockMarkedLanguage U ∈ BQPWithUnitaryOracleQPoly U encBits ∧
      unitaryBlockMarkedLanguage U ∈ QMAWithUnitaryOracle U encBits ∧
      unitaryBlockMarkedLanguage U ∉ QCMAWithUnitaryOraclePoly U encBits := by
  classical
  let BlockReflBlock (r : ℕ) : Type :=
    { G : Gate r //
        (∀ n, 1 ≤ n → ∀ h : 2 * n = r,
          ∃ (g : (Fin n → Bool) → Bool) (ψ : Qubits n) (hψ : ‖ψ‖ = 1),
            G = h ▸ blockReflectGate g ψ hψ) ∧
        (r = 0 ∨ r % 2 = 1 → G = 1) }
  let empty (r : ℕ) : BlockReflBlock r :=
    ⟨1, ⟨fun n _ h => by
        subst h
        exact ⟨fun _ => false, ket fun _ => false, norm_ket _,
          (blockReflectGate_const_false (ket fun _ => false) (norm_ket _)).symm⟩,
      fun _ => rfl⟩⟩
  obtain ⟨b, hb⟩ := exists_forall_of_blocks (ι := UniformUnitaryOracleVerifierFamily)
    (Block := BlockReflBlock) empty
    (fun V c =>
      ∀ (advLen : ℕ → ℕ) (hlen : ∀ n, advLen n ≤ (V.description n).witnessLength)
        (adv : (n : ℕ) → Fin (advLen n) → Bool),
        ∃ x : List Bool,
          ¬((x ∈ unitaryBlockMarkedLanguage (fun r => (c r).val) →
                ∃ y, 2 / 3 ≤ V.acceptProb (fun r => (c r).val) x
                  (ket (concatBits (hlen x.length) (adv x.length) y))) ∧
            (x ∉ unitaryBlockMarkedLanguage (fun r => (c r).val) →
                ∀ y, V.acceptProb (fun r => (c r).val) x
                  (ket (concatBits (hlen x.length) (adv x.length) y)) ≤ 1 / 3)))
    fun V b m hbm => by
      obtain ⟨n, hn1, hmn, hWle, hparam⟩ := exists_blockStageLen V m
      let U₀ : UnitaryOracle := fun r => (b r).val
      obtain ⟨g, f, hdefeat⟩ := exists_blockDiagOracle V U₀
        (congrArg Subtype.val (hbm (2 * n) hmn)) hWle hparam
      let blk : BlockReflBlock (2 * n) :=
        ⟨blockReflectGate g (phaseState f) (norm_phaseState f),
          ⟨fun k _ hk => by
              have hkn : k = n := by omega
              subst hkn
              exact ⟨g, phaseState f, norm_phaseState f, rfl⟩,
            fun hr => by omega⟩⟩
      set m' : ℕ := max (2 * n) (V.description n).instructions.maxQueryArity
      refine ⟨m', Function.update b (2 * n) blk,
        fun r hr => (Function.update_of_ne (by omega) _ _).trans (hbm r (by omega)),
        fun r hr => Function.update_of_ne (by omega) _ _,
        fun c hc advLen hlen adv => ?_⟩
      obtain ⟨x, hx, hcase⟩ := hdefeat (advLen n) (hlen n) (adv n)
      have hU2n : (c (2 * n)).val = blockReflectGate g (phaseState f) (norm_phaseState f) := by
        simpa [blk] using congrArg Subtype.val (hc (2 * n) (le_max_left _ _))
      have hacc_eq (z : Fin (V.description x.length).witnessLength → Bool) :
          V.acceptProb (fun r => (c r).val) x (ket z) =
            V.acceptProb (plantBlockReflection U₀ n g (phaseState f) (norm_phaseState f)) x
              (ket z) :=
        V.acceptProb_congr_of_oracle_eq x (ket z) fun r hr => by
          rw [congrArg Subtype.val (hc r ((hx ▸ hr).trans (le_max_right _ _)))]
          by_cases hrn : r = 2 * n
          · subst hrn
            simp [blk, plantBlockReflection_self]
          · rw [Function.update_of_ne hrn, plantBlockReflection_ne _ _ _ _ hrn]
      subst hx
      refine ⟨x, fun ⟨hyes, hno⟩ => ?_⟩
      rcases hcase with ⟨hgf, y, hy⟩ | ⟨hgt, hall⟩
      · have hnotmem : x ∉ unitaryBlockMarkedLanguage (fun r => (c r).val) := fun hmem =>
          Bool.false_ne_true (hgf.symm.trans
            ((mem_unitaryBlockMarkedLanguage_iff hn1 (norm_phaseState f) hU2n x rfl).mp hmem))
        exact (not_le_of_gt hy) (hacc_eq _ ▸ hno hnotmem y)
      · have hmem : x ∈ unitaryBlockMarkedLanguage (fun r => (c r).val) :=
          (mem_unitaryBlockMarkedLanguage_iff hn1 (norm_phaseState f) hU2n x rfl).mpr hgt
        obtain ⟨y, hy⟩ := hyes hmem
        exact (not_le_of_gt (hall y)) (hacc_eq _ ▸ hy)
  let U : UnitaryOracle := fun r => (b r).val
  have hU_refl : IsBlockReflectionOracle U :=
    ⟨fun n hn => (b (2 * n)).property.1 n hn rfl, fun r hr => (b r).property.2 hr⟩
  refine ⟨U, hU_refl,
    unitaryBlockMarkedLanguage_mem_BQPWithUnitaryOracleQPoly hU_refl,
    unitaryBlockMarkedLanguage_mem_QMAWithUnitaryOracle hU_refl,
    fun ⟨V, advLen, hlen, adv, hV⟩ => ?_⟩
  obtain ⟨x, hx⟩ := hb V advLen hlen adv
  exact hx (hV x)

/-- **Aaronson–Kuperberg Quantum Advice Separation (`BQP^U/poly ⊂ BQP^U/qpoly`)**
[Aaronson and Kuperberg][AaronsonKuperberg2007]: there exists a unitary oracle `U` relative to
which `BQPWithUnitaryOraclePoly U encBits` is strictly contained in
`BQPWithUnitaryOracleQPoly U encBits`. -/
theorem exists_BQPWithUnitaryOraclePoly_ssubset_QPoly :
    ∃ U : UnitaryOracle,
      BQPWithUnitaryOraclePoly U encBits ⊂ BQPWithUnitaryOracleQPoly U encBits := by
  obtain ⟨U, _, hQPoly, _, hnotQCMA⟩ := exists_blockReflectionOracle_advice_and_proof_separation
  refine ⟨U, BQPWithUnitaryOraclePoly_subset_QPoly U encBits, fun hsub => ?_⟩
  exact hnotQCMA (BQPWithUnitaryOraclePoly_subset_QCMAWithUnitaryOraclePoly U encBits (hsub hQPoly))

/-- **Simultaneous Aaronson–Kuperberg Advice and Proof Separations**
[Aaronson and Kuperberg][AaronsonKuperberg2007]: there exists a single unitary oracle `U`
witnessing simultaneously `BQP^U/poly ⊂ BQP^U/qpoly`, `QCMA^U ⊂ QMA^U`, and
`¬ (BQP^U/qpoly ⊆ QCMA^U/poly)`. -/
theorem exists_simultaneous_advice_and_proof_separations :
    ∃ U : UnitaryOracle,
      BQPWithUnitaryOraclePoly U encBits ⊂ BQPWithUnitaryOracleQPoly U encBits ∧
      QCMAWithUnitaryOracle U encBits ⊂ QMAWithUnitaryOracle U encBits ∧
      ¬ (BQPWithUnitaryOracleQPoly U encBits ⊆ QCMAWithUnitaryOraclePoly U encBits) := by
  obtain ⟨U, _, hQPoly, hQMA, hnotQCMA⟩ := exists_blockReflectionOracle_advice_and_proof_separation
  refine ⟨U, ?_, ?_, fun hsub => hnotQCMA (hsub hQPoly)⟩
  · exact ⟨BQPWithUnitaryOraclePoly_subset_QPoly U encBits, fun hsub =>
      hnotQCMA (BQPWithUnitaryOraclePoly_subset_QCMAWithUnitaryOraclePoly U encBits (hsub hQPoly))⟩
  · exact ⟨QCMAWithUnitaryOracle_subset_QMAWithUnitaryOracle U encBits, fun hsub =>
      hnotQCMA (QCMAWithUnitaryOracle_subset_Poly U encBits (hsub hQMA))⟩

end Cslib.Complexity
