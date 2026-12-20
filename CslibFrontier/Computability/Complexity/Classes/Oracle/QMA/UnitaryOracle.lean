/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Quantum.Input
public import CslibFrontier.Computability.Complexity.Classes.Oracle.BQP.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.Countable
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Unitary-oracle quantum circuits and relativized `QMA`, `QCMA`, and `BQP`

A **unitary oracle** (`Cslib.Quantum.UnitaryOracle`) assigns a `k`-qubit unitary `U k : Gate k` to
every arity `k : ℕ`, following [Aaronson and Kuperberg][AaronsonKuperberg2007], Section 2.
A finite unitary-oracle circuit (`Cslib.Quantum.UnitaryOracleCircuit`) mixes elementary gates from
the universal phase-gate basis `Cslib.Quantum.PhaseGateCode` with coherent oracle calls
(`Cslib.Quantum.UnitaryOracleQueryCode`), each applying `U wires.length` or `(U wires.length)⁻¹`
on an arbitrary sequence of distinct qubits `wires` of any arity fitting in the register, optionally
controlled by a disjoint control qubit `ctrl`.

A polynomial-time uniform verifier family (`Cslib.Quantum.UniformUnitaryOracleVerifierFamily`) maps
the classical input length `ℓ` in unary to a well-formed `UnitaryOracleCircuitDescription` (register
width, witness length, and instruction list). On input `x` of length `ℓ`, it initializes qubits
`0, …, ℓ - 1` to `x`, qubits `ℓ, …, ℓ + witnessLength - 1` to the supplied witness state, and the
remaining qubits to `|0⟩`, then measures qubit `0` in state `|1⟩`.

Relative to a unitary oracle `U`:

* `Cslib.Complexity.QMAWithUnitaryOracle U enc` accepts an arbitrary unit quantum witness state;
* `Cslib.Complexity.QCMAWithUnitaryOracle U enc` restricts witnesses to classical bitstrings
  supplied as computational basis states `ket y`;
* `Cslib.Complexity.BQPWithUnitaryOracle U enc` fixes `witnessLength = 0`.

Copying the `m` witness qubits to `m` fresh ancillas via `m` CNOT gates before running a `QCMA^U`
verifier measures the witness in the computational basis by deferred measurement, yielding
`QCMAWithUnitaryOracle U enc ⊆ QMAWithUnitaryOracle U enc` for every unitary oracle `U`.
Classical language oracles `A : Set (List Bool)` embed as coherent `10*`-delimited XOR unitaries
(`Cslib.Quantum.languageUnitaryOracle A`), giving `BQPWithOracle A enc ⊆ BQPWithUnitaryOracle
(languageUnitaryOracle A) enc`.

## Main definitions

* `Cslib.Quantum.UnitaryOracle`: length-indexed family of `k`-qubit unitaries.
* `Cslib.Quantum.Gate.controlledGate`: controlled version `Λ(U)` of a `k`-qubit gate `U`.
* `Cslib.Quantum.UnitaryOracleQueryCode`, `Cslib.Quantum.UnitaryOracleGateCode`,
  `Cslib.Quantum.UnitaryOracleCircuit`: finite unitary-oracle circuit descriptions with arbitrary
  query arities, optional control qubit, and optional inverse.
* `Cslib.Quantum.UnitaryOracleCircuitDescription`,
  `Cslib.Quantum.UniformUnitaryOracleVerifierFamily`: polynomial-time uniform verifier families.
* `Cslib.Quantum.languageUnitaryOracle`: embedding of a classical language oracle as a unitary
  oracle.
* `Cslib.Complexity.QMAWithUnitaryOracle`, `Cslib.Complexity.QCMAWithUnitaryOracle`,
  `Cslib.Complexity.BQPWithUnitaryOracle`: unitary-oracle complexity classes.

## Main results

* `Cslib.Quantum.UniformUnitaryOracleVerifierFamily.exists_poly_bound`: polynomial resource bound
  on register width, witness length, instruction count, and query count.
* `Cslib.Complexity.BQPWithUnitaryOracle_subset_QCMAWithUnitaryOracle`: `BQP^U ⊆ QCMA^U`.
* `Cslib.Complexity.QCMAWithUnitaryOracle_subset_QMAWithUnitaryOracle`: `QCMA^U ⊆ QMA^U` via
  CNOT witness decoherence.
* `Cslib.Complexity.BQPWithOracle_subset_BQPWithUnitaryOracle`: classical language oracle
  embedding `BQP^A ⊆ BQP^{U_A}`.

## References

* [S. Aaronson, G. Kuperberg, *Quantum Versus Classical Proofs and Advice*][AaronsonKuperberg2007],
  Section 2
* [A. Kitaev, A. Shen, M. Vyalyi, *Classical and Quantum Computation*][KitaevShenVyalyi2002]
* [C. Marriott, J. Watrous, *Quantum Arthur–Merlin games*][MarriottWatrous2005]
-/

public section

namespace Cslib.Quantum

open Finset Matrix Turing.MultiTapeTM

/-! ### Unitary oracles and controlled gates -/

/-- A **unitary oracle** assigns a `k`-qubit unitary matrix `U k` to every arity `k : ℕ`. -/
abbrev UnitaryOracle : Type := (k : ℕ) → Gate k

namespace Gate

/-- Matrix entries of the controlled version `Λ(U)` of a `k`-qubit gate `U`: qubit `0` is the
control, and qubits `1, …, k` are the target. When qubit `0` is `false`, `Λ(U)` acts as the
identity; when qubit `0` is `true`, it acts as `U` on `Fin.tail`. -/
private noncomputable def controlledGateMatrix {k : ℕ} (U : Gate k) :
    Matrix (Fin (k + 1) → Bool) (Fin (k + 1) → Bool) ℂ :=
  fun y x =>
    if y 0 ≠ x 0 then 0
    else if x 0 = false then (if y = x then 1 else 0)
    else (U : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) (Fin.tail y) (Fin.tail x)

private theorem controlledGateMatrix_conjTranspose {k : ℕ} (U : Gate k) :
    (controlledGateMatrix U)ᴴ = controlledGateMatrix (U⁻¹) := by
  ext y x
  simp only [conjTranspose_apply, controlledGateMatrix]
  by_cases h0 : y 0 = x 0
  · rw [ite_eq_right (not_not.mpr h0.symm), ite_eq_right (not_not.mpr h0), h0]
    cases x 0
    · by_cases hyx : y = x <;> simp [hyx, eq_comm]
    · simp only [Bool.true_eq_false, ↓reduceIte]
      rfl
  · simp [h0, Ne.symm h0]

private theorem controlledGateMatrix_mul {k : ℕ} (U V : Gate k) :
    controlledGateMatrix U * controlledGateMatrix V = controlledGateMatrix (U * V) := by
  ext y x
  rw [Matrix.mul_apply]
  simp only [controlledGateMatrix]
  by_cases h0 : y 0 = x 0
  · rw [ite_eq_right (not_not.mpr h0)]
    cases hx : x 0
    · rw [ite_eq_left rfl, Finset.sum_eq_single x]
      · simp [h0, hx]
      · intro z _ hzx
        cases z 0 <;> simp [h0, hx, hzx]
      · simp
    · rw [ite_eq_right (by decide), Submonoid.coe_mul, Matrix.mul_apply]
      have hy0 : y 0 = true := h0.trans hx
      rw [Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (k + 1) => Bool).symm _
        (fun p : Bool × (Fin k → Bool) =>
          (if y 0 ≠ p.1 then (0 : ℂ)
            else if p.1 = false then if y = Fin.cons p.1 p.2 then 1 else 0
            else (U : Matrix _ _ ℂ) (Fin.tail y) p.2) *
          (if p.1 ≠ true then 0
            else if true = false then if Fin.cons p.1 p.2 = x then 1 else 0
            else (V : Matrix _ _ ℂ) p.2 (Fin.tail x)))
        (fun z => by simp only [Fin.consEquiv_symm_apply, Fin.cons_self_tail]),
        Fintype.sum_prod_type]
      simp [hy0]
  · rw [ite_eq_left h0]
    refine Finset.sum_eq_zero fun z _ => ?_
    by_cases hyz : y 0 = z 0
    · simp [hyz ▸ h0]
    · simp [hyz]

private theorem controlledGateMatrix_one (k : ℕ) : controlledGateMatrix (1 : Gate k) = 1 := by
  ext y x
  simp only [controlledGateMatrix, Matrix.one_apply, Submonoid.coe_one]
  by_cases hyx : y = x
  · subst hyx
    cases y 0 <;> simp
  · by_cases h0 : y 0 = x 0
    · rw [ite_eq_right (not_not.mpr h0), ite_eq_right hyx]
      cases x 0
      · simp
      · have htail : Fin.tail y ≠ Fin.tail x := fun h =>
          hyx (funext fun i => Fin.cases h0 (fun j => congrFun h j) i)
        simp [htail]
    · simp [h0, hyx]

/-- The **controlled gate** `Λ(U) : Gate (k + 1)` with control qubit `0` and target qubits
`1, …, k`. -/
noncomputable def controlledGate {k : ℕ} (U : Gate k) : Gate (k + 1) :=
  ⟨controlledGateMatrix U, by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, controlledGateMatrix_conjTranspose,
      controlledGateMatrix_mul, mul_inv_cancel, controlledGateMatrix_one]⟩

@[simp] theorem controlledGate_apply {k : ℕ} (U : Gate k) (y x : Fin (k + 1) → Bool) :
    (controlledGate U : Matrix _ _ ℂ) y x =
      if y 0 ≠ x 0 then 0
      else if x 0 = false then (if y = x then 1 else 0)
      else (U : Matrix _ _ ℂ) (Fin.tail y) (Fin.tail x) := by
  rfl

@[simp] theorem controlledGate_one (k : ℕ) : controlledGate (1 : Gate k) = 1 :=
  Subtype.ext (controlledGateMatrix_one k)

@[simp] theorem controlledGate_inv {k : ℕ} (U : Gate k) :
    controlledGate (U⁻¹) = (controlledGate U)⁻¹ :=
  Subtype.ext (controlledGateMatrix_conjTranspose U).symm

end Gate

/-! ### Placed controlled and permutation gates and shared classical input-conjunction prefix -/

/-- Exact action of a placed controlled gate `Λ(G)[A']` on an arbitrary state `φ`: when the
control bit `z c` is `false`, the amplitude is unchanged; when `z c` is `true`, `G` acts on the
target wires `A`. -/
theorem eval_place_controlledGate_apply {n m : ℕ}
    (A : Fin n ↪ Fin m) (c : Fin m)
    (A' : Fin (n + 1) ↪ Fin m) (h0 : A' 0 = c) (hsucc : ∀ i, A' i.succ = A i)
    (G : Gate n) (φ : Qubits m) (z : Fin m → Bool) :
    (unitaryEquiv (place A' (Gate.controlledGate G)) φ).ofLp z =
      if z c = false then φ.ofLp z else (unitaryEquiv (place A G) φ).ofLp z := by
  have hc : ∀ i : Fin n, A i ≠ c := fun i h =>
    Fin.succ_ne_zero i (A'.injective ((hsucc i).trans (h.trans h0.symm)))
  have hz0 : (z ∘ A') 0 = z c := by simp only [Function.comp_apply, h0]
  have htail (u : Fin m → Bool) : Fin.tail (u ∘ A') = u ∘ A :=
    funext fun i => by simp only [Fin.tail, Function.comp_apply, hsucc]
  have hoff_iff (w : Fin m → Bool) :
      (∀ j, (¬∃ i, A i = j) → z j = w j) ↔
        z c = w c ∧ ∀ j, (¬∃ i, A' i = j) → z j = w j := by
    refine ⟨fun h => ⟨h c fun ⟨i, hi⟩ => hc i hi,
        fun j hj => h j fun ⟨i, hi⟩ => hj ⟨i.succ, (hsucc i).trans hi⟩⟩,
      fun ⟨hzc, hoff⟩ j hj => ?_⟩
    by_cases hjc : j = c
    · exact hjc ▸ hzc
    · refine hoff j fun ⟨i, hi⟩ => ?_
      exact Fin.cases (fun h => hjc (h0.symm.trans h).symm)
        (fun k h => hj ⟨k, (hsucc k).symm.trans h⟩) i hi
  rw [unitaryEquiv_apply, mulVec, dotProduct]
  cases hzc : z c
  · simp only [↓reduceIte]
    rw [Finset.sum_eq_single z (fun w _ hwz => ?_) fun hm => absurd (mem_univ z) hm]
    · rw [place_apply, ite_eq_left (fun _ _ => rfl), Gate.controlledGate_apply, hz0, hzc]
      simp
    · rw [place_apply]
      split_ifs with hoff
      · rw [Gate.controlledGate_apply]
        by_cases hwc : (z ∘ A') 0 = (w ∘ A') 0
        · have hw0 : (w ∘ A') 0 = false := by rw [← hwc, hz0, hzc]
          have hneA' : z ∘ A' ≠ w ∘ A' := fun heq => hwz <| funext fun j =>
            if hj : ∃ i, A' i = j then
              let ⟨i, hi⟩ := hj
              hi ▸ (congrFun heq i).symm
            else (hoff j hj).symm
          rw [ite_eq_right (not_not.mpr hwc), ite_eq_left hw0, ite_eq_right hneA', zero_mul]
        · rw [ite_eq_left hwc, zero_mul]
      · rw [zero_mul]
  · simp only [Bool.true_eq_false, ↓reduceIte, unitaryEquiv_apply, mulVec, dotProduct]
    refine Finset.sum_congr rfl fun w _ => congrArg (· * φ.ofLp w) ?_
    rw [place_apply, place_apply]
    split_ifs with hoff' hagree hagree'
    · have hwc : (w ∘ A') 0 = true := by
        simp only [Function.comp_apply, h0, ← ((hoff_iff w).mp hagree).1, hzc]
      rw [Gate.controlledGate_apply, hz0, hzc, hwc, htail, htail]
      simp only [ne_eq, not_true_eq_false, ↓reduceIte, Bool.true_eq_false]
    · have hne : (z ∘ A') 0 ≠ (w ∘ A') 0 := fun h =>
        hagree ((hoff_iff w).mpr ⟨by simpa only [Function.comp_apply, h0] using h, hoff'⟩)
      rw [Gate.controlledGate_apply, ite_eq_left hne]
    · exact absurd ((hoff_iff w).mp hagree').2 hoff'
    · rfl

/-- Exact action of an uncontrolled placed permutation gate `P_σ[A]` on an arbitrary state `ψ`:
amplitude at `y` equals the amplitude of `ψ` at the unique preimage under `σ` on wires `A`. -/
theorem eval_place_ofPerm_apply {n m : ℕ} (A : Fin n ↪ Fin m)
    (σ : Equiv.Perm (Fin n → Bool)) (ψ : Qubits m) (y : Fin m → Bool) :
    (unitaryEquiv (place A (Gate.ofPerm σ)) ψ).ofLp y =
      ψ.ofLp ((splitEquiv A).symm (σ.symm (y ∘ A), (splitEquiv A y).2)) := by
  rw [unitaryEquiv_apply, mulVec, dotProduct]
  set x₀ : Fin m → Bool := (splitEquiv A).symm (σ.symm (y ∘ A), (splitEquiv A y).2)
  rw [Finset.sum_eq_single x₀]
  · have hagree : ∀ j, (¬∃ i, A i = j) → y j = x₀ j := fun j hj => by
      dsimp only [x₀]
      rw [splitEquiv_symm_apply_of_not A _ _ j hj]
      rfl
    have hcomp : x₀ ∘ A = σ.symm (y ∘ A) := funext (splitEquiv_symm_apply_wire A _ _)
    rw [place_apply, ite_eq_left hagree, Gate.ofPerm_apply, hcomp, Equiv.apply_symm_apply,
      ite_eq_left rfl, one_mul]
  · intro x _ hx
    rw [place_apply]
    split_ifs with hagree
    · rw [Gate.ofPerm_apply, ite_eq_right, zero_mul]
      intro heq
      exact hx ((splitEquiv A).injective (Prod.ext
        (by simpa only [x₀, Equiv.apply_symm_apply, splitEquiv_apply_fst] using
          (Equiv.eq_symm_apply σ).mpr heq.symm)
        (funext fun j => by
          simpa only [x₀, Equiv.apply_symm_apply, splitEquiv_apply_snd] using
            (hagree j.val j.property).symm)))
    · rw [zero_mul]
  · simp

/-- Exact action of a controlled placed permutation gate `Λ(P_σ)[A']` on an arbitrary state `ψ`:
when the control bit `y c` is `false`, the amplitude is unchanged; when `y c` is `true`, `σ`
permutes the target wires `A`. -/
theorem eval_place_controlled_ofPerm_apply {n m : ℕ} (A : Fin n ↪ Fin m) (c : Fin m)
    (_hc : ∀ i, A i ≠ c) (A' : Fin (n + 1) ↪ Fin m) (h0 : A' 0 = c)
    (hsucc : ∀ i, A' i.succ = A i) (σ : Equiv.Perm (Fin n → Bool))
    (ψ : Qubits m) (y : Fin m → Bool) :
    (unitaryEquiv (place A' (Gate.controlledGate (Gate.ofPerm σ))) ψ).ofLp y =
      if y c = false then ψ.ofLp y
      else ψ.ofLp ((splitEquiv A).symm (σ.symm (y ∘ A), (splitEquiv A y).2)) := by
  rw [eval_place_controlledGate_apply A c A' h0 hsucc (Gate.ofPerm σ) ψ y,
    eval_place_ofPerm_apply]

/-- Reindexing qubit coordinates along an equality `h : m = n` preserves the Euclidean norm of a
quantum state. -/
theorem norm_recastQubits {m n : ℕ} (h : m = n) (ψ : Qubits m) :
    ‖(WithLp.toLp 2 fun z : Fin n → Bool => ψ.ofLp (z ∘ Fin.cast h) : Qubits n)‖ = ‖ψ‖ := by
  subst h
  rfl

namespace GateCode

/-- Classical gate codes computing `AND_{i < n} x_i` into scratch wire `offset + n` using
zero-initialized scratch wires `offset, …, offset + n`. -/
@[expose] def checkAllTrueCodes (offset n : ℕ) : List GateCode :=
  ⟨false, offset, []⟩ ::
    (List.range n).map fun i => ⟨false, offset + i + 1, [i, offset + i]⟩

/-- `checkAllTrueCodes offset n` is a well-formed classical circuit on `W` wires whenever
`n ≤ offset` and `offset + n < W`. -/
theorem isClassical_checkAllTrueCodes {W offset n : ℕ} (hoff : n ≤ offset)
    (hW : offset + n < W) : IsClassical W (checkAllTrueCodes offset n) := by
  intro g hg
  rcases List.mem_cons.mp hg with rfl | hg
  · refine ⟨rfl, by simp, by simp, fun q hq => ?_⟩
    simp only [List.mem_singleton] at hq
    omega
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
    rw [List.mem_range] at hi
    refine ⟨rfl, by simp, by simp; omega, fun q hq => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    omega

private theorem readBit_classicalStep_ite {W : ℕ} (t : ℕ) (cs : List ℕ) (s : Fin W → Bool)
    (q : ℕ) :
    readBit (classicalStep ⟨false, t, cs⟩ s) q =
      if q = t ∧ t < W then readBit s q ^^ cs.all (readBit s) else readBit s q := by
  rw [readBit_classicalStep]
  by_cases h : q = t ∧ t < W
  · rw [decide_eq_true h, ite_eq_left h, Bool.true_and]
  · rw [decide_eq_false h, ite_eq_right h, Bool.false_and, Bool.xor_false]

/-- Exact action of `checkAllTrueCodes offset n` on `inputState W x` (`x.length = n`): wire
`offset + n` receives `x.all id`, wires `< offset` retain their initial values, and wires
`> offset + n` remain `false`. -/
theorem classicalRun_checkAllTrueCodes {W offset n : ℕ} (hoff : n ≤ offset)
    (hW : offset + n < W) (x : List Bool) (hx : x.length = n) :
    let s := classicalRun (checkAllTrueCodes offset n) (inputState W x)
    readBit s (offset + n) = x.all id ∧
    (∀ q, q < offset → readBit s q = readBit (inputState W x) q) ∧
    (∀ q, offset + n < q → readBit s q = false) := by
  set s₀ := inputState W x
  have hs₀_high (q : ℕ) (hq : n ≤ q) : readBit s₀ q = false :=
    readBit_inputState_of_le (hx ▸ hq)
  set s1 := classicalStep ⟨false, offset, []⟩ s₀
  have hs1_off : readBit s1 offset = true := by
    rw [readBit_classicalStep_ite, ite_eq_left ⟨rfl, by omega⟩, hs₀_high offset hoff]
    rfl
  have hs1_ne (q : ℕ) (hq : q ≠ offset) : readBit s1 q = readBit s₀ q := by
    rw [readBit_classicalStep_ite, ite_eq_right (by omega)]
  suffices hchain : ∀ k ≤ n,
      let sk := classicalRun
        ((List.range k).map fun i => ⟨false, offset + i + 1, [i, offset + i]⟩) s1
      readBit sk (offset + k) = (x.take k).all id ∧
      (∀ q, q < offset → readBit sk q = readBit s₀ q) ∧
      (∀ q, offset + k < q → readBit sk q = false) by
    obtain ⟨hall, hlow, hhigh⟩ := hchain n le_rfl
    rw [checkAllTrueCodes, classicalRun_cons]
    exact ⟨List.take_of_length_le (le_of_eq hx) ▸ hall, hlow, hhigh⟩
  intro k hk
  induction k with
  | zero =>
    refine ⟨by simpa only [List.range_zero, List.map_nil, classicalRun_nil, Nat.add_zero,
        List.take_zero, List.all_nil] using hs1_off,
      fun q hq => hs1_ne q (by omega),
      fun q hq => (hs1_ne q (by omega)).trans (hs₀_high q (by omega))⟩
  | succ k ih =>
    obtain ⟨hprev, hlow, hhigh⟩ := ih (Nat.le_of_succ_le hk)
    rw [show ((List.range (k + 1)).map fun i =>
          GateCode.mk false (offset + i + 1) [i, offset + i]) =
        ((List.range k).map fun i => GateCode.mk false (offset + i + 1) [i, offset + i]) ++
          [GateCode.mk false (offset + k + 1) [k, offset + k]] by simp [List.range_succ],
      classicalRun_append, classicalRun_cons, classicalRun_nil]
    refine ⟨?_,
      fun q hq => by rw [readBit_classicalStep_ite, ite_eq_right (by omega), hlow q hq],
      fun q hq => by rw [readBit_classicalStep_ite, ite_eq_right (by omega), hhigh q (by omega)]⟩
    rw [← Nat.add_assoc, readBit_classicalStep_ite, ite_eq_left ⟨rfl, by omega⟩,
      hhigh (offset + k + 1) (by omega), Bool.false_xor, List.all_cons, List.all_cons,
      List.all_nil, Bool.and_true, hlow k (by omega), hprev, readBit_inputState (by omega) k,
      List.take_succ_eq_append_getElem (by omega : k < x.length), List.all_append, List.all_cons,
      List.all_nil, Bool.and_true, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega : k < x.length), Option.getD_some, id_eq, Bool.and_comm]

end GateCode

/-- Running `checkAllTrueCodes offset n` commutes with embedding a state on wires `e` lying
strictly inside `[n, offset)`. -/
theorem eval_checkAllTrueCodes_embedState {W offset n m : ℕ} (hoff : n ≤ offset)
    (hW : offset + n < W) (e : Fin m ↪ Fin W) (he_lo : ∀ i, n ≤ (e i : ℕ))
    (he_hi : ∀ i, (e i : ℕ) < offset) (s₀ : Fin W → Bool) (ψ : Qubits m) :
    (Circuit.ofCodes W (GateCode.checkAllTrueCodes offset n)).eval (embedState e s₀ ψ) =
      embedState e (GateCode.classicalRun (GateCode.checkAllTrueCodes offset n) s₀) ψ := by
  have hht : ∀ g ∈ GateCode.checkAllTrueCodes offset n, ∀ i : Fin m, (e i : ℕ) ≠ g.target := by
    intro g hg i
    have hhi := he_hi i
    rcases List.mem_cons.mp hg with rfl | hg
    · dsimp only; omega
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg; rw [List.mem_range] at hj; dsimp only; omega
  have hhc : ∀ g ∈ GateCode.checkAllTrueCodes offset n, ∀ i : Fin m, (e i : ℕ) ∉ g.controls := by
    intro g hg i
    have hlo := he_lo i
    have hhi := he_hi i
    rcases List.mem_cons.mp hg with rfl | hg
    · simp
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg; rw [List.mem_range] at hj
      simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  exact Circuit.eval_ofCodes_embedState (GateCode.isClassical_checkAllTrueCodes hoff hW) e e
    s₀ _ (fun z => GateCode.classicalRun_glue e hht hhc z _) ψ

/-! ### Finite unitary-oracle circuit descriptions -/

/-- A coherent unitary-oracle call instruction: apply `U wires.length` (or its inverse when `inv`
is `true`) to the distinct qubits `wires`, optionally controlled by a disjoint qubit `ctrl`. -/
structure UnitaryOracleQueryCode where
  /-- Apply `(U wires.length)⁻¹` when `true`, and `U wires.length` when `false`. -/
  inv : Bool
  /-- Optional control qubit index. -/
  ctrl : Option ℕ
  /-- Ordered list of distinct target qubit indices (its length selects the oracle arity). -/
  wires : List ℕ
  deriving DecidableEq

/-- Encoding of a unitary-oracle query instruction: inverse flag, optional unary control index,
and framed list of unary target wire indices. -/
enc_structure encUnitaryOracleQueryCode : UnitaryOracleQueryCode where
  inv : encBool, ctrl : (encOption encUnary), wires : (encList encUnary)

/-- A finite instruction in a unitary-oracle quantum circuit: either an elementary phase-gate code
or a coherent unitary-oracle query of arbitrary arity. -/
inductive UnitaryOracleGateCode where
  /-- An elementary gate from `{H, NOT, CNOT, Toffoli, S, Λ(S), S⁻¹, Λ(S)⁻¹}`. -/
  | gate (code : PhaseGateCode)
  /-- A coherent (optionally controlled, optionally inverted) unitary-oracle query. -/
  | query (q : UnitaryOracleQueryCode)
  deriving DecidableEq

/-- A finite unitary-oracle quantum circuit, in execution order. -/
abbrev UnitaryOracleCircuit := List UnitaryOracleGateCode

/-- Tagged binary encoding of a unitary-oracle gate code via `encSum`. -/
@[expose] def encUnitaryOracleGateCode : UnitaryOracleGateCode ↪ List Bool :=
  encOfEquiv
    { toFun := fun g => match g with
        | .gate c => .inl c
        | .query q => .inr q
      invFun := fun s => match s with
        | .inl c => .gate c
        | .inr q => .query q
      left_inv := fun g => by cases g <;> rfl
      right_inv := fun s => by cases s <;> rfl }
    (encSum encPhaseGateCode encUnitaryOracleQueryCode)

@[fun_prop] theorem UnitaryOracleGateCode.computableInPolyTime_gate {α : Type}
    {enc : α ↪ List Bool} {g : α → PhaseGateCode}
    (hg : ComputableInPolyTime g enc encPhaseGateCode) :
    ComputableInPolyTime (fun x => UnitaryOracleGateCode.gate (g x)) enc encUnitaryOracleGateCode :=
  ((ComputableInPolyTime.sumInl encPhaseGateCode encUnitaryOracleQueryCode).comp hg).of_enc_eq
    fun _ => rfl

@[fun_prop] theorem UnitaryOracleGateCode.computableInPolyTime_query {α : Type}
    {enc : α ↪ List Bool} {q : α → UnitaryOracleQueryCode}
    (hq : ComputableInPolyTime q enc encUnitaryOracleQueryCode) :
    ComputableInPolyTime (fun x => UnitaryOracleGateCode.query (q x)) enc
      encUnitaryOracleGateCode :=
  ((ComputableInPolyTime.sumInr encPhaseGateCode encUnitaryOracleQueryCode).comp hq).of_enc_eq
    fun _ => rfl

/-- Construct an injective wire embedding `Fin l.length ↪ Fin m` from a duplicate-free list of
qubit indices below `m`. -/
@[expose] def wiresToEmb {m : ℕ} (l : List ℕ) (hnd : l.Nodup) (hlt : ∀ w ∈ l, w < m) :
    Fin l.length ↪ Fin m where
  toFun i := ⟨l[i.val], hlt _ (List.getElem_mem i.isLt)⟩
  inj' i j hij := by
    have hval : l[i.val] = l[j.val] := congrArg Fin.val hij
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hval)

@[simp] theorem wiresToEmb_apply_val {m : ℕ} (l : List ℕ) (hnd : l.Nodup)
    (hlt : ∀ w ∈ l, w < m) (i : Fin l.length) :
    (wiresToEmb l hnd hlt i).val = l[i.val] :=
  rfl

namespace UnitaryOracleQueryCode

/-- A unitary-oracle query is well formed on `m` qubits when its target wires are distinct and
below `m`, and any control qubit is below `m` and disjoint from the target wires. -/
@[expose] def WellFormed (m : ℕ) (q : UnitaryOracleQueryCode) : Prop :=
  q.wires.Nodup ∧ (∀ w ∈ q.wires, w < m) ∧ ∀ c, q.ctrl = some c → c < m ∧ c ∉ q.wires

instance (m : ℕ) (q : UnitaryOracleQueryCode) : Decidable (q.WellFormed m) :=
  match h : q.ctrl with
  | none =>
    decidable_of_iff (q.wires.Nodup ∧ ∀ w ∈ q.wires, w < m) (by simp [WellFormed, h])
  | some c =>
    decidable_of_iff (q.wires.Nodup ∧ (∀ w ∈ q.wires, w < m) ∧ c < m ∧ c ∉ q.wires)
      (by simp [WellFormed, h])

/-- Target wire embedding of a well-formed query. -/
@[expose] def targetEmb {m : ℕ} {q : UnitaryOracleQueryCode} (hq : q.WellFormed m) :
    Fin q.wires.length ↪ Fin m :=
  wiresToEmb q.wires hq.left hq.right.left

/-- Combined `(control, targets)` wire embedding of a well-formed controlled query. -/
@[expose] def controlledEmb {m c : ℕ} {q : UnitaryOracleQueryCode} (hq : q.WellFormed m)
    (hc : q.ctrl = some c) : Fin (q.wires.length + 1) ↪ Fin m :=
  have hnd : (c :: q.wires).Nodup := List.nodup_cons.mpr ⟨(hq.right.right c hc).right, hq.left⟩
  have hlt : ∀ w ∈ c :: q.wires, w < m := fun w hw => by
    rcases List.mem_cons.mp hw with rfl | hw
    · exact (hq.right.right w hc).left
    · exact hq.right.left w hw
  wiresToEmb (c :: q.wires) hnd hlt

/-- Placed gate denoted by a well-formed query against unitary oracle `U`. -/
@[expose] noncomputable def toPlacedGate {m : ℕ} (U : UnitaryOracle)
    (q : UnitaryOracleQueryCode) (hq : q.WellFormed m) : PlacedGate m :=
  let core : Gate q.wires.length := bif q.inv then (U q.wires.length)⁻¹ else U q.wires.length
  match hc : q.ctrl with
  | none => ⟨q.wires.length, core, targetEmb hq⟩
  | some _ => ⟨q.wires.length + 1, Gate.controlledGate core, controlledEmb hq hc⟩

/-- Action of a well-formed unitary-oracle query `q` on a computational basis state `ket x`:
when `q`'s optional control qubit is `true` (or absent), it applies `U q.wires.length` (or its
inverse) on `q.targetEmb hq`; otherwise it leaves `ket x` unchanged. -/
theorem eval_toPlacedGate_ket {m : ℕ} (U : UnitaryOracle) (q : UnitaryOracleQueryCode)
    (hq : q.WellFormed m) (x : Fin m → Bool) :
    (q.toPlacedGate U hq).eval (ket x) =
      if q.ctrl.elim true (fun c => (List.ofFn x).getD c false) then
        unitaryEquiv
          (place (targetEmb hq) (bif q.inv then (U q.wires.length)⁻¹ else U q.wires.length))
          (ket x)
      else ket x := by
  rcases q with ⟨inv, ctrl, wires⟩
  cases ctrl with
  | none =>
    simp only [toPlacedGate, Option.elim_none, ↓reduceIte, PlacedGate.eval, PlacedGate.matrix]
    rfl
  | some c =>
    have hcm : c < m := (hq.2.2 c rfl).1
    have hc_disj : ∀ i : Fin wires.length, targetEmb hq i ≠ ⟨c, hcm⟩ := fun i hi => by
      have hval : wires[i.val] = c := congrArg Fin.val hi
      exact (hq.2.2 c rfl).2 (hval ▸ List.getElem_mem i.isLt)
    have hget : (List.ofFn x).getD c false = x ⟨c, hcm⟩ := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left hcm, Option.getD_some]
    change unitaryEquiv
        (place (controlledEmb hq rfl)
          (Gate.controlledGate (bif inv then (U wires.length)⁻¹ else U wires.length)))
        (ket x) =
      if (List.ofFn x).getD c false = true then
        unitaryEquiv (place (targetEmb hq) (bif inv then (U wires.length)⁻¹ else U wires.length))
          (ket x)
      else ket x
    rw [hget]
    ext z
    rw [eval_place_controlledGate_apply (targetEmb hq) ⟨c, hcm⟩ (controlledEmb hq rfl)
      (Fin.ext rfl) (fun _ => Fin.ext rfl)]
    have hzero (hzx : z ⟨c, hcm⟩ ≠ x ⟨c, hcm⟩) :
        (unitaryEquiv
          (place (targetEmb hq) (bif inv then (U wires.length)⁻¹ else U wires.length))
          (ket x)).ofLp z = 0 ∧ (ket x).ofLp z = 0 := by
      refine ⟨?_, by rw [ket_apply, ite_eq_right fun h => hzx (congrFun h _)]⟩
      rw [unitaryEquiv_apply, mulVec, dotProduct, Finset.sum_eq_single x]
      · rw [place_apply, ite_eq_right fun h => hzx (h ⟨c, hcm⟩ fun ⟨i, hi⟩ => hc_disj i hi),
          zero_mul]
      · intro w _ hwx
        rw [ket_apply, ite_eq_right hwx, mul_zero]
      · simp
    cases hx : x ⟨c, hcm⟩ <;> cases hz : z ⟨c, hcm⟩
    · simp
    · obtain ⟨h1, h2⟩ := hzero (by
        rw [hz, hx]
        decide)
      simp only [Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte, h1, h2]
    · obtain ⟨h1, h2⟩ := hzero (by
        rw [hz, hx]
        decide)
      simp only [↓reduceIte, h1, h2]
    · simp

end UnitaryOracleQueryCode

namespace UnitaryOracleGateCode

/-- Well-formedness of a unitary-oracle circuit instruction on `m` qubits. -/
@[expose] def WellFormed (m : ℕ) : UnitaryOracleGateCode → Prop
  | .gate c => c.WellFormed m
  | .query q => q.WellFormed m

instance (m : ℕ) : DecidablePred (WellFormed m)
  | .gate _ => inferInstanceAs (Decidable (PhaseGateCode.WellFormed _ _))
  | .query _ => inferInstanceAs (Decidable (UnitaryOracleQueryCode.WellFormed _ _))

/-- Interpret an instruction as a placed gate on `m` qubits against unitary oracle `U`, returning
`none` if malformed. -/
@[expose] noncomputable def toPlacedGate? (m : ℕ) (U : UnitaryOracle) :
    UnitaryOracleGateCode → Option (PlacedGate m)
  | .gate c => c.toPlacedGate? m
  | .query q => if hq : q.WellFormed m then some (q.toPlacedGate U hq) else none

/-- Whether an instruction is a unitary-oracle query. -/
@[expose] def isQuery : UnitaryOracleGateCode → Bool
  | .gate _ => false
  | .query _ => true

/-- Whether an instruction is a unitary-oracle query of exact arity `n`. -/
@[expose] def isQueryAt (n : ℕ) : UnitaryOracleGateCode → Bool
  | .gate _ => false
  | .query q => decide (q.wires.length = n)

/-- Arity of a query instruction (`0` for elementary gates). -/
@[expose] def queryArity : UnitaryOracleGateCode → ℕ
  | .gate _ => 0
  | .query q => q.wires.length

theorem toPlacedGate?_congr {m : ℕ} {U V : UnitaryOracle} (g : UnitaryOracleGateCode)
    (h : ∀ q, g = .query q → U q.wires.length = V q.wires.length) :
    g.toPlacedGate? m U = g.toPlacedGate? m V := by
  cases g with
  | gate _ => rfl
  | query q =>
    simp only [toPlacedGate?, UnitaryOracleQueryCode.toPlacedGate, h q rfl]

end UnitaryOracleGateCode

namespace UnitaryOracleCircuit

/-- Interpret a unitary-oracle circuit description as a `Circuit m` relative to oracle `U`. -/
@[expose] noncomputable def toCircuit (m : ℕ) (U : UnitaryOracle)
    (codes : UnitaryOracleCircuit) : Circuit m :=
  codes.filterMap (UnitaryOracleGateCode.toPlacedGate? m U)

/-- Total number of oracle queries in the circuit. -/
@[expose] def queryCount (codes : UnitaryOracleCircuit) : ℕ :=
  codes.countP UnitaryOracleGateCode.isQuery

/-- Number of oracle queries of arity `n` in the circuit. -/
@[expose] def queryCountAt (n : ℕ) (codes : UnitaryOracleCircuit) : ℕ :=
  codes.countP (UnitaryOracleGateCode.isQueryAt n)

/-- Maximum query arity appearing in `codes` (`0` if there are no queries). -/
@[expose] def maxQueryArity (codes : UnitaryOracleCircuit) : ℕ :=
  codes.foldl (fun acc g => max acc g.queryArity) 0

theorem toCircuit_append (m : ℕ) (U : UnitaryOracle)
    (c₁ c₂ : UnitaryOracleCircuit) :
    toCircuit m U (c₁ ++ c₂) = toCircuit m U c₁ ++ toCircuit m U c₂ :=
  List.filterMap_append

theorem toCircuit_map_gate (m : ℕ) (U : UnitaryOracle) (codes : List PhaseGateCode) :
    toCircuit m U (codes.map UnitaryOracleGateCode.gate) = Circuit.ofPhaseCodes m codes := by
  rw [toCircuit, List.filterMap_map, Circuit.ofPhaseCodes]
  rfl

theorem toCircuit_map_gateCode (m : ℕ) (U : UnitaryOracle) (codes : List GateCode) :
    toCircuit m U (codes.map fun g => UnitaryOracleGateCode.gate ⟨false, g⟩) =
      Circuit.ofCodes m codes := by
  rw [show codes.map (fun g => UnitaryOracleGateCode.gate ⟨false, g⟩) =
      (codes.map fun g => ⟨false, g⟩).map UnitaryOracleGateCode.gate by
    rw [List.map_map]; rfl]
  rw [toCircuit_map_gate, Circuit.ofPhaseCodes_map]

/-- Any instruction predicate rejecting elementary `.gate` instructions counts `0` over a circuit
mapped from elementary `GateCode`s. -/
theorem countP_map_gateCode_eq_zero (p : UnitaryOracleGateCode → Bool)
    (hp : ∀ c, p (.gate c) = false) (codes : List GateCode) :
    (codes.map fun g => UnitaryOracleGateCode.gate ⟨false, g⟩).countP p = 0 := by
  rw [List.countP_eq_zero]
  intro g hg
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hg
  exact Bool.eq_false_iff.mp (hp _)

/-- No oracle query instruction appears in a circuit mapped from elementary `GateCode`s. -/
theorem query_not_mem_map_gateCode (q : UnitaryOracleQueryCode) (codes : List GateCode) :
    UnitaryOracleGateCode.query q ∉
      codes.map fun g => UnitaryOracleGateCode.gate ⟨false, g⟩ := by
  intro h
  obtain ⟨_, _, heq⟩ := List.mem_map.mp h
  cases heq

theorem queryCountAt_le_length (n : ℕ) (codes : UnitaryOracleCircuit) :
    queryCountAt n codes ≤ codes.length :=
  List.countP_le_length

private theorem le_foldl_max (codes : UnitaryOracleCircuit) (init : ℕ) :
    init ≤ codes.foldl (fun acc g => max acc g.queryArity) init := by
  induction codes generalizing init with
  | nil => exact le_rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    exact (le_max_left init g.queryArity).trans (ih _)

private theorem queryArity_le_foldl_max {codes : UnitaryOracleCircuit} {g : UnitaryOracleGateCode}
    (hg : g ∈ codes) (init : ℕ) :
    g.queryArity ≤ codes.foldl (fun acc g => max acc g.queryArity) init := by
  induction codes generalizing init with
  | nil => cases hg
  | cons g' gs ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hg with rfl | hg'
    · exact (le_max_right init g.queryArity).trans (le_foldl_max gs _)
    · exact ih hg' _

/-- Every instruction's query arity is bounded by `maxQueryArity codes`. -/
theorem queryArity_le_maxQueryArity {codes : UnitaryOracleCircuit}
    {g : UnitaryOracleGateCode} (hg : g ∈ codes) : g.queryArity ≤ maxQueryArity codes :=
  queryArity_le_foldl_max hg 0

theorem toCircuit_congr {m : ℕ} {U V : UnitaryOracle} {codes : UnitaryOracleCircuit}
    (h : ∀ q, UnitaryOracleGateCode.query q ∈ codes → U q.wires.length = V q.wires.length) :
    toCircuit m U codes = toCircuit m V codes := by
  unfold toCircuit
  exact List.filterMap_congr rfl fun g hg =>
    UnitaryOracleGateCode.toPlacedGate?_congr g fun q hq => h q (hq ▸ hg)

private theorem toCircuit_congr_of_le_maxQueryArity {m : ℕ} {U V : UnitaryOracle}
    {codes : UnitaryOracleCircuit} (h : ∀ k ≤ maxQueryArity codes, U k = V k) :
    toCircuit m U codes = toCircuit m V codes :=
  toCircuit_congr fun q hq => h q.wires.length (queryArity_le_maxQueryArity hq)

end UnitaryOracleCircuit

/-! ### Uniform unitary-oracle verifier families -/

/-- A finite unitary-oracle verifier description for a given input length: register width, witness
length, and instruction list. -/
structure UnitaryOracleCircuitDescription where
  /-- Total number of qubits. -/
  width : ℕ
  /-- Number of witness qubits placed immediately after the classical input. -/
  witnessLength : ℕ
  /-- Elementary gates and unitary-oracle queries, in execution order. -/
  instructions : UnitaryOracleCircuit
  deriving DecidableEq

/-- Description encoding: unary width, unary witness length, and framed instruction list. -/
enc_structure encUnitaryOracleCircuitDescription : UnitaryOracleCircuitDescription where
  width : encUnary, witnessLength : encUnary,
  instructions : (encList encUnitaryOracleGateCode)

namespace UnitaryOracleCircuitDescription

/-- Well-formedness of a verifier description on classical inputs of length `ℓ`. -/
structure WellFormed (D : UnitaryOracleCircuitDescription) (ℓ : ℕ) : Prop where
  /-- Output qubit `0` exists. -/
  width_pos : 0 < D.width
  /-- Input qubits `0, …, ℓ - 1` and witness qubits `ℓ, …, ℓ + witnessLength - 1` fit. -/
  input_le : ℓ + D.witnessLength ≤ D.width
  /-- Every instruction in `D.instructions` is well formed on `D.width` qubits. -/
  instructions : ∀ g ∈ D.instructions, g.WellFormed D.width

/-- The encoded description length upper-bounds width, witness length, and instruction count. -/
private theorem width_add_witness_add_length_le_encoding_length
    (D : UnitaryOracleCircuitDescription) :
    D.width + D.witnessLength + D.instructions.length ≤
      (encUnitaryOracleCircuitDescription D).length := by
  have h := length_le_length_encList encUnitaryOracleGateCode D.instructions
  enc_len [encUnitaryOracleCircuitDescription_apply, encUnitaryOracleCircuitDescriptionFields]

end UnitaryOracleCircuitDescription

/-- A **polynomial-time uniform family of unitary-oracle quantum verifiers**: a native
multi-tape Turing machine maps input length `ℓ` in unary to a well-formed
`UnitaryOracleCircuitDescription`. -/
structure UniformUnitaryOracleVerifierFamily where
  /-- The circuit description generated for inputs of length `ℓ`. -/
  description : ℕ → UnitaryOracleCircuitDescription
  /-- Polynomial-time uniform generation in unary. -/
  computableInPolyTime_description :
    ComputableInPolyTime description encUnary encUnitaryOracleCircuitDescription
  /-- Well-formedness at every input length. -/
  wellFormed : ∀ ℓ, (description ℓ).WellFormed ℓ

/-- Countability of uniform unitary-oracle verifier families via native Turing-machine
descriptions. -/
instance : Countable UniformUnitaryOracleVerifierFamily := by
  have hcnt : Countable {f : ℕ → UnitaryOracleCircuitDescription //
      IsComputable f encUnary encUnitaryOracleCircuitDescription} :=
    Set.countable_coe_iff.mp
      (countable_setOf_isComputable encUnary encUnitaryOracleCircuitDescription)
  refine Function.Injective.countable (f := fun V : UniformUnitaryOracleVerifierFamily =>
    (⟨V.description,
      let ⟨_, _, _, _, h⟩ := V.computableInPolyTime_description
      ComputableInTimeAndSpace.isComputable h⟩ :
      {f : ℕ → UnitaryOracleCircuitDescription //
        IsComputable f encUnary encUnitaryOracleCircuitDescription})) ?_
  intro V₁ V₂ h
  have hdesc : V₁.description = V₂.description := congrArg Subtype.val h
  cases V₁
  cases V₂
  simpa only [UniformUnitaryOracleVerifierFamily.mk.injEq] using hdesc

namespace UniformUnitaryOracleVerifierFamily

variable (V : UniformUnitaryOracleVerifierFamily)

/-- Witness qubit placement `ℓ, …, ℓ + witnessLength - 1`. -/
@[expose] def witnessQubits (ℓ : ℕ) :
    Fin (V.description ℓ).witnessLength ↪ Fin (V.description ℓ).width :=
  blockEmb ℓ (V.wellFormed ℓ).input_le

/-- Initial state embedding a supplied quantum witness `ψ` after the classical input `x`, with
remaining ancillas initialized to `|0⟩`. -/
@[expose] noncomputable def initialState (x : List Bool) :
    Qubits (V.description x.length).witnessLength →ₗᵢ[ℂ]
      Qubits (V.description x.length).width :=
  embedState (V.witnessQubits x.length) (inputState (V.description x.length).width x)

/-- Execute the generated unitary-oracle verifier on classical input `x` and quantum witness `ψ`
against unitary oracle `U`. -/
@[expose] noncomputable def run (U : UnitaryOracle) (x : List Bool)
    (ψ : Qubits (V.description x.length).witnessLength) :
    Qubits (V.description x.length).width :=
  Circuit.eval
    (UnitaryOracleCircuit.toCircuit (V.description x.length).width U
      (V.description x.length).instructions)
    (V.initialState x ψ)

/-- Acceptance probability of `V` on classical input `x` and witness `ψ` relative to unitary
oracle `U`: qubit `0` is measured in state `|1⟩`. -/
@[expose] noncomputable def acceptProb (U : UnitaryOracle) (x : List Bool)
    (ψ : Qubits (V.description x.length).witnessLength) : ℝ :=
  measureProb (V.run U x ψ) (accepting (V.description x.length).width)

theorem acceptProb_nonneg (U : UnitaryOracle) (x : List Bool)
    (ψ : Qubits (V.description x.length).witnessLength) :
    0 ≤ V.acceptProb U x ψ :=
  measureProb_nonneg _ _

private theorem run_congr_of_oracle_eq {U₁ U₂ : UnitaryOracle} (x : List Bool)
    (ψ : Qubits (V.description x.length).witnessLength)
    (h : ∀ k ≤ (V.description x.length).instructions.maxQueryArity, U₁ k = U₂ k) :
    V.run U₁ x ψ = V.run U₂ x ψ := by
  rw [run, run, UnitaryOracleCircuit.toCircuit_congr_of_le_maxQueryArity h]

theorem acceptProb_congr_of_oracle_eq {U₁ U₂ : UnitaryOracle} (x : List Bool)
    (ψ : Qubits (V.description x.length).witnessLength)
    (h : ∀ k ≤ (V.description x.length).instructions.maxQueryArity, U₁ k = U₂ k) :
    V.acceptProb U₁ x ψ = V.acceptProb U₂ x ψ := by
  rw [acceptProb, acceptProb, V.run_congr_of_oracle_eq x ψ h]

/-- Unfolding `V.acceptProb U x w` along an explicit description equality
`V.description x.length = { width := W, witnessLength := n, instructions := ins }`. -/
theorem acceptProb_eq_of_description_eq (U : UnitaryOracle) (x : List Bool) {W n : ℕ}
    (ins : UnitaryOracleCircuit)
    (hD : V.description x.length = { width := W, witnessLength := n, instructions := ins })
    (w : Qubits (V.description x.length).witnessLength) :
    V.acceptProb U x w =
      measureProb
        ((UnitaryOracleCircuit.toCircuit W U ins).eval
          (embedState
            (blockEmb x.length (by simpa only [hD] using (V.wellFormed x.length).input_le))
            (inputState W x)
            (WithLp.toLp 2 fun z => w.ofLp (z ∘ Fin.cast (congrArg (·.witnessLength) hD)))))
        (accepting W) := by
  unfold acceptProb run initialState witnessQubits
  have haux :
      ∀ (D : UnitaryOracleCircuitDescription)
        (hD' : D = { width := W, witnessLength := n, instructions := ins })
        (hwf : D.WellFormed x.length) (w' : Qubits D.witnessLength),
        measureProb
          ((UnitaryOracleCircuit.toCircuit D.width U D.instructions).eval
            (embedState (blockEmb x.length hwf.input_le) (inputState D.width x) w'))
          (accepting D.width) =
        measureProb
          ((UnitaryOracleCircuit.toCircuit W U ins).eval
            (embedState (blockEmb x.length (by simpa only [hD'] using hwf.input_le))
              (inputState W x)
              (WithLp.toLp 2 fun z => w'.ofLp (z ∘ Fin.cast (congrArg (·.witnessLength) hD')))))
          (accepting W) := by
    rintro D rfl hwf w'
    congr 3
  exact haux (V.description x.length) hD (V.wellFormed x.length) w

/-- A verifier whose empty-input description is the 1-qubit trivial circuit rejects `[]` with
probability `0` for every oracle and witness. -/
theorem acceptProb_nil_of_description_eq (U : UnitaryOracle)
    (hD : V.description 0 = { width := 1, witnessLength := 0, instructions := [] })
    (w : Qubits (V.description 0).witnessLength) :
    V.acceptProb U [] w = 0 := by
  rw [V.acceptProb_eq_of_description_eq U [] [] hD w]
  simp only [UnitaryOracleCircuit.toCircuit, List.filterMap_nil, Circuit.eval_nil]
  refine Finset.sum_eq_zero fun y hy => ?_
  rw [mem_accepting Nat.one_pos] at hy
  have hnot : ¬AgreeOff (blockEmb ([] : List Bool).length (by omega : 0 + 0 ≤ 1)) y
      (inputState 1 []) := by
    intro hagree
    have h0 := hagree ⟨0, Nat.one_pos⟩ fun i => Fin.elim0 i
    rw [hy] at h0
    simp [inputState] at h0
  rw [embedState_apply, ite_eq_right hnot, norm_zero, zero_pow two_ne_zero]

/-- Polynomial resource bound: a single polynomial bounds register width, witness length, and
instruction count simultaneously. -/
theorem exists_poly_bound :
    ∃ c d : ℕ, ∀ ℓ,
      (V.description ℓ).width + (V.description ℓ).witnessLength +
        (V.description ℓ).instructions.length ≤ c * (ℓ + 1) ^ d := by
  obtain ⟨c, d, h⟩ := V.computableInPolyTime_description.polyBounded_length.exists_le
  refine ⟨c, d, fun ℓ => ?_⟩
  have hlen : (encUnary ℓ).length + 1 = ℓ + 1 := by
    simp only [encUnary_apply, List.length_replicate]
  exact ((V.description ℓ).width_add_witness_add_length_le_encoding_length).trans
    (by simpa only [hlen] using h ℓ)

/-! ### Witness decoherence (`QCMA^U ⊆ QMA^U`) via CNOT copying to fresh ancillas -/

private def copyWitnessGateCodes (ℓ w m : ℕ) : List GateCode :=
  (List.range m).map fun i => ⟨false, w + i, [ℓ + i]⟩

private def copyWitnessCodes (ℓ w m : ℕ) : UnitaryOracleCircuit :=
  (copyWitnessGateCodes ℓ w m).map fun g => UnitaryOracleGateCode.gate ⟨false, g⟩

private theorem isClassical_copyWitnessGateCodes {ℓ w m : ℕ} (hℓ : ℓ + m ≤ w) :
    GateCode.IsClassical (w + m) (copyWitnessGateCodes ℓ w m) := by
  intro g hg
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
  rw [List.mem_range] at hi
  refine ⟨rfl, by simp, by simp; omega, fun q hq => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  omega

private theorem classicalRun_copyWitnessGateCodes {ℓ w m : ℕ} (hℓ : ℓ + m ≤ w)
    (x : Fin (w + m) → Bool) (hzero : ∀ i < m, readBit x (w + i) = false) :
    (∀ j < w, readBit (GateCode.classicalRun (copyWitnessGateCodes ℓ w m) x) j =
        readBit x j) ∧
    (∀ i < m, readBit (GateCode.classicalRun (copyWitnessGateCodes ℓ w m) x) (w + i) =
        readBit x (ℓ + i)) := by
  suffices ∀ k ≤ m,
      (∀ j < w, readBit (GateCode.classicalRun (copyWitnessGateCodes ℓ w k) x) j =
          readBit x j) ∧
      (∀ i < k, readBit (GateCode.classicalRun (copyWitnessGateCodes ℓ w k) x) (w + i) =
          readBit x (ℓ + i)) ∧
      (∀ i, k ≤ i → i < m →
          readBit (GateCode.classicalRun (copyWitnessGateCodes ℓ w k) x) (w + i) = false) by
    obtain ⟨h1, h2, _⟩ := this m le_rfl
    exact ⟨h1, h2⟩
  intro k hk
  induction k with
  | zero =>
    exact ⟨fun _ _ => rfl, fun _ hi => absurd hi (Nat.not_lt_zero _), fun i _ him => hzero i him⟩
  | succ k ih =>
    obtain ⟨h1, h2, h3⟩ := ih (Nat.le_of_succ_le hk)
    rw [show copyWitnessGateCodes ℓ w (k + 1) =
        copyWitnessGateCodes ℓ w k ++ [⟨false, w + k, [ℓ + k]⟩] by
        simp only [copyWitnessGateCodes, List.range_succ, List.map_append, List.map_singleton],
      GateCode.classicalRun_append, GateCode.classicalRun_cons, GateCode.classicalRun_nil]
    refine ⟨fun j hj => by
        rw [GateCode.readBit_classicalStep_ite, ite_eq_right (by omega), h1 j hj],
      fun i hi => ?_,
      fun i hik him => by
        rw [GateCode.readBit_classicalStep_ite, ite_eq_right (by omega), h3 i (by omega) him]⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hik | rfl
    · rw [GateCode.readBit_classicalStep_ite, ite_eq_right (by omega), h2 i hik]
    · rw [GateCode.readBit_classicalStep_ite, ite_eq_left ⟨rfl, by omega⟩,
        h3 i le_rfl (by omega), Bool.false_xor, List.all_cons, List.all_nil, Bool.and_true,
        h1 (ℓ + i) (by omega)]

private theorem phaseGateCode_toPlacedGate?_mono {m N : ℕ} (h : m ≤ N) {c : PhaseGateCode}
    {pg : PlacedGate m} (hc : c.WellFormed m) (hpg : c.toPlacedGate? m = some pg) :
    c.toPlacedGate? N = some (pg.mapWires (Fin.castLEEmb h)) := by
  rcases c with ⟨_ | _, g⟩
  · have hsh := GateCode.toPlacedGate?_shift (o := 0) (N := N) (by omega) hc
    simp only [PhaseGateCode.toPlacedGate?] at hpg ⊢
    rw [GateCode.shift_zero, hpg, Option.map_some] at hsh
    rw [hsh]
    congr 1
  · rcases g with ⟨inv, t, cs⟩
    rcases cs with _ | ⟨c₁, _ | _⟩
    · have ht : t < m := hc.2.2 t (List.mem_cons_self ..)
      have hN : t < N := Nat.lt_of_lt_of_le ht h
      simp only [PhaseGateCode.toPlacedGate?, ht, hN, ↓reduceDIte, Option.some.injEq] at hpg ⊢
      rw [← hpg, PlacedGate.mapWires_ctrlPhase]
      congr 1
      ext i
      fin_cases i
      rfl
    · have ht : t < m := hc.2.2 t (List.mem_cons_self ..)
      have hc₁ : c₁ < m := hc.2.2 c₁ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      have hne : c₁ ≠ t := fun heq => (List.nodup_cons.mp hc.2.1).1 (heq ▸ List.mem_cons_self ..)
      rw [PhaseGateCode.toPlacedGate?, dite_eq_left ⟨hc₁, ht, hne⟩, Option.some.injEq] at hpg
      rw [PhaseGateCode.toPlacedGate?,
        dite_eq_left ⟨Nat.lt_of_lt_of_le hc₁ h, Nat.lt_of_lt_of_le ht h, hne⟩,
        Option.some.injEq, ← hpg, PlacedGate.mapWires_ctrlPhase]
      congr 1
      ext i
      fin_cases i <;> rfl
    · exact absurd hc.1 (by simp)

private theorem toCircuit_embed_larger {m N : ℕ} (h : m ≤ N) (U : UnitaryOracle)
    (codes : UnitaryOracleCircuit) (hcodes : ∀ g ∈ codes, g.WellFormed m) :
    UnitaryOracleCircuit.toCircuit N U codes =
      Circuit.mapWires (Fin.castLEEmb h) (UnitaryOracleCircuit.toCircuit m U codes) := by
  induction codes with
  | nil => rfl
  | cons g gs ih =>
    have hg : g.WellFormed m := hcodes g (List.mem_cons_self ..)
    have hgs : ∀ g' ∈ gs, g'.WellFormed m := fun g' hg' => hcodes g' (List.mem_cons_of_mem _ hg')
    simp only [UnitaryOracleCircuit.toCircuit, List.filterMap_cons]
    cases g with
    | gate c =>
      obtain ⟨pg, hpg⟩ := Option.isSome_iff_exists.mp
        (PhaseGateCode.isSome_toPlacedGate?_iff.mpr hg)
      simp only [UnitaryOracleGateCode.toPlacedGate?, hpg,
        phaseGateCode_toPlacedGate?_mono h hg hpg, Circuit.mapWires, List.map_cons]
      exact congrArg (List.cons _) (ih hgs)
    | query q =>
      have hq : q.WellFormed m := hg
      have hqN : q.WellFormed N :=
        ⟨hg.1, fun w hw => Nat.lt_of_lt_of_le (hg.2.1 w hw) h,
          fun c hc => ⟨Nat.lt_of_lt_of_le (hg.2.2 c hc).1 h, (hg.2.2 c hc).2⟩⟩
      simp only [UnitaryOracleGateCode.toPlacedGate?, hq, hqN, ↓reduceDIte, Circuit.mapWires,
        List.map_cons]
      refine congrArg₂ List.cons ?_ (ih hgs)
      rcases q with ⟨inv, _ | c, wires⟩ <;>
        simp only [UnitaryOracleQueryCode.toPlacedGate, PlacedGate.mapWires] <;> congr 1

private abbrev decohereWitnessDesc (V : UniformUnitaryOracleVerifierFamily) (ℓ : ℕ) :
    UnitaryOracleCircuitDescription :=
  { width := (V.description ℓ).width + (V.description ℓ).witnessLength
    witnessLength := (V.description ℓ).witnessLength
    instructions :=
      copyWitnessCodes ℓ (V.description ℓ).width (V.description ℓ).witnessLength ++
        (V.description ℓ).instructions }

private theorem decohereWitness_computableInPolyTime (V : UniformUnitaryOracleVerifierFamily) :
    ComputableInPolyTime (decohereWitnessDesc V) encUnary encUnitaryOracleCircuitDescription := by
  open scoped UnitaryOracleCircuitDescription in
  have hd := V.computableInPolyTime_description
  have hcopy_gc : ComputableInPolyTime
      (fun ℓ => copyWitnessGateCodes ℓ (V.description ℓ).width (V.description ℓ).witnessLength)
      encUnary (encList encGateCode) := by
    unfold copyWitnessGateCodes
    fun_prop
  have hcopy : ComputableInPolyTime
      (fun ℓ => copyWitnessCodes ℓ (V.description ℓ).width (V.description ℓ).witnessLength)
      encUnary (encList encUnitaryOracleGateCode) := by
    unfold copyWitnessCodes
    fun_prop
  fun_prop

private theorem decohereWitness_wellFormed (V : UniformUnitaryOracleVerifierFamily) (ℓ : ℕ) :
    (decohereWitnessDesc V ℓ).WellFormed ℓ := by
  have hwf := V.wellFormed ℓ
  have hpos := hwf.width_pos
  have hinp := hwf.input_le
  refine ⟨?_, ?_, fun g hg => ?_⟩
  · dsimp only [decohereWitnessDesc]
    omega
  · dsimp only [decohereWitnessDesc]
    omega
  · dsimp only [decohereWitnessDesc] at hg ⊢
    rcases List.mem_append.mp hg with hg | hg
    · unfold copyWitnessCodes at hg
      obtain ⟨gc, hgc, rfl⟩ := List.mem_map.mp hg
      exact (isClassical_copyWitnessGateCodes hinp gc hgc).2
    · have hgm := hwf.instructions g hg
      cases g with
      | gate c =>
        rcases c with ⟨_ | _, ⟨_ | _, t, cs⟩⟩
        · exact ⟨hgm.1, hgm.2.1, fun i hi =>
            Nat.lt_of_lt_of_le (hgm.2.2 i hi) (Nat.le_add_right _ _)⟩
        · exact ⟨Nat.lt_of_lt_of_le hgm.1 (Nat.le_add_right _ _), hgm.2⟩
        all_goals exact ⟨hgm.1, hgm.2.1, fun i hi =>
          Nat.lt_of_lt_of_le (hgm.2.2 i hi) (Nat.le_add_right _ _)⟩
      | query q =>
        exact ⟨hgm.1, fun w hw => Nat.lt_of_lt_of_le (hgm.2.1 w hw) (Nat.le_add_right _ _),
          fun c hc => ⟨Nat.lt_of_lt_of_le (hgm.2.2 c hc).1 (Nat.le_add_right _ _),
            (hgm.2.2 c hc).2⟩⟩

/-- Decoherence wrapper around a uniform unitary-oracle verifier family `V`: prepends CNOT gates
copying each of the `m` witness qubits to fresh ancillas before running `V`, effectively measuring
the witness in the computational basis without adding any oracle queries. -/
def decohereWitness (V : UniformUnitaryOracleVerifierFamily) :
    UniformUnitaryOracleVerifierFamily where
  description := decohereWitnessDesc V
  computableInPolyTime_description := decohereWitness_computableInPolyTime V
  wellFormed := decohereWitness_wellFormed V

/-- Register width of `V.decohereWitness` equals `width + witnessLength`. -/
@[simp] theorem width_decohereWitness (V : UniformUnitaryOracleVerifierFamily) (ℓ : ℕ) :
    (V.decohereWitness.description ℓ).width =
      (V.description ℓ).width + (V.description ℓ).witnessLength := by
  unfold decohereWitness
  rfl

@[simp] theorem witnessLength_decohereWitness (V : UniformUnitaryOracleVerifierFamily) (ℓ : ℕ) :
    (V.decohereWitness.description ℓ).witnessLength = (V.description ℓ).witnessLength := by
  unfold decohereWitness
  rfl

private theorem countP_copyWitnessCodes {ℓ w m : ℕ} (p : UnitaryOracleGateCode → Bool)
    (hp : ∀ c, p (.gate c) = false) :
    (copyWitnessCodes ℓ w m).countP p = 0 := by
  rw [List.countP_eq_zero]
  intro g hg
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hg
  simp [hp]

/-- `V.decohereWitness` preserves total oracle query count (`queryCount`). -/
@[simp] theorem queryCount_decohereWitness (V : UniformUnitaryOracleVerifierFamily) (ℓ : ℕ) :
    (V.decohereWitness.description ℓ).instructions.queryCount =
      (V.description ℓ).instructions.queryCount := by
  change (copyWitnessCodes ℓ (V.description ℓ).width (V.description ℓ).witnessLength ++
      (V.description ℓ).instructions).queryCount = _
  rw [UnitaryOracleCircuit.queryCount, List.countP_append,
    countP_copyWitnessCodes _ (fun _ => rfl), zero_add]
  rfl

/-- `V.decohereWitness` preserves oracle query count at every arity `n` (`queryCountAt n`). -/
@[simp] theorem queryCountAt_decohereWitness (V : UniformUnitaryOracleVerifierFamily) (ℓ n : ℕ) :
    (V.decohereWitness.description ℓ).instructions.queryCountAt n =
      (V.description ℓ).instructions.queryCountAt n := by
  change (copyWitnessCodes ℓ (V.description ℓ).width (V.description ℓ).witnessLength ++
      (V.description ℓ).instructions).queryCountAt n = _
  rw [UnitaryOracleCircuit.queryCountAt, List.countP_append,
    countP_copyWitnessCodes _ (fun _ => rfl), zero_add]
  rfl

/-- Every oracle query instruction in `V.decohereWitness` already occurs in `V`. -/
theorem mem_instructions_decohereWitness_query {V : UniformUnitaryOracleVerifierFamily} {ℓ : ℕ}
    {q : UnitaryOracleQueryCode}
    (hq : UnitaryOracleGateCode.query q ∈ (V.decohereWitness.description ℓ).instructions) :
    UnitaryOracleGateCode.query q ∈ (V.description ℓ).instructions := by
  rcases List.mem_append.mp hq with h | h
  · exact absurd h (UnitaryOracleCircuit.query_not_mem_map_gateCode q _)
  · exact h

/-- `V.decohereWitness` has the same maximum query arity as `V`. -/
@[simp] theorem maxQueryArity_decohereWitness (V : UniformUnitaryOracleVerifierFamily) (ℓ : ℕ) :
    (V.decohereWitness.description ℓ).instructions.maxQueryArity =
      (V.description ℓ).instructions.maxQueryArity := by
  change (copyWitnessCodes ℓ (V.description ℓ).width (V.description ℓ).witnessLength ++
      (V.description ℓ).instructions).maxQueryArity = _
  rw [UnitaryOracleCircuit.maxQueryArity, List.foldl_append]
  have hcopy : (copyWitnessCodes ℓ (V.description ℓ).width (V.description ℓ).witnessLength).foldl
      (fun acc g => max acc g.queryArity) 0 = 0 := by
    unfold copyWitnessCodes
    rw [List.foldl_map]
    induction copyWitnessGateCodes ℓ (V.description ℓ).width (V.description ℓ).witnessLength with
    | nil => rfl
    | cons _ _ ih => exact ih
  rw [hcopy]
  rfl

private theorem eval_decohereWitness_ket (V : UniformUnitaryOracleVerifierFamily)
    (U : UnitaryOracle) (x : List Bool) (y : Fin (V.description x.length).witnessLength → Bool) :
    let w := (V.description x.length).width
    let m := (V.description x.length).witnessLength
    let hle : w ≤ w + m := Nat.le_add_right w m
    let witEmb : Fin m ↪ Fin (w + m) :=
      blockEmb x.length (by have := (V.wellFormed x.length).input_le; dsimp only [w, m]; omega)
    Circuit.eval
        (UnitaryOracleCircuit.toCircuit (w + m) U
          (copyWitnessCodes x.length w m ++ (V.description x.length).instructions))
        (embedState witEmb (inputState (w + m) x) (ket y)) =
      embedState (Fin.castLEEmb hle)
        (fun j : Fin (w + m) =>
          if h : w ≤ j.val then y ⟨j.val - w, by have := j.isLt; dsimp only [w, m] at *; omega⟩
          else false)
        (V.run U x (ket y)) := by
  intro w m hle witEmb
  have hwf := V.wellFormed x.length
  have hinp : x.length + m ≤ w := hwf.input_le
  rw [UnitaryOracleCircuit.toCircuit_append, copyWitnessCodes,
    UnitaryOracleCircuit.toCircuit_map_gateCode,
    toCircuit_embed_larger hle U _ hwf.instructions,
    Circuit.eval_append, embedState_ket,
    Circuit.eval_ofCodes_ket (isClassical_copyWitnessGateCodes hinp)]
  set s₀ := glue witEmb y (inputState (w + m) x)
  have hs₀_zero : ∀ i < m, readBit s₀ (w + i) = false := fun i hi => by
    rw [readBit_of_lt _ (by omega)]
    dsimp only [s₀]
    rw [glue_of_not _ _ _ fun k hk => by
      have := congrArg Fin.val hk
      simp only [witEmb, blockEmb_apply_val] at this
      omega]
    exact readBit_of_lt (inputState (w + m) x) (by omega : w + i < w + m) ▸
      readBit_inputState_of_le (show x.length ≤ w + i by omega)
  obtain ⟨hlow, hhigh⟩ := classicalRun_copyWitnessGateCodes hinp s₀ hs₀_zero
  have hglue_eq : GateCode.classicalRun (copyWitnessGateCodes x.length w m) s₀ =
      glue (Fin.castLEEmb hle) (glue (V.witnessQubits x.length) y (inputState w x))
        (fun j : Fin (w + m) =>
          if h : w ≤ j.val then y ⟨j.val - w, by have := j.isLt; dsimp only [w, m] at *; omega⟩
          else false) := by
    funext j
    by_cases hj : j.val < w
    · have h1 : GateCode.classicalRun (copyWitnessGateCodes x.length w m) s₀ j = s₀ j := by
        simpa only [readBit_of_lt _ j.isLt] using hlow j.val hj
      rw [h1, ← show (Fin.castLEEmb hle) ⟨j.val, hj⟩ = j from Fin.ext rfl, glue_apply_emb]
      dsimp only [s₀]
      by_cases hmem : x.length ≤ j.val ∧ j.val < x.length + m
      · set k : Fin m := ⟨j.val - x.length, by omega⟩
        rw [← show witEmb k = (Fin.castLEEmb hle) ⟨j.val, hj⟩ from Fin.ext (by
              simp only [witEmb, blockEmb_apply_val, Fin.castLEEmb_apply, Fin.val_castLE, k]
              omega),
          glue_apply_emb,
          ← show V.witnessQubits x.length k = ⟨j.val, hj⟩ from Fin.ext (by
              simp only [witnessQubits, blockEmb_apply_val, k]
              omega),
          glue_apply_emb]
      · rw [glue_of_not _ _ _ fun k hk => hmem (by
            have := congrArg Fin.val hk
            simp only [witEmb, blockEmb_apply_val, Fin.castLEEmb_apply, Fin.val_castLE] at this
            omega),
          glue_of_not _ _ _ fun k hk => hmem (by
            have := congrArg Fin.val hk
            simp only [witnessQubits, blockEmb_apply_val] at this
            omega)]
        rfl
    · rw [glue_of_not _ _ _ fun k hk => by
          have := congrArg Fin.val hk
          simp only [Fin.castLEEmb_apply, Fin.val_castLE] at this
          omega,
        dite_eq_left (not_lt.mp hj)]
      have hi : j.val - w < m := by omega
      have h2 := hhigh (j.val - w) hi
      rw [show w + (j.val - w) = j.val by omega, readBit_of_lt _ j.isLt,
        readBit_of_lt _ (by omega : x.length + (j.val - w) < w + m)] at h2
      rw [show GateCode.classicalRun (copyWitnessGateCodes x.length w m) s₀ j =
        GateCode.classicalRun (copyWitnessGateCodes x.length w m) s₀ ⟨j.val, j.isLt⟩ from rfl, h2,
        show (⟨x.length + (j.val - w), by omega⟩ : Fin (w + m)) = witEmb ⟨j.val - w, hi⟩ from
          Fin.ext (by
            simp only [witEmb, blockEmb_apply_val]
            omega)]
      dsimp only [s₀]
      rw [glue_apply_emb]
  rw [hglue_eq, ← embedState_ket, Circuit.eval_mapWires_embedState]
  simp only [run, initialState, w, embedState_ket]

private theorem norm_sq_decohereWitness_apply {w m : ℕ} (ψ' : Qubits m)
    (out : (Fin m → Bool) → Qubits w) (z : Fin (w + m) → Bool) :
    ‖(∑ y : Fin m → Bool,
      ψ'.ofLp y • embedState (Fin.castLEEmb (Nat.le_add_right w m))
        (fun j : Fin (w + m) => if h : w ≤ j.val then y ⟨j.val - w, by omega⟩ else false)
        (out y)).ofLp z‖ ^ 2 =
    ‖ψ'.ofLp (fun i : Fin m => z ⟨w + i.val, by omega⟩)‖ ^ 2 *
      ‖(out (fun i : Fin m => z ⟨w + i.val, by omega⟩)).ofLp
        (z ∘ Fin.castLEEmb (Nat.le_add_right w m))‖ ^ 2 := by
  let hle : w ≤ w + m := Nat.le_add_right w m
  set yz : Fin m → Bool := fun i => z ⟨w + i.val, by omega⟩
  rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single yz]
  · have hagree : AgreeOff (Fin.castLEEmb hle) z
        (fun j : Fin (w + m) => if h : w ≤ j.val then yz ⟨j.val - w, by omega⟩ else false) := by
      intro j hj
      have hjge : w ≤ j.val := by
        by_contra hlt
        exact hj ⟨j.val, not_le.mp hlt⟩ (Fin.ext rfl)
      simp only [dite_eq_left hjge, yz]
      exact congrArg z (Fin.ext (by dsimp only; omega))
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, embedState_apply, hagree, ↓reduceIte,
      norm_mul, mul_pow]
  · intro y _ hy
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, embedState_apply]
    rw [ite_eq_right, mul_zero]
    intro hagree
    apply hy
    funext i
    have hi := hagree ⟨w + i.val, by omega⟩ fun k hk => by
      have := congrArg Fin.val hk
      simp only [Fin.castLEEmb_apply, Fin.val_castLE] at this
      omega
    simpa only [show w ≤ w + i.val by omega, ↓reduceDIte, Nat.add_sub_cancel_left] using hi.symm
  · simp

/-- Exact acceptance probability of `V.decohereWitness`: a classical mixture over
computational-basis witnesses weighted by `|ψ_y|²`. -/
theorem acceptProb_decohereWitness (V : UniformUnitaryOracleVerifierFamily)
    (U : UnitaryOracle)
    (x : List Bool) (ψ : Qubits (V.decohereWitness.description x.length).witnessLength) :
    V.decohereWitness.acceptProb U x ψ =
      ∑ y : Fin (V.description x.length).witnessLength → Bool,
        ‖ψ.ofLp (y ∘ Fin.cast (V.witnessLength_decohereWitness x.length))‖ ^ 2 *
          V.acceptProb U x (ket y) := by
  let D := V.description x.length
  let w := D.width
  let m := D.witnessLength
  have hle : w ≤ w + m := Nat.le_add_right w m
  let ψ' : Qubits m := WithLp.toLp 2 fun y =>
    ψ.ofLp (y ∘ Fin.cast (V.witnessLength_decohereWitness x.length))
  let C' : Circuit (w + m) := UnitaryOracleCircuit.toCircuit (w + m) U
    (copyWitnessCodes x.length w m ++ D.instructions)
  let witEmb : Fin m ↪ Fin (w + m) :=
    blockEmb x.length (by have := (V.wellFormed x.length).input_le; dsimp only [w, m, D]; omega)
  have hrun_psi :
      Circuit.eval C' (embedState witEmb (inputState (w + m) x) ψ') =
        ∑ y : Fin m → Bool,
          ψ'.ofLp y • embedState (Fin.castLEEmb hle)
            (fun j : Fin (w + m) => if h : w ≤ j.val then y ⟨j.val - w, by omega⟩ else false)
            (V.run U x (ket y)) := by
    conv_lhs => rw [← sum_smul_ket ψ']
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [map_smul, map_smul, eval_decohereWitness_ket V U x y]
  change measureProb (Circuit.eval C' (embedState witEmb (inputState (w + m) x) ψ'))
      (accepting (w + m)) = _
  rw [hrun_psi]
  unfold measureProb
  simp_rw [norm_sq_decohereWitness_apply (w := w) (m := m) ψ' (fun y => V.run U x (ket y))]
  let eqv := (Fin.appendEquiv (α := Bool) w m).symm
  have hwpos : 0 < w := (V.wellFormed x.length).width_pos
  have hsum_reindex :
      ∑ z ∈ accepting (w + m),
        ‖ψ'.ofLp (fun i : Fin m => z ⟨w + i.val, by omega⟩)‖ ^ 2 *
          ‖(V.run U x (ket (fun i : Fin m => z ⟨w + i.val, by omega⟩))).ofLp
            (z ∘ Fin.castLEEmb hle)‖ ^ 2 =
      ∑ p ∈ (accepting w) ×ˢ (univ : Finset (Fin m → Bool)),
        ‖ψ'.ofLp p.2‖ ^ 2 * ‖(V.run U x (ket p.2)).ofLp p.1‖ ^ 2 := by
    refine Finset.sum_bij (fun z _ => eqv z) ?_ (fun _ _ _ _ h => eqv.injective h) ?_ ?_
    · intro z hz
      simp only [Finset.mem_product, mem_univ, and_true, mem_accepting hwpos, eqv,
        Fin.appendEquiv_symm_apply]
      exact (mem_accepting (by omega : 0 < w + m)).mp hz
    · intro ⟨u, y⟩ hp
      refine ⟨eqv.symm (u, y), ?_, eqv.apply_symm_apply (u, y)⟩
      rw [mem_accepting (by omega : 0 < w + m)]
      simpa only [eqv, Equiv.symm_symm, Fin.appendEquiv, Equiv.coe_fn_mk,
        show (⟨0, by omega⟩ : Fin (w + m)) = Fin.castAdd m ⟨0, hwpos⟩ from Fin.ext rfl,
        Fin.append_left] using (mem_accepting hwpos).mp (Finset.mem_product.mp hp).1
    · intro z _
      rfl
  rw [hsum_reindex, Finset.sum_product_right]
  refine Finset.sum_congr rfl fun y _ => ?_
  dsimp only
  rw [← Finset.mul_sum]
  rfl

end UniformUnitaryOracleVerifierFamily

/-! ### Embedding classical language oracles as unitary oracles -/

/-- The `k`-qubit coherent XOR permutation induced by a classical language oracle `A`:
acts as the identity for `k < 2`, and for `k = a + 2` maps
`|q₀ … q_a, b⟩ ↦ |q₀ … q_a, b ^^ languageOracleBit A q⟩`. -/
@[expose] noncomputable def languageUnitaryPerm (A : Set (List Bool)) :
    (k : ℕ) → Equiv.Perm (Fin k → Bool)
  | 0 => Equiv.refl _
  | 1 => Equiv.refl _
  | a + 2 =>
    let f : (Fin (a + 1) → Bool) → Bool := fun q => languageOracleBit A q
    let step : (Fin (a + 2) → Bool) → (Fin (a + 2) → Bool) := fun z =>
      Function.update z (Fin.last (a + 1)) (z (Fin.last (a + 1)) ^^ f (Fin.init z))
    have hinv : Function.Involutive step := fun z => by
      have hinit : Fin.init (step z) = Fin.init z := by
        funext i
        simp [step, Fin.init]
      funext j
      by_cases hj : j = Fin.last (a + 1)
      · subst hj
        simp only [step, Function.update_self, hinit]
        cases z (Fin.last (a + 1)) <;> cases f (Fin.init z) <;> rfl
      · simp [step, Function.update_of_ne hj]
    ⟨step, step, hinv, hinv⟩

/-- Coherent unitary oracle corresponding to a classical language oracle `A : Set (List Bool)`. -/
noncomputable def languageUnitaryOracle (A : Set (List Bool)) : UnitaryOracle :=
  fun k => Gate.ofPerm (languageUnitaryPerm A k)

@[simp] theorem languageUnitaryOracle_apply (A : Set (List Bool)) (k : ℕ) :
    languageUnitaryOracle A k = Gate.ofPerm (languageUnitaryPerm A k) := by
  unfold languageUnitaryOracle
  rfl

theorem languageUnitaryOracle_inv (A : Set (List Bool)) (k : ℕ) :
    (languageUnitaryOracle A k)⁻¹ = languageUnitaryOracle A k := by
  rw [languageUnitaryOracle_apply, Gate.ofPerm_inv]
  congr 1
  cases k with
  | zero => rfl
  | succ k' =>
    cases k' with
    | zero => rfl
    | succ a => rfl

private def translateOracleInstructions (a b : ℕ) (codes : OracleCircuit) :
    UnitaryOracleCircuit :=
  codes.flatMap fun
    | .gate c => [.gate c]
    | .query =>
      if 0 < a ∧ 0 < b then
        [.query ⟨false, none, List.range (a + 1)⟩]
      else []

private theorem eval_languageUnitary_range {a b m : ℕ} (A : Set (List Bool))
    (ha : 0 < a) (hb : 0 < b) (hab : a + b ≤ m)
    (hwf : (UnitaryOracleQueryCode.mk false none (List.range (a + 1))).WellFormed m)
    (ψ : Qubits m) :
    ((UnitaryOracleQueryCode.mk false none (List.range (a + 1))).toPlacedGate
      (languageUnitaryOracle A) hwf).eval ψ =
      (xorQuery (languageOracleTable A a b) (Fin.castLEEmb hab)).eval ψ := by
  conv_lhs => rw [← sum_smul_ket ψ]
  conv_rhs => rw [← sum_smul_ket ψ]
  simp only [map_sum, map_smul]
  refine Finset.sum_congr rfl fun z _ => congrArg (ψ.ofLp z • ·) ?_
  have hxor : (xorQuery (languageOracleTable A a b) (Fin.castLEEmb hab)).eval (ket z) =
      ket (Function.update z ⟨a, by omega⟩
        (z ⟨a, by omega⟩ ^^ languageOracleBit A (fun i : Fin a => z ⟨i.val, by omega⟩))) := by
    obtain ⟨⟨qr, y, w⟩, rfl⟩ := (queryRegisters (Fin.castLEEmb hab)).symm.surjective z
    rw [xorQuery_eval_ket]
    congr 1
    funext j
    by_cases hj : j = ⟨a, by omega⟩
    · subst hj
      rw [Function.update_self,
        ← show (Fin.castLEEmb hab) (Fin.natAdd a ⟨0, hb⟩) = ⟨a, by omega⟩ from Fin.ext (by simp),
        queryRegisters_symm_response, queryRegisters_symm_response, Pi.add_apply, Bool.add_eq_xor,
        languageOracleTable]
      simp only [decide_true, Bool.true_and]
      congr 2
      funext i
      rw [← show (Fin.castLEEmb hab) (Fin.castAdd b i) = ⟨i.val, by omega⟩ from Fin.ext rfl,
        queryRegisters_symm_query]
    · rw [Function.update_of_ne hj]
      by_cases hlt : j.val < a
      · rw [← show (Fin.castLEEmb hab) (Fin.castAdd b ⟨j.val, hlt⟩) = j from Fin.ext rfl,
          queryRegisters_symm_query, queryRegisters_symm_query]
      · by_cases hlt2 : j.val < a + b
        · have hne0 : j.val - a ≠ 0 := fun h0 => hj (Fin.ext (by dsimp only; omega))
          rw [← show (Fin.castLEEmb hab) (Fin.natAdd a ⟨j.val - a, by omega⟩) = j from
              Fin.ext (by simp; omega),
            queryRegisters_symm_response, queryRegisters_symm_response, Pi.add_apply,
            Bool.add_eq_xor, languageOracleTable]
          simp [hne0]
        · have hnot : ¬∃ i, Fin.castLEEmb hab i = j := fun ⟨i, hi⟩ => by
            have := congrArg Fin.val hi
            simp only [Fin.castLEEmb_apply, Fin.val_castLE] at this
            omega
          rw [queryRegisters_symm_workspace _ _ _ _ j hnot,
            queryRegisters_symm_workspace _ _ _ _ j hnot]
  rw [hxor]
  obtain ⟨a', rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  set emb := UnitaryOracleQueryCode.targetEmb hwf
  simp only [UnitaryOracleQueryCode.toPlacedGate, Bool.cond_false, languageUnitaryOracle_apply,
    PlacedGate.eval_ofPerm_ket]
  congr 1
  have hperm_eq :
      ∀ (k : ℕ) (hk : k = a' + 2) (e : Fin k ↪ Fin m) (_he : ∀ i : Fin k, (e i).val = i.val),
      (splitEquiv e).symm (languageUnitaryPerm A k (z ∘ e), (splitEquiv e z).2) =
        Function.update z ⟨a' + 1, by omega⟩
          (z ⟨a' + 1, by omega⟩ ^^
            languageOracleBit A (fun i : Fin (a' + 1) => z ⟨i.val, by omega⟩)) := by
    rintro _ rfl e he
    have hlast : e (Fin.last (a' + 1)) = ⟨a' + 1, by omega⟩ := Fin.ext (he _)
    have hinit : Fin.init (z ∘ e) = fun i : Fin (a' + 1) => z ⟨i.val, by omega⟩ :=
      funext fun i => congrArg z (Fin.ext (he i.castSucc))
    have hperm : languageUnitaryPerm A (a' + 2) (z ∘ e) =
        Function.update (z ∘ e) (Fin.last (a' + 1))
          (z ⟨a' + 1, by omega⟩ ^^
            languageOracleBit A (fun i : Fin (a' + 1) => z ⟨i.val, by omega⟩)) := by
      simp only [languageUnitaryPerm, Equiv.coe_fn_mk, hinit, Function.comp_apply, hlast]
    rw [hperm, splitEquiv_symm_update, hlast]
  exact hperm_eq _ List.length_range emb fun i => by simp [emb, UnitaryOracleQueryCode.targetEmb]

private theorem translateOracleInstructions_eval {a b m : ℕ} (A : Set (List Bool))
    (hab : a + b ≤ m) (codes : OracleCircuit) (ψ : Qubits m) :
    Circuit.eval
      (UnitaryOracleCircuit.toCircuit m (languageUnitaryOracle A)
        (translateOracleInstructions a b codes)) ψ =
    Circuit.eval (OracleCircuit.toCircuit m (languageOracleTable A a b) codes) ψ := by
  induction codes generalizing ψ with
  | nil => rfl
  | cons g gs ih =>
    cases g with
    | gate c =>
      simp only [translateOracleInstructions, List.flatMap_cons, List.singleton_append,
        UnitaryOracleCircuit.toCircuit, List.filterMap_cons, UnitaryOracleGateCode.toPlacedGate?,
        OracleCircuit.toCircuit, OracleGateCode.toPlacedGate?]
      cases hc : PhaseGateCode.toPlacedGate? m c with
      | none => exact ih ψ
      | some pg =>
        simp only [Circuit.eval_cons]
        exact ih (pg.eval ψ)
    | query =>
      have hcons : translateOracleInstructions a b (.query :: gs) =
          (if 0 < a ∧ 0 < b then [.query ⟨false, none, List.range (a + 1)⟩] else []) ++
            translateOracleInstructions a b gs := rfl
      rw [hcons, UnitaryOracleCircuit.toCircuit_append, Circuit.eval_append]
      simp only [OracleCircuit.toCircuit, List.filterMap_cons, OracleGateCode.toPlacedGate?,
        hab, ↓reduceDIte, Circuit.eval_cons]
      by_cases hpos : 0 < a ∧ 0 < b
      · rw [ite_eq_left hpos]
        simp only [UnitaryOracleCircuit.toCircuit, List.filterMap_cons, List.filterMap_nil,
          UnitaryOracleGateCode.toPlacedGate?]
        have hwf : (UnitaryOracleQueryCode.mk false none (List.range (a + 1))).WellFormed m :=
          ⟨List.nodup_range, fun w hw => by rw [List.mem_range] at hw; omega,
            fun _ hc => by cases hc⟩
        rw [dite_eq_left hwf, Circuit.eval_cons, Circuit.eval_nil,
          eval_languageUnitary_range A hpos.1 hpos.2 hab hwf ψ]
        exact ih ((xorQuery (languageOracleTable A a b) (Fin.castLEEmb hab)).eval ψ)
      · rw [ite_eq_right hpos]
        simp only [UnitaryOracleCircuit.toCircuit, List.filterMap_nil, Circuit.eval_nil]
        have hid : (xorQuery (languageOracleTable A a b) (Fin.castLEEmb hab)).eval ψ = ψ := by
          have hzero : languageOracleTable A a b = fun _ _ => false := by
            funext q i
            by_cases hb : 0 < b
            · have ha0 : a = 0 := by omega
              subst ha0
              simp [languageOracleTable, languageOracleBit]
            · exact absurd i.isLt (by omega)
          rw [hzero]
          ext z
          obtain ⟨⟨q, y, w⟩, rfl⟩ := (queryRegisters (Fin.castLEEmb hab)).symm.surjective z
          rw [xorQuery_eval_apply]
          have : (y + fun _ => false) = y := by funext i; simp [Pi.add_apply, Bool.add_eq_xor]
          rw [this]
        rw [hid]
        exact ih ψ

private abbrev translateOracleStep (p : (ℕ × ℕ) × OracleGateCode) :
    List UnitaryOracleGateCode :=
  (match p.2 with | .gate c => some c | .query => none).elim
    (if 0 < p.1.1 ∧ 0 < p.1.2 then
      [UnitaryOracleGateCode.query ⟨false, none, List.range (p.1.1 + 1)⟩]
    else [])
    (fun c => [UnitaryOracleGateCode.gate c])

private abbrev ofOracleCircuitFamilyDesc (F : UniformOracleCircuitFamily) (ℓ : ℕ) :
    UnitaryOracleCircuitDescription :=
  { width := (F.description 0 ℓ).width
    witnessLength := 0
    instructions :=
      (shiftInputRightCodes ℓ).map (fun g => .gate ⟨false, g⟩) ++
        translateOracleInstructions (F.description 0 ℓ).queryWidth
          (F.description 0 ℓ).responseWidth (F.description 0 ℓ).instructions }

private theorem computableInPolyTime_translateOracleStep :
    ComputableInPolyTime translateOracleStep
      (encProd (encProd encUnary encUnary) encOracleGateCode)
      (encList encUnitaryOracleGateCode) := by
  have hopt : ComputableInPolyTime
      (fun g : OracleGateCode => match g with | .gate c => some c | .query => none)
      encOracleGateCode (encOption encPhaseGateCode) :=
    ComputableInPolyTime.id'.of_enc_eq fun g => by cases g <;> rfl
  have hc1 : ComputableInPolyTime (fun p : (ℕ × ℕ) × OracleGateCode => decide (0 < p.1.1))
      (encProd (encProd encUnary encUnary) encOracleGateCode) encBool := by polytime
  have hc2 : ComputableInPolyTime (fun p : (ℕ × ℕ) × OracleGateCode => decide (0 < p.1.2))
      (encProd (encProd encUnary encUnary) encOracleGateCode) encBool := by polytime
  have hcond : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × OracleGateCode => decide (0 < p.1.1 ∧ 0 < p.1.2))
      (encProd (encProd encUnary encUnary) encOracleGateCode) encBool :=
    (hc1.ite hc2 (.const false)).of_enc_eq fun p => congrArg encBool (by
      by_cases h1 : 0 < p.1.1 <;> by_cases h2 : 0 < p.1.2 <;> simp [h1, h2])
  have hqcode : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × OracleGateCode =>
        [UnitaryOracleGateCode.query ⟨false, none, List.range (p.1.1 + 1)⟩])
      (encProd (encProd encUnary encUnary) encOracleGateCode)
      (encList encUnitaryOracleGateCode) := by
    open scoped UnitaryOracleQueryCode in
    fun_prop
  exact ComputableInPolyTime.optionElimWithInput
    (hopt.comp (by polytime))
    (ComputableInPolyTime.ite_decide hcond hqcode (.const []))
    (by fun_prop)

private theorem ofOracleCircuitFamily_computableInPolyTime (F : UniformOracleCircuitFamily) :
    ComputableInPolyTime (ofOracleCircuitFamilyDesc F) encUnary
      encUnitaryOracleCircuitDescription := by
  open scoped OracleInputSize OracleCircuitDescription UnitaryOracleCircuitDescription in
  have hd := F.computableInPolyTime_description
  have hin : ComputableInPolyTime (fun ℓ : ℕ => OracleInputSize.mk 0 ℓ)
      encUnary encOracleInputSize := by fun_prop
  have hD : ComputableInPolyTime (fun ℓ => F.description 0 ℓ)
      encUnary encOracleCircuitDescription := hd.comp hin
  have htrans : ComputableInPolyTime
      (fun ℓ => translateOracleInstructions (F.description 0 ℓ).queryWidth
        (F.description 0 ℓ).responseWidth (F.description 0 ℓ).instructions)
      encUnary (encList encUnitaryOracleGateCode) := by
    have hfm : ComputableInPolyTime
        (fun ℓ => (F.description 0 ℓ).instructions.flatMap fun g =>
          translateOracleStep
            (((F.description 0 ℓ).queryWidth, (F.description 0 ℓ).responseWidth), g))
        encUnary (encList encUnitaryOracleGateCode) :=
      ComputableInPolyTime.flatMapWith
        (f := translateOracleStep)
        (par := fun ℓ => ((F.description 0 ℓ).queryWidth, (F.description 0 ℓ).responseWidth))
        (list := fun ℓ => (F.description 0 ℓ).instructions)
        computableInPolyTime_translateOracleStep (by fun_prop) (by fun_prop)
    exact hfm.of_enc_eq fun ℓ => congrArg (encList encUnitaryOracleGateCode) (by
      unfold translateOracleInstructions
      congr 1
      funext g
      cases g <;> rfl)
  fun_prop

private theorem ofOracleCircuitFamily_wellFormed (F : UniformOracleCircuitFamily) (ℓ : ℕ) :
    (ofOracleCircuitFamilyDesc F ℓ).WellFormed ℓ := by
  have hwf := F.wellFormed 0 ℓ
  have hle : ℓ + 1 ≤ (F.description 0 ℓ).width := by
    have h := hwf.input_le
    change 2 * 0 + 1 + ℓ + (F.description 0 ℓ).quantumInputWidth ≤ (F.description 0 ℓ).width at h
    omega
  refine ⟨F.width_zero_pos ℓ, ?_, fun g hg => ?_⟩
  · dsimp only [ofOracleCircuitFamilyDesc]
    omega
  · dsimp only [ofOracleCircuitFamilyDesc] at hg ⊢
    rcases List.mem_append.mp hg with hg | hg
    · obtain ⟨gc, hgc, rfl⟩ := List.mem_map.mp hg
      exact (isClassical_shiftInputRightCodes hle gc hgc).2
    · obtain ⟨inst, hinst, hmem⟩ := List.mem_flatMap.mp hg
      have hinst_wf := hwf.instructions inst hinst
      cases inst with
      | gate c =>
        rw [List.mem_singleton.mp hmem]
        exact hinst_wf
      | query =>
        dsimp only at hmem
        split_ifs at hmem with hpos
        · rw [List.mem_singleton.mp hmem]
          refine ⟨List.nodup_range, fun w hw => ?_, fun _ hc => by cases hc⟩
          rw [List.mem_range] at hw
          have hq := hwf.query_le
          omega
        · simp at hmem

private def UniformUnitaryOracleVerifierFamily.ofOracleCircuitFamily
    (F : UniformOracleCircuitFamily) : UniformUnitaryOracleVerifierFamily where
  description := ofOracleCircuitFamilyDesc F
  computableInPolyTime_description := ofOracleCircuitFamily_computableInPolyTime F
  wellFormed := ofOracleCircuitFamily_wellFormed F

private theorem UniformUnitaryOracleVerifierFamily.witnessLength_ofOracleCircuitFamily
    (F : UniformOracleCircuitFamily) (ℓ : ℕ) :
    ((UniformUnitaryOracleVerifierFamily.ofOracleCircuitFamily F).description ℓ).witnessLength =
      0 :=
  rfl

private theorem description_ofOracleCircuitFamily (F : UniformOracleCircuitFamily) (ℓ : ℕ) :
    (UniformUnitaryOracleVerifierFamily.ofOracleCircuitFamily F).description ℓ =
      { width := (F.description 0 ℓ).width
        witnessLength := 0
        instructions :=
          (shiftInputRightCodes ℓ).map (fun g => .gate ⟨false, g⟩) ++
            translateOracleInstructions (F.description 0 ℓ).queryWidth
              (F.description 0 ℓ).responseWidth (F.description 0 ℓ).instructions } :=
  rfl

private theorem UniformUnitaryOracleVerifierFamily.acceptProb_ofOracleCircuitFamily
    (F : UniformOracleCircuitFamily) (A : Set (List Bool)) (x : List Bool)
    (y : Fin ((UniformUnitaryOracleVerifierFamily.ofOracleCircuitFamily F).description
      x.length).witnessLength → Bool) :
    (UniformUnitaryOracleVerifierFamily.ofOracleCircuitFamily F).acceptProb
        (languageUnitaryOracle A) x (ket y) =
      F.languageAcceptProb A x := by
  let D := F.description 0 x.length
  have hwf := F.wellFormed 0 x.length
  have hle : x.length + 1 ≤ D.width := by
    have h := hwf.input_le
    change 2 * 0 + 1 + x.length + D.quantumInputWidth ≤ D.width at h
    omega
  have hglue : glue ((UniformUnitaryOracleVerifierFamily.ofOracleCircuitFamily F).witnessQubits
      x.length) y
      (inputState ((UniformUnitaryOracleVerifierFamily.ofOracleCircuitFamily F).description
        x.length).width x) =
      inputState ((UniformUnitaryOracleVerifierFamily.ofOracleCircuitFamily F).description
        x.length).width x := by
    funext j
    exact glue_of_not _ _ _ fun i => by
      have h0 : i.val < 0 := (witnessLength_ofOracleCircuitFamily F x.length) ▸ i.isLt
      exact absurd h0 (Nat.not_lt_zero _)
  rw [acceptProb, run, initialState, embedState_ket, hglue,
    UniformOracleCircuitFamily.languageAcceptProb_eq, F.languageRun_eq,
    description_ofOracleCircuitFamily]
  dsimp only
  rw [UnitaryOracleCircuit.toCircuit_append, Circuit.eval_append,
    UnitaryOracleCircuit.toCircuit_map_gateCode,
    Circuit.eval_ofCodes_ket (isClassical_shiftInputRightCodes hle),
    classicalRun_shiftInputRightCodes_inputState x hle,
    translateOracleInstructions_eval A hwf.query_le]

end Cslib.Quantum

namespace Cslib.Complexity

open Quantum Turing.MultiTapeTM

variable {α : Type} {enc : α ↪ List Bool} {U : UnitaryOracle}

/-- **`QMA^U`**: decision problems verified by a polynomial-time uniform unitary-oracle quantum
verifier accepting a unit quantum witness state with completeness `2 / 3` and soundness `1 / 3`
[Aaronson and Kuperberg][AaronsonKuperberg2007], Section 2. -/
@[expose] def QMAWithUnitaryOracle (U : UnitaryOracle) (enc : α ↪ List Bool) : Set (Set α) :=
  {L | ∃ V : UniformUnitaryOracleVerifierFamily, ∀ a,
    (a ∈ L → ∃ ψ : Qubits (V.description (enc a).length).witnessLength,
        ‖ψ‖ = 1 ∧ 2 / 3 ≤ V.acceptProb U (enc a) ψ) ∧
    (a ∉ L → ∀ ψ : Qubits (V.description (enc a).length).witnessLength,
        ‖ψ‖ = 1 → V.acceptProb U (enc a) ψ ≤ 1 / 3)}

/-- **`QCMA^U`**: decision problems verified by a polynomial-time uniform unitary-oracle quantum
verifier restricted to classical bitstring witnesses (supplied as computational basis states
`ket y`), with completeness `2 / 3` and soundness `1 / 3`
[Aaronson and Kuperberg][AaronsonKuperberg2007], Section 2. -/
@[expose] def QCMAWithUnitaryOracle (U : UnitaryOracle) (enc : α ↪ List Bool) : Set (Set α) :=
  {L | ∃ V : UniformUnitaryOracleVerifierFamily, ∀ a,
    (a ∈ L → ∃ y : Fin (V.description (enc a).length).witnessLength → Bool,
        2 / 3 ≤ V.acceptProb U (enc a) (ket y)) ∧
    (a ∉ L → ∀ y : Fin (V.description (enc a).length).witnessLength → Bool,
        V.acceptProb U (enc a) (ket y) ≤ 1 / 3)}

/-- **`BQP^U`**: decision problems decided by a witness-free polynomial-time uniform unitary-oracle
quantum circuit family with bounded two-sided error `(2 / 3, 1 / 3)`. -/
@[expose] def BQPWithUnitaryOracle (U : UnitaryOracle) (enc : α ↪ List Bool) : Set (Set α) :=
  {L | ∃ V : UniformUnitaryOracleVerifierFamily,
    (∀ ℓ, (V.description ℓ).witnessLength = 0) ∧
    ∀ a,
      (a ∈ L → 2 / 3 ≤ V.acceptProb U (enc a) (ket fun _ => false)) ∧
      (a ∉ L → V.acceptProb U (enc a) (ket fun _ => false) ≤ 1 / 3)}

/-- **`BQP^U ⊆ QCMA^U`**: a witness-free verifier is a `QCMA^U` verifier with `0` witness bits. -/
theorem BQPWithUnitaryOracle_subset_QCMAWithUnitaryOracle (U : UnitaryOracle)
    (enc : α ↪ List Bool) :
    BQPWithUnitaryOracle U enc ⊆ QCMAWithUnitaryOracle U enc := by
  rintro L ⟨V, hw, hV⟩
  refine ⟨V, fun a => ⟨fun ha => ⟨fun _ => false, (hV a).1 ha⟩, fun ha y => ?_⟩⟩
  have hy : y = fun _ => false := by
    funext i
    have h0 : i.val < 0 := hw (enc a).length ▸ i.isLt
    exact absurd h0 (Nat.not_lt_zero _)
  rw [hy]
  exact (hV a).2 ha

/-- Witness-decoherence transfer of completeness `2 / 3` and soundness `1 / 3` from classical
basis witnesses to arbitrary unit quantum witnesses. -/
theorem decohereWitness_mixture_bounds
    {V : UniformUnitaryOracleVerifierFamily} {ℓ : ℕ}
    {p : Qubits (V.description ℓ).witnessLength → ℝ}
    {q : Qubits (V.decohereWitness.description ℓ).witnessLength → ℝ}
    (hdec : ∀ ψ, q ψ = ∑ y : Fin (V.description ℓ).witnessLength → Bool,
      ‖ψ.ofLp (y ∘ Fin.cast (V.witnessLength_decohereWitness ℓ))‖ ^ 2 * p (ket y))
    {P : Prop}
    (hV : (P → ∃ y : Fin (V.description ℓ).witnessLength → Bool, 2 / 3 ≤ p (ket y)) ∧
      (¬P → ∀ y : Fin (V.description ℓ).witnessLength → Bool, p (ket y) ≤ 1 / 3)) :
    (P → ∃ ψ : Qubits (V.decohereWitness.description ℓ).witnessLength,
        ‖ψ‖ = 1 ∧ 2 / 3 ≤ q ψ) ∧
      (¬P → ∀ ψ : Qubits (V.decohereWitness.description ℓ).witnessLength,
        ‖ψ‖ = 1 → q ψ ≤ 1 / 3) := by
  refine ⟨fun ha => ?_, fun ha ψ hψ => ?_⟩
  · obtain ⟨y, hy⟩ := hV.1 ha
    let y' : Fin (V.decohereWitness.description ℓ).witnessLength → Bool :=
      y ∘ Fin.cast (V.witnessLength_decohereWitness ℓ)
    refine ⟨ket y', norm_ket y', ?_⟩
    rw [hdec, Finset.sum_eq_single y]
    · dsimp only [y']
      simpa only [ket_apply, ↓reduceIte, norm_one, one_pow, one_mul] using hy
    · intro z _ hzy
      have hne : z ∘ Fin.cast (V.witnessLength_decohereWitness ℓ) ≠ y' := fun h => hzy <|
        funext fun i => congrFun h (Fin.cast (V.witnessLength_decohereWitness ℓ).symm i)
      rw [ket_apply, ite_eq_right hne, norm_zero, zero_pow two_ne_zero, zero_mul]
    · simp
  · rw [hdec]
    calc ∑ y : Fin (V.description ℓ).witnessLength → Bool,
            ‖ψ.ofLp (y ∘ Fin.cast (V.witnessLength_decohereWitness ℓ))‖ ^ 2 * p (ket y)
        ≤ ∑ y : Fin (V.description ℓ).witnessLength → Bool,
            ‖ψ.ofLp (y ∘ Fin.cast (V.witnessLength_decohereWitness ℓ))‖ ^ 2 * (1 / 3 : ℝ) :=
          Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hV.2 ha y) (sq_nonneg _)
      _ = (∑ z, ‖ψ.ofLp z‖ ^ 2) * (1 / 3 : ℝ) := by
          rw [← Finset.sum_mul]
          congr 1
      _ = 1 / 3 := by rw [← EuclideanSpace.norm_sq_eq, hψ, one_pow, one_mul]

/-- **`QCMA^U ⊆ QMA^U`**: copying the classical witness bits onto fresh ancillas via CNOT gates
decoheres any quantum witness into a classical mixture of computational-basis witnesses,
preserving completeness on basis witnesses and preserving soundness on every unit quantum state. -/
theorem QCMAWithUnitaryOracle_subset_QMAWithUnitaryOracle (U : UnitaryOracle)
    (enc : α ↪ List Bool) :
    QCMAWithUnitaryOracle U enc ⊆ QMAWithUnitaryOracle U enc := by
  rintro L ⟨V, hV⟩
  exact ⟨V.decohereWitness, fun a =>
    decohereWitness_mixture_bounds (V.acceptProb_decohereWitness U (enc a)) (hV a)⟩

/-- **Classical language-oracle embedding (`BQP^A ⊆ BQP^{U_A}`)**: every uniform classical-oracle
quantum circuit family embeds into a witness-free unitary-oracle family querying
`languageUnitaryOracle A`. -/
theorem BQPWithOracle_subset_BQPWithUnitaryOracle (A : Set (List Bool)) (enc : α ↪ List Bool) :
    BQPWithOracle A enc ⊆ BQPWithUnitaryOracle (languageUnitaryOracle A) enc := by
  intro L hL
  obtain ⟨F, hF⟩ := mem_BQPWithOracle.mp hL
  refine ⟨UniformUnitaryOracleVerifierFamily.ofOracleCircuitFamily F,
    fun ℓ => UniformUnitaryOracleVerifierFamily.witnessLength_ofOracleCircuitFamily F ℓ,
    fun a => ?_⟩
  simpa only [UniformUnitaryOracleVerifierFamily.acceptProb_ofOracleCircuitFamily] using hF a

end Cslib.Complexity
