/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Oracle.QMA.Reflection
import CslibFrontier.Computability.Circuit.Quantum.Controlled
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-!
# 1-Query `QMA^U` Verifier for the Unitary Marked-State Language

For any reflection oracle `U` (`Cslib.Quantum.IsReflectionOracle U`), the unary language
`unitaryMarkedLanguage U = {1^n | n ≥ 1 ∧ U n ≠ 1}` is verified in `QMAWithUnitaryOracle U` with
exact completeness `1` and exact soundness `0` using a single controlled-`U_n` query
[Aaronson and Kuperberg][AaronsonKuperberg2007], Section 3.

On an input `x : List Bool` of length `n ≥ 1`, `Cslib.Quantum.markedStateVerifier` allocates
`3 * n + 3` qubits (`0, …, n - 1` for `x`; `n, …, 2n - 1` for the `n`-qubit quantum witness `|w⟩`;
`2n, …, 3n` for a running `Toffoli` chain computing `AND_{i < n} x_i` into wire `3n`; `3n + 1`
for the phase-kickback control qubit; `3n + 2` for the output bit) and executes:

1. `NOT` on `2n` followed by `n` Toffoli gates computing `x.all id` into qubit `3n`;
2. `H` on `3n + 1`, one controlled-`U_n` query controlled by `3n + 1` on wires `n, …, 2n - 1`,
   and `H` on `3n + 1`;
3. `Toffoli(3n, 3n + 1 → 3n + 2)` followed by `swapWireCodes 0 (3n + 2)`.

When `x = 1^n` and `U n = reflectGate ψ hψ`, supplying witness `ψ` kicks back phase `-1` onto
the `|1⟩` branch of `3n + 1`, so the second Hadamard rotates `|−⟩ ↦ |1⟩` and the verifier accepts
with probability `1`. When `x ≠ 1^n` or `U n = 1`, qubit `3n + 2` remains `0` on every basis
component of the final state before the swap, so the verifier accepts with probability `0` on every
unit witness state.

## Main definitions

* `Cslib.Quantum.markedStateVerifier`: the polynomial-time uniform 1-query `QMA^U` verifier family.

## Main results

* `Cslib.Quantum.markedStateVerifier_query_inv`,
  `Cslib.Quantum.markedStateVerifier_queryCount`,
  `Cslib.Quantum.markedStateVerifier_queryCountAt`: forward-only (`q.inv = false`), total (`1` for
  `ℓ ≥ 1`, `0` for `ℓ = 0`), and arity-`m` (`1` when `ℓ ≠ 0 ∧ m = ℓ`, `0` otherwise) query
  specifications.
* `Cslib.Quantum.markedStateVerifier_acceptProb_yes`: exact completeness `1` on `1^n` when
  `U n = reflectGate ψ hψ`.
* `Cslib.Quantum.markedStateVerifier_acceptProb_no_of_one`: exact soundness `0` on any input `x`
  when `U x.length = 1`.
* `Cslib.Quantum.markedStateVerifier_acceptProb_no_of_not_all_true`: exact soundness `0` on any
  input not of the form `1^n` (`n ≥ 1`).
* `Cslib.Quantum.markedStateVerifier_acceptProb_no_of_not_mem`: exact soundness `0` on every
  non-member `x ∉ unitaryMarkedLanguage U`.
* `Cslib.Complexity.unitaryMarkedLanguage_mem_QMAWithUnitaryOracle`:
  `IsReflectionOracle U → unitaryMarkedLanguage U ∈ QMAWithUnitaryOracle U encBits`.

## References

* [S. Aaronson, G. Kuperberg, *Quantum Versus Classical Proofs and Advice*][AaronsonKuperberg2007],
  Section 3
-/

public section

namespace Cslib.Quantum

open Finset Matrix Turing.MultiTapeTM

/-! ### Circuit building blocks for the 1-query marked-state verifier -/

/-- Classical suffix gates XORing `qubit (3 * n) ∧ qubit (3 * n + 1)` into ancilla `3 * n + 2`
(computing AND when `3 * n + 2` starts in `false`) and swapping into output qubit `0`. -/
private def finishCheckCodes (n : ℕ) : List GateCode :=
  ⟨false, 3 * n + 2, [3 * n, 3 * n + 1]⟩ :: GateCode.swapWireCodes 0 (3 * n + 2)

/-- Ordered list of `n` witness qubit indices `[n, …, 2 * n - 1]` (or `[]` when `n = 0`). -/
private def witnessWireList (n : ℕ) : List ℕ :=
  (List.range n).map (· + n)

/-- Full 1-query Hadamard-test unitary-oracle instruction list for input length `n` (used by
`markedVerifierDesc` for `n ≥ 1`; `n = 0` uses `[]`). -/
private def markedVerifierInstructions (n : ℕ) : UnitaryOracleCircuit :=
  (GateCode.checkAllTrueCodes (2 * n) n).map (fun g => .gate ⟨false, g⟩) ++
    hadamardTestCodes (3 * n + 1) (witnessWireList n) ++
    (finishCheckCodes n).map (fun g => .gate ⟨false, g⟩)

/-- Circuit description for `markedStateVerifier` at input length `ℓ`. -/
private def markedVerifierDesc (ℓ : ℕ) : UnitaryOracleCircuitDescription :=
  if ℓ = 0 then
    { width := 1, witnessLength := 0, instructions := [] }
  else
    { width := 3 * ℓ + 3, witnessLength := ℓ, instructions := markedVerifierInstructions ℓ }

private theorem isClassical_finishCheckCodes (n : ℕ) :
    GateCode.IsClassical (3 * n + 3) (finishCheckCodes n) := by
  intro g hg
  rcases List.mem_cons.mp hg with rfl | hg
  · refine ⟨rfl, by simp, by simp, fun q hq => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    omega
  · exact GateCode.isClassical_swapWireCodes (by omega) (by omega) (by omega) g hg

private theorem witnessWireList_wellFormed (n : ℕ) :
    (UnitaryOracleQueryCode.mk false (some (3 * n + 1)) (witnessWireList n)).WellFormed
      (3 * n + 3) :=
  ⟨List.nodup_range.map fun _ _ h => by omega,
    fun _ hw => by obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw; rw [List.mem_range] at hi; omega,
    fun _ hc => by
      cases hc
      exact ⟨by omega, fun hmem => by
        obtain ⟨i, hi, heq⟩ := List.mem_map.mp hmem
        rw [List.mem_range] at hi
        omega⟩⟩

private theorem markedVerifierDesc_wellFormed (ℓ : ℕ) : (markedVerifierDesc ℓ).WellFormed ℓ := by
  unfold markedVerifierDesc
  split_ifs with h0
  · subst h0
    exact ⟨Nat.one_pos, Nat.zero_le 1, fun _ h => by cases h⟩
  · refine ⟨by dsimp only; omega, by dsimp only; omega, fun g hg => ?_⟩
    dsimp only at hg ⊢
    rcases List.mem_append.mp hg with hg1 | hg2
    · rcases List.mem_append.mp hg1 with hg1a | hg1b
      · obtain ⟨gc, hgc, rfl⟩ := List.mem_map.mp hg1a
        exact (GateCode.isClassical_checkAllTrueCodes (by omega) (by omega) gc hgc).2
      · exact wellFormed_hadamardTestCodes (witnessWireList_wellFormed ℓ) g hg1b
    · obtain ⟨gc, hgc, rfl⟩ := List.mem_map.mp hg2
      exact (isClassical_finishCheckCodes ℓ gc hgc).2

/-- **The 1-query polynomial-time uniform `QMA^U` verifier family** for
`unitaryMarkedLanguage U` [Aaronson and Kuperberg][AaronsonKuperberg2007], Section 3. -/
def markedStateVerifier : UniformUnitaryOracleVerifierFamily where
  description := markedVerifierDesc
  computableInPolyTime_description := by
    open scoped UnitaryOracleCircuitDescription UnitaryOracleQueryCode in
    have hcheck : ComputableInPolyTime (fun n => GateCode.checkAllTrueCodes (2 * n) n)
        encUnary (encList encGateCode) := by
      unfold GateCode.checkAllTrueCodes
      fun_prop
    have hfin : ComputableInPolyTime finishCheckCodes encUnary (encList encGateCode) := by
      unfold finishCheckCodes GateCode.swapWireCodes
      fun_prop
    have hwires : ComputableInPolyTime witnessWireList encUnary (encList encUnary) := by
      unfold witnessWireList
      fun_prop
    have hmid : ComputableInPolyTime (fun n => hadamardTestCodes (3 * n + 1) (witnessWireList n))
        encUnary (encList encUnitaryOracleGateCode) := by
      unfold hadamardTestCodes
      fun_prop
    have hinst : ComputableInPolyTime markedVerifierInstructions encUnary
        (encList encUnitaryOracleGateCode) := by
      unfold markedVerifierInstructions
      fun_prop
    have hcond : ComputableInPolyTime (fun ℓ : ℕ => decide (ℓ = 0)) encUnary encBool :=
      (ComputableInPolyTime.unary_lt.comp
        ((ComputableInPolyTime.id' (α := ℕ)).prod (.const 1))).of_enc_eq fun ℓ =>
        congrArg encBool (by by_cases h : ℓ = 0 <;> simp [h])
    unfold markedVerifierDesc
    exact ComputableInPolyTime.ite_decide hcond (.const _) (by fun_prop)
  wellFormed := markedVerifierDesc_wellFormed

private theorem countP_markedVerifierInstructions (n : ℕ) (p : UnitaryOracleGateCode → Bool)
    (hp : ∀ c, p (.gate c) = false) :
    (markedVerifierInstructions n).countP p =
      if p (.query ⟨false, some (3 * n + 1), witnessWireList n⟩) then 1 else 0 := by
  unfold markedVerifierInstructions hadamardTestCodes
  rw [List.countP_append, List.countP_append,
    UnitaryOracleCircuit.countP_map_gateCode_eq_zero p hp,
    UnitaryOracleCircuit.countP_map_gateCode_eq_zero p hp,
    zero_add, add_zero,
    List.countP_cons, List.countP_cons, List.countP_cons, List.countP_nil]
  simp [hp]

/-- Register width of `markedStateVerifier` at input length `ℓ`: `1` for `ℓ = 0`, and `3 * ℓ + 3`
for `ℓ ≠ 0`. -/
theorem markedStateVerifier_width (ℓ : ℕ) :
    (markedStateVerifier.description ℓ).width = if ℓ = 0 then 1 else 3 * ℓ + 3 := by
  change (markedVerifierDesc ℓ).width = _
  unfold markedVerifierDesc
  split_ifs <;> rfl

/-- Witness length of `markedStateVerifier` equals `ℓ` for every input length `ℓ`. -/
theorem markedStateVerifier_witnessLength (ℓ : ℕ) :
    (markedStateVerifier.description ℓ).witnessLength = ℓ := by
  change (markedVerifierDesc ℓ).witnessLength = ℓ
  unfold markedVerifierDesc
  split_ifs with h0
  · exact h0.symm
  · rfl

/-- `markedStateVerifier` makes only forward oracle queries (`inv = false`; matching
`UniformUnitaryOracleVerifierFamily.IsForwardOnly` without widening imports). -/
theorem markedStateVerifier_query_inv {ℓ : ℕ} {q : UnitaryOracleQueryCode}
    (hq : UnitaryOracleGateCode.query q ∈ (markedStateVerifier.description ℓ).instructions) :
    q.inv = false := by
  change UnitaryOracleGateCode.query q ∈ (markedVerifierDesc ℓ).instructions at hq
  unfold markedVerifierDesc at hq
  split_ifs at hq with h0
  · cases hq
  · dsimp only at hq
    rcases List.mem_append.mp hq with h1 | h2
    · rcases List.mem_append.mp h1 with h1a | h1b
      · exact absurd h1a (UnitaryOracleCircuit.query_not_mem_map_gateCode q _)
      · simp only [hadamardTestCodes, List.mem_cons, List.not_mem_nil, or_false] at h1b
        rcases h1b with h | h | h <;> cases h
        rfl
    · exact absurd h2 (UnitaryOracleCircuit.query_not_mem_map_gateCode q _)

/-- `markedStateVerifier` makes `0` queries on empty inputs and `1` query on every input of
length `ℓ ≥ 1`. -/
theorem markedStateVerifier_queryCount (ℓ : ℕ) :
    (markedStateVerifier.description ℓ).instructions.queryCount = if ℓ = 0 then 0 else 1 := by
  change (markedVerifierDesc ℓ).instructions.queryCount = _
  unfold markedVerifierDesc
  split_ifs with h0
  · rfl
  · simpa [UnitaryOracleCircuit.queryCount, UnitaryOracleGateCode.isQuery] using
      countP_markedVerifierInstructions ℓ UnitaryOracleGateCode.isQuery fun _ => rfl

/-- Number of arity-`m` oracle queries made by `markedStateVerifier` at input length `ℓ`: `1`
when `ℓ ≠ 0 ∧ m = ℓ`, and `0` otherwise. -/
theorem markedStateVerifier_queryCountAt (ℓ m : ℕ) :
    (markedStateVerifier.description ℓ).instructions.queryCountAt m =
      if ℓ ≠ 0 ∧ m = ℓ then 1 else 0 := by
  change (markedVerifierDesc ℓ).instructions.queryCountAt m = _
  unfold markedVerifierDesc
  by_cases h0 : ℓ = 0
  · subst h0; rfl
  · simp only [h0, ↓reduceIte, ne_eq, not_false_eq_true, true_and]
    rw [UnitaryOracleCircuit.queryCountAt,
      countP_markedVerifierInstructions ℓ (UnitaryOracleGateCode.isQueryAt m) fun _ => rfl]
    simp [UnitaryOracleGateCode.isQueryAt, witnessWireList, eq_comm]

/-! ### Exact classical prefix and suffix semantics -/

private theorem readBit_finishCheckCodes_zero (n : ℕ) (z : Fin (3 * n + 3) → Bool)
    (hz2 : readBit z (3 * n + 2) = false) :
    (GateCode.classicalRun (finishCheckCodes n) z) ⟨0, by omega⟩ =
      (readBit z (3 * n) && readBit z (3 * n + 1)) := by
  rw [finishCheckCodes, GateCode.classicalRun_cons]
  set y := GateCode.classicalStep ⟨false, 3 * n + 2, [3 * n, 3 * n + 1]⟩ z
  have hy : readBit y (3 * n + 2) = (readBit z (3 * n) && readBit z (3 * n + 1)) := by
    rw [GateCode.readBit_classicalStep]
    simp only [show 3 * n + 2 < 3 * n + 3 by omega,
      and_true, decide_true, Bool.true_and, List.all_cons, List.all_nil, Bool.and_true, hz2,
      Bool.false_xor]
  have hswap := GateCode.readBit_classicalRun_swapWireCodes (by omega : 0 ≠ 3 * n + 2)
    (by omega : 0 < 3 * n + 3) (by omega : 3 * n + 2 < 3 * n + 3) y
  rw [readBit_of_lt _ (by omega : 0 < 3 * n + 3)] at hswap
  exact hswap.trans hy

/-! ### Exact completeness `1` and soundness `0` of `markedStateVerifier` -/

private theorem eval_markedVerifierInstructions (U : UnitaryOracle) (n : ℕ) (x : List Bool)
    (ψ : Qubits n) :
    let W := 3 * n + 3
    let e : Fin n ↪ Fin W := blockEmb n (by omega : n + n ≤ W)
    (UnitaryOracleCircuit.toCircuit W U (markedVerifierInstructions n)).eval
        (embedState e (inputState W x) ψ) =
      (Circuit.ofCodes W (finishCheckCodes n)).eval
        ((UnitaryOracleCircuit.toCircuit W U
            (hadamardTestCodes (3 * n + 1) (witnessWireList n))).eval
          (embedState e
            (GateCode.classicalRun (GateCode.checkAllTrueCodes (2 * n) n) (inputState W x))
            ψ)) := by
  intro W e
  unfold markedVerifierInstructions
  rw [UnitaryOracleCircuit.toCircuit_append, UnitaryOracleCircuit.toCircuit_append,
    Circuit.eval_append, Circuit.eval_append,
    UnitaryOracleCircuit.toCircuit_map_gateCode, UnitaryOracleCircuit.toCircuit_map_gateCode,
    eval_checkAllTrueCodes_embedState (by omega) (by omega) e
      (fun i => by simp only [e, blockEmb_apply_val]; omega)
      (fun i => by simp only [e, blockEmb_apply_val]; omega)]

private theorem measureProb_finishCheckCodes_eq_one {n : ℕ} {midState : Qubits (3 * n + 3)}
    (hnorm : ‖midState‖ = 1)
    (hsupp : ∀ z, midState.ofLp z ≠ 0 →
      readBit z (3 * n) = true ∧ readBit z (3 * n + 1) = true ∧ readBit z (3 * n + 2) = false) :
    measureProb ((Circuit.ofCodes (3 * n + 3) (finishCheckCodes n)).eval midState)
      (accepting (3 * n + 3)) = 1 := by
  rw [Circuit.measureProb_eval_ofCodes (isClassical_finishCheckCodes n)]
  have hsum :
      ∑ z : Fin (3 * n + 3) → Bool,
          (if GateCode.classicalRun (finishCheckCodes n) z ∈ accepting (3 * n + 3) then
            ‖midState.ofLp z‖ ^ 2 else 0) =
        ∑ z : Fin (3 * n + 3) → Bool, ‖midState.ofLp z‖ ^ 2 := by
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases hmz : midState.ofLp z = 0
    · simp [hmz]
    · obtain ⟨hb3n, hb3n1, hz2⟩ := hsupp z hmz
      have hmem : GateCode.classicalRun (finishCheckCodes n) z ∈ accepting (3 * n + 3) := by
        rw [mem_accepting (by omega), readBit_finishCheckCodes_zero n z hz2, hb3n, hb3n1]
        rfl
      rw [ite_eq_left hmem]
  rw [hsum, ← EuclideanSpace.norm_sq_eq, hnorm, one_pow]

private theorem measureProb_finishCheckCodes_eq_zero {n : ℕ} {midState : Qubits (3 * n + 3)}
    (hsupp : ∀ z, midState.ofLp z ≠ 0 →
      readBit z (3 * n + 2) = false ∧ (readBit z (3 * n) = false ∨ readBit z (3 * n + 1) = false)) :
    measureProb ((Circuit.ofCodes (3 * n + 3) (finishCheckCodes n)).eval midState)
      (accepting (3 * n + 3)) = 0 := by
  rw [Circuit.measureProb_eval_ofCodes (isClassical_finishCheckCodes n)]
  refine Finset.sum_eq_zero fun z _ => ?_
  by_cases hmz : midState.ofLp z = 0
  · simp [hmz]
  · obtain ⟨hz2, hzero⟩ := hsupp z hmz
    have hnot : GateCode.classicalRun (finishCheckCodes n) z ∉ accepting (3 * n + 3) := by
      rw [mem_accepting (by omega), readBit_finishCheckCodes_zero n z hz2]
      rcases hzero with h3n | h3n1
      · simp [h3n]
      · simp [h3n1]
    rw [ite_eq_right hnot]

private theorem hadamardTestCodes_avoid_aux (U : UnitaryOracle) (n : ℕ) (q : Fin (3 * n + 3))
    (hq : q.val = 3 * n ∨ q.val = 3 * n + 2) :
    ∀ pg ∈ UnitaryOracleCircuit.toCircuit (3 * n + 3) U
        (hadamardTestCodes (3 * n + 1) (witnessWireList n)),
      ∀ i : Fin pg.arity, pg.wires i ≠ q := by
  intro pg hpg i hi
  have hqwf := witnessWireList_wellFormed n
  have hHwf : (3 * n + 1 : ℕ) < 3 * n + 3 := by omega
  simp only [hadamardTestCodes, UnitaryOracleCircuit.toCircuit, List.filterMap_cons,
    List.filterMap_nil, UnitaryOracleGateCode.toPlacedGate?, PhaseGateCode.toPlacedGate?,
    GateCode.toPlacedGate?, hHwf, hqwf, ↓reduceDIte, List.mem_cons, List.not_mem_nil,
    or_false] at hpg
  rcases hpg with rfl | rfl | rfl
  · have hv : 3 * n + 1 = q.val := by
      rw [Subsingleton.elim i 0] at hi
      exact congrArg Fin.val hi
    omega
  · simp only [UnitaryOracleQueryCode.toPlacedGate, Bool.cond_false] at hi
    have hmem : q.val ∈ (3 * n + 1) :: witnessWireList n :=
      congrArg Fin.val hi ▸ List.getElem_mem i.isLt
    rcases List.mem_cons.mp hmem with h1 | h2
    · omega
    · obtain ⟨j, hj, _⟩ := List.mem_map.mp h2
      rw [List.mem_range] at hj
      omega
  · have hv : 3 * n + 1 = q.val := by
      rw [Subsingleton.elim i 0] at hi
      exact congrArg Fin.val hi
    omega

private theorem eval_markedHadamardTest {n : ℕ} (U : UnitaryOracle)
    (s₁ : Fin (3 * n + 3) → Bool) (hs₁k : s₁ ⟨3 * n + 1, by omega⟩ = false)
    (ψ ψ' : Qubits n) (hU : unitaryEquiv (U n) ψ = ψ') :
    let W := 3 * n + 3
    let e : Fin n ↪ Fin W := blockEmb n (by omega : n + n ≤ W)
    let k : Fin W := ⟨3 * n + 1, by omega⟩
    (UnitaryOracleCircuit.toCircuit W U (hadamardTestCodes k.val (witnessWireList n))).eval
        (embedState e s₁ ψ) =
      embedState e s₁ (((2 : ℂ)⁻¹) • (ψ + ψ')) +
      embedState e (Function.update s₁ k true) (((2 : ℂ)⁻¹) • (ψ - ψ')) := by
  intro W e k
  exact eval_hadamardTestCodes_embedState U e k
    (fun i hi => by
      have := congrArg Fin.val hi
      simp only [e, blockEmb_apply_val, k] at this
      omega)
    (witnessWireList n) (witnessWireList_wellFormed n) e (by simp [witnessWireList])
    (fun i => by simp [e, witnessWireList]) s₁ hs₁k ψ ψ'
    (by rw [eval_place_embedState, hU])

private theorem readBit_embedState_high {n : ℕ} {s z : Fin (3 * n + 3) → Bool} {φ : Qubits n}
    (h : (embedState (blockEmb n (by omega : n + n ≤ 3 * n + 3)) s φ).ofLp z ≠ 0)
    {p : ℕ} (hp : p < 3 * n + 3) (hpge : 2 * n ≤ p) : readBit z p = readBit s p := by
  have hagree : AgreeOff (blockEmb n (by omega : n + n ≤ 3 * n + 3)) z s := by
    by_contra hna
    exact h (by rw [embedState_apply, ite_eq_right hna])
  rw [readBit_of_lt z hp, readBit_of_lt s hp]
  exact hagree ⟨p, hp⟩ fun i hi => by
    have := congrArg Fin.val hi
    simp only [blockEmb_apply_val] at this
    omega

private theorem markedStateVerifier_acceptProb_pos_eq (U : UnitaryOracle) (x : List Bool)
    (hx : 1 ≤ x.length)
    (w : Qubits (markedStateVerifier.description x.length).witnessLength) :
    let n := x.length
    let W := 3 * n + 3
    let e : Fin n ↪ Fin W := blockEmb n (by omega : n + n ≤ W)
    let ψ : Qubits n :=
      WithLp.toLp 2 fun z => w.ofLp (z ∘ Fin.cast (markedStateVerifier_witnessLength x.length))
    let s₁ := GateCode.classicalRun (GateCode.checkAllTrueCodes (2 * n) n) (inputState W x)
    markedStateVerifier.acceptProb U x w =
      measureProb
        ((Circuit.ofCodes W (finishCheckCodes n)).eval
          ((UnitaryOracleCircuit.toCircuit W U
              (hadamardTestCodes (3 * n + 1) (witnessWireList n))).eval
            (embedState e s₁ ψ)))
        (accepting W) := by
  dsimp only
  rw [markedStateVerifier.acceptProb_eq_of_description_eq U x
      (markedVerifierInstructions x.length)
      (by
        change markedVerifierDesc x.length = _
        unfold markedVerifierDesc
        rw [ite_eq_right (by omega)]) w,
    eval_markedVerifierInstructions]

private theorem markedStateVerifier_acceptProb_yes_of_all {n : ℕ} (hn : 1 ≤ n)
    {U : UnitaryOracle} {ψ : Qubits n} (hψ : ‖ψ‖ = 1) (hUn : U n = reflectGate ψ hψ)
    (x : List Bool) (hx : x.length = n) (hall : x.all id = true) :
    ∃ w : Qubits (markedStateVerifier.description x.length).witnessLength,
      ‖w‖ = 1 ∧ markedStateVerifier.acceptProb U x w = 1 := by
  subst hx
  let n := x.length
  let W := 3 * n + 3
  let e : Fin n ↪ Fin W := blockEmb n (by omega : n + n ≤ W)
  let k : Fin W := ⟨3 * n + 1, by omega⟩
  let w : Qubits (markedStateVerifier.description n).witnessLength :=
    WithLp.toLp 2 fun z => ψ.ofLp (z ∘ Fin.cast (markedStateVerifier_witnessLength n).symm)
  refine ⟨w, (norm_recastQubits (markedStateVerifier_witnessLength n).symm ψ).trans hψ, ?_⟩
  rw [markedStateVerifier_acceptProb_pos_eq U x hn w]
  have hwψ : (WithLp.toLp 2 fun z =>
      w.ofLp (z ∘ Fin.cast (markedStateVerifier_witnessLength n)) : Qubits n) = ψ := by
    ext z
    exact congrArg ψ.ofLp (by funext i; simp)
  rw [hwψ]
  set s₁ := GateCode.classicalRun (GateCode.checkAllTrueCodes (2 * n) n) (inputState W x)
  obtain ⟨h3n, _, hhigh⟩ := GateCode.classicalRun_checkAllTrueCodes (W := W) (offset := 2 * n)
    (n := n) (by omega) (by omega) x rfl
  have h3n' : readBit s₁ (3 * n) = true := by
    simpa only [show 2 * n + n = 3 * n by omega, hall] using h3n
  have h3n1 : readBit s₁ (3 * n + 1) = false := hhigh (3 * n + 1) (by omega)
  have h3n2 : readBit s₁ (3 * n + 2) = false := hhigh (3 * n + 2) (by omega)
  have hs₁k : s₁ k = false := by rwa [← readBit_of_lt s₁ (by omega : 3 * n + 1 < W)]
  have hstep2 :
      (UnitaryOracleCircuit.toCircuit W U (hadamardTestCodes k.val (witnessWireList n))).eval
          (embedState e s₁ ψ) =
        embedState e (Function.update s₁ k true) ψ := by
    simpa only [add_neg_cancel, smul_zero, map_zero, zero_add, sub_neg_eq_add, ← two_smul ℂ ψ,
      smul_smul, inv_mul_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0), one_smul] using
      eval_markedHadamardTest U s₁ hs₁k ψ (-ψ) (by rw [hUn, unitaryEquiv_reflectGate_self])
  rw [hstep2]
  refine measureProb_finishCheckCodes_eq_one (by rw [LinearIsometry.norm_map, hψ]) fun z hmz => ?_
  have hbit (p : ℕ) (hp : p < W) (hpge : 2 * n ≤ p) := readBit_embedState_high hmz hp hpge
  refine ⟨?_, ?_, ?_⟩
  · rw [hbit (3 * n) (by omega) (by omega), readBit_of_lt _ (by omega),
      Function.update_of_ne (Fin.ne_of_val_ne (by dsimp [k]; omega)),
      ← readBit_of_lt s₁ (by omega), h3n']
  · rw [hbit (3 * n + 1) (by omega) (by omega), readBit_of_lt _ (by omega), Function.update_self]
  · rw [hbit (3 * n + 2) (by omega) (by omega), readBit_of_lt _ (by omega),
      Function.update_of_ne (Fin.ne_of_val_ne (by dsimp [k]; omega)),
      ← readBit_of_lt s₁ (by omega), h3n2]

/-- Exact completeness `= 1`: on `x = List.replicate n true` (`1 ≤ n`), if `U n = reflectGate ψ hψ`,
then `markedStateVerifier` accepts the quantum witness `ψ` with probability `1`. -/
theorem markedStateVerifier_acceptProb_yes {n : ℕ} (hn : 1 ≤ n) {U : UnitaryOracle}
    {ψ : Qubits n} (hψ : ‖ψ‖ = 1) (hUn : U n = reflectGate ψ hψ) :
    ∃ w : Qubits (markedStateVerifier.description (List.replicate n true).length).witnessLength,
      ‖w‖ = 1 ∧ markedStateVerifier.acceptProb U (List.replicate n true) w = 1 :=
  markedStateVerifier_acceptProb_yes_of_all hn hψ hUn (List.replicate n true)
    List.length_replicate (by simp)

/-- Exact soundness `= 0` whenever `x` is not of the form `List.replicate n true` (`n ≥ 1`):
works for ANY unitary oracle `U` and ANY witness state `w`. -/
theorem markedStateVerifier_acceptProb_no_of_not_all_true (U : UnitaryOracle) (x : List Bool)
    (hx : x = [] ∨ x.all id = false)
    (w : Qubits (markedStateVerifier.description x.length).witnessLength) :
    markedStateVerifier.acceptProb U x w = 0 := by
  rcases hx with rfl | hall
  · exact markedStateVerifier.acceptProb_nil_of_description_eq U rfl w
  · by_cases hx0 : x.length = 0
    · obtain rfl := List.eq_nil_of_length_eq_zero hx0
      simp at hall
    · rw [markedStateVerifier_acceptProb_pos_eq U x (by omega) w]
      let n := x.length
      let W := 3 * n + 3
      let e : Fin n ↪ Fin W := blockEmb n (by omega : n + n ≤ W)
      set s₁ := GateCode.classicalRun (GateCode.checkAllTrueCodes (2 * n) n) (inputState W x)
      obtain ⟨h3n, _, hhigh⟩ := GateCode.classicalRun_checkAllTrueCodes (W := W) (offset := 2 * n)
        (n := n) (by omega) (by omega) x rfl
      have h3n' : readBit s₁ (3 * n) = false := by
        simpa only [show 2 * n + n = 3 * n by omega, hall] using h3n
      refine measureProb_finishCheckCodes_eq_zero fun z hmz => ?_
      have hzero_bit (p : ℕ) (hp : p < W) (hor : p = 3 * n ∨ p = 3 * n + 2)
          (hs₁p : readBit s₁ p = false) : readBit z p = false := by
        rw [readBit_of_lt z hp]
        by_contra hne
        have htrue : z ⟨p, hp⟩ = true := Bool.eq_true_of_not_eq_false hne
        apply hmz
        rw [Circuit.eval, unitaryEquiv_apply, mulVec, dotProduct]
        refine Finset.sum_eq_zero fun z' _ => ?_
        by_cases hz' : AgreeOff e z' s₁
        · have hz'p : z' ⟨p, hp⟩ = false := by
            rw [hz' ⟨p, hp⟩ fun i hi => by
              have := congrArg Fin.val hi
              simp only [e, blockEmb_apply_val] at this
              omega]
            rwa [← readBit_of_lt s₁ hp]
          rw [Circuit.matrix_eq_zero_of_ne (hadamardTestCodes_avoid_aux U n ⟨p, hp⟩ hor)
              (by rw [htrue, hz'p]; decide), zero_mul]
        · rw [embedState_apply, ite_eq_right hz', mul_zero]
      exact ⟨hzero_bit (3 * n + 2) (by omega) (Or.inr rfl) (hhigh (3 * n + 2) (by omega)),
        Or.inl (hzero_bit (3 * n) (by omega) (Or.inl rfl) h3n')⟩

/-- Exact soundness `= 0` when `U x.length = 1` (for any input `x` and any witness `w`). -/
theorem markedStateVerifier_acceptProb_no_of_one {U : UnitaryOracle} (x : List Bool)
    (hUn : U x.length = 1)
    (w : Qubits (markedStateVerifier.description x.length).witnessLength) :
    markedStateVerifier.acceptProb U x w = 0 := by
  by_cases hx : 1 ≤ x.length
  · rw [markedStateVerifier_acceptProb_pos_eq U x hx w]
    let n := x.length
    let W := 3 * n + 3
    let e : Fin n ↪ Fin W := blockEmb n (by omega : n + n ≤ W)
    let ψ : Qubits n :=
      WithLp.toLp 2 fun z => w.ofLp (z ∘ Fin.cast (markedStateVerifier_witnessLength x.length))
    set s₁ := GateCode.classicalRun (GateCode.checkAllTrueCodes (2 * n) n) (inputState W x)
    obtain ⟨_, _, hhigh⟩ := GateCode.classicalRun_checkAllTrueCodes (W := W) (offset := 2 * n)
      (n := n) (by omega) (by omega) x rfl
    have h3n1 : readBit s₁ (3 * n + 1) = false := hhigh (3 * n + 1) (by omega)
    have h3n2 : readBit s₁ (3 * n + 2) = false := hhigh (3 * n + 2) (by omega)
    have hs₁k : s₁ ⟨3 * n + 1, by omega⟩ = false := by
      rwa [← readBit_of_lt s₁ (by omega : 3 * n + 1 < W)]
    have hstep2 :
        (UnitaryOracleCircuit.toCircuit W U
            (hadamardTestCodes (3 * n + 1) (witnessWireList n))).eval
            (embedState e s₁ ψ) =
          embedState e s₁ ψ := by
      simpa only [sub_self, smul_zero, map_zero, add_zero, ← two_smul ℂ ψ, smul_smul,
        inv_mul_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0), one_smul] using
        eval_markedHadamardTest U s₁ hs₁k ψ ψ (by rw [hUn, unitaryEquiv_one])
    rw [hstep2]
    refine measureProb_finishCheckCodes_eq_zero fun z hmz =>
      ⟨(readBit_embedState_high hmz (by omega) (by omega)).trans h3n2,
        Or.inr ((readBit_embedState_high hmz (by omega) (by omega)).trans h3n1)⟩
  · obtain rfl : x = [] := List.eq_nil_of_length_eq_zero (by omega)
    exact markedStateVerifier_acceptProb_no_of_not_all_true U [] (Or.inl rfl) w

/-- Exact soundness `= 0` of `markedStateVerifier` on every non-member `x ∉ unitaryMarkedLanguage U`
and arbitrary witness `w`. -/
theorem markedStateVerifier_acceptProb_no_of_not_mem {U : UnitaryOracle} {x : List Bool}
    (hx : x ∉ unitaryMarkedLanguage U)
    (w : Qubits (markedStateVerifier.description x.length).witnessLength) :
    markedStateVerifier.acceptProb U x w = 0 := by
  by_cases hall : x = [] ∨ x.all id = false
  · exact markedStateVerifier_acceptProb_no_of_not_all_true U x hall w
  · push Not at hall
    have hlen_pos : 1 ≤ x.length := by
      cases x with
      | nil => exact absurd rfl hall.1
      | cons _ _ => simp
    have htrue : x.all id = true := Bool.eq_true_of_not_eq_false hall.2
    have hrep : x = List.replicate x.length true := by
      apply List.ext_getElem (by simp)
      intro i hi _
      simp only [List.getElem_replicate]
      exact List.all_eq_true.mp htrue x[i] (List.getElem_mem hi)
    have hUn : U x.length = 1 := by
      by_contra hne
      exact hx ⟨x.length, hlen_pos, hrep, hne⟩
    exact markedStateVerifier_acceptProb_no_of_one x hUn w

end Cslib.Quantum

namespace Cslib.Complexity

open Quantum Turing.MultiTapeTM

/-- **1-Query `QMA^U` Upper Bound** [Aaronson and Kuperberg][AaronsonKuperberg2007], Section 3:
for every reflection oracle `U` (`IsReflectionOracle U`), `unitaryMarkedLanguage U` lies in
`QMAWithUnitaryOracle U encBits`, verified by `markedStateVerifier` with exact completeness `1`
and exact soundness `0`. -/
theorem unitaryMarkedLanguage_mem_QMAWithUnitaryOracle {U : UnitaryOracle}
    (hU : IsReflectionOracle U) :
    unitaryMarkedLanguage U ∈ QMAWithUnitaryOracle U encBits := by
  refine ⟨markedStateVerifier, fun x => ⟨fun hx => ?_, fun hx w _ => ?_⟩⟩
  · obtain ⟨n, hn, rfl, hne⟩ := hx
    rcases hU n with h1 | ⟨ψ, hψ, hrefl⟩
    · exact absurd h1 hne
    · obtain ⟨w, hw, hacc⟩ := markedStateVerifier_acceptProb_yes hn hψ hrefl
      refine ⟨w, hw, ?_⟩
      change 2 / 3 ≤ markedStateVerifier.acceptProb U (List.replicate n true) w
      rw [hacc]
      norm_num
  · change markedStateVerifier.acceptProb U x w ≤ 1 / 3
    rw [markedStateVerifier_acceptProb_no_of_not_mem hx w]
    norm_num

end Cslib.Complexity
