/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Quantum.Classical
public import CslibFrontier.Computability.Circuit.Quantum.PhaseCode
import CslibFrontier.Algorithms.Quantum.KitaevRepeat
import CslibFrontier.Computability.Circuit.Quantum.ReversibleArith
import CslibFrontier.Computability.Circuit.Quantum.Staged
import CslibFrontier.Foundations.Data.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Tactic.PolyTime

/-!
# Repeat a quantum subroutine, then select classically

Shor's factoring and discrete-logarithm circuits share one shape. A quantum subroutine succeeds
with probability `q` on a block of qubits that holds the input. `k` copies run side by side on
disjoint blocks, and a polynomial-time classical selection reads all measured blocks and writes
its answer on the input qubits. The circuit for inputs `x` of length `n` works on the register

`x | block 0 | … | block (k - 1) | n outputs | Bennett ancillas | encoding qubit`

with `k` blocks of `B` qubits, in five stages.

1. **Preparation**: CNOT and NOT gates start every block on `|0…0⟩|x⟩|0…0⟩|1⟩`, with `x` on its
   qubits `t, …, t + n - 1` and the one on qubit `t + u`.
2. **Subroutine**: the block codes run in every block (`Cslib.Quantum.repeatCodes`).
3. **Selection**: Bennett's reversible simulation (`Cslib.Quantum.exists_reversibleXorFamily_param`)
   of the selection `F` writes `x ⊕ F (n, bits)` on the output qubits, for the measured bits
   `bits` of the input and all blocks.
4. **Output**: CNOT gates add the output qubits onto the input, which leaves `F (n, bits)` there.
5. **Real encoding**: the phase gates `S` of the subroutine become Hadamard, CNOT and Toffoli gates
   on one more qubit (`Cslib.Quantum.UniformPhaseCircuitFamily.realify`).

When the selection answers well whenever some block succeeds, the circuit answers well with
probability at least `1 - (1 - q) ^ k`
(`Cslib.Quantum.exists_uniformCircuitFamily_repeatSelect`).

**Scope.** Shared step of Shor's factoring and discrete-logarithm circuits (issue 20506).

## Main results

* `Cslib.Quantum.exists_uniformCircuitFamily_repeatSelect`: the uniform family that repeats a
  subroutine and selects classically, with its success probability.

## References

* [P. W. Shor, *Polynomial-time algorithms for prime factorization and discrete logarithms on a
  quantum computer*][Shor1997], §5–§6
-/

public section

namespace Cslib.Quantum

open Finset Cslib.BitString Turing.MultiTapeTM GateCode

/-! ### The circuit -/

/-- The input preparation for `k` blocks of `B` qubits from qubit `n` on: CNOT gates copy the `n`
input qubits onto the qubits `t, …, t + n - 1` of each block (the copy `r` for block `r / n` and
input qubit `r % n`), and NOT gates set qubit `t + u` of each block. -/
private def repeatPrepCodes (n B t u k : ℕ) : List GateCode :=
  (List.range (k * n)).map (fun r => ⟨false, n + r / n * B + t + r % n, [r % n]⟩) ++
    GateCode.flipCodes ((List.range k).map fun j => n + j * B + t + u)

/-- The classical tail: the selection codes `R`, then CNOT gates that add the `n` output qubits
after the `k` blocks onto the input. -/
private def repeatTailCodes (n B k : ℕ) (R : List GateCode) : List GateCode :=
  R ++ (List.range n).map fun i => ⟨false, i, [n + k * B + i]⟩

/-- **The repeat-and-select circuit** on inputs of length `n`: prepare `k` blocks of `B` qubits
after the input, run the block codes `blk` in each, and run the classical tail. -/
private def repeatSelectGates (n B t u k : ℕ) (blk : List PhaseGateCode) (R : List GateCode) :
    List PhaseGateCode :=
  (repeatPrepCodes n B t u k).map (⟨false, ·⟩) ++ repeatCodes B n k blk ++
    (repeatTailCodes n B k R).map (⟨false, ·⟩)

private theorem repeatSelectGates_polyTime {n B t u k : ℕ → ℕ} {blk : ℕ → List PhaseGateCode}
    {R : ℕ → List GateCode} (hB : ComputableInPolyTime B encUnary encUnary)
    (ht : ComputableInPolyTime t encUnary encUnary) (hu : ComputableInPolyTime u encUnary encUnary)
    (hk : ComputableInPolyTime k encUnary encUnary)
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hblk : ComputableInPolyTime blk encUnary (encList encPhaseGateCode))
    (hR : ComputableInPolyTime R encUnary (encList encGateCode)) :
    ComputableInPolyTime (fun a => repeatSelectGates (n a) (B a) (t a) (u a) (k a) (blk a) (R a))
      encUnary (encList encPhaseGateCode) := by
  have := computableInPolyTime_repeatCodes hB hn hk hblk
  polytime [repeatSelectGates, repeatPrepCodes, repeatTailCodes, GateCode.flipCodes]

/-! ### The input preparation -/

/-- Positions in distinct blocks, or distinct positions in one block, differ. -/
private theorem blockPos_inj {n B j j' a a' : ℕ} (ha : a < B) (ha' : a' < B)
    (h : n + j * B + a = n + j' * B + a') : j = j' ∧ a = a' :=
  Nat.mul_add_inj_right ha ha' (by omega)

private theorem blockPos_lt {n B j k a : ℕ} (hj : j < k) (ha : a < B) :
    n + j * B + a < n + k * B := by
  nlinarith

/-- The CNOT targets of the preparation lie in the blocks, its controls on the input. -/
private theorem repeatPrep_lt {n B t k V r : ℕ} (htB : t + n < B) (hV : n + k * B ≤ V)
    (hr : r < k * n) : r % n < n ∧ r / n < k ∧ n + r / n * B + t + r % n < V := by
  have hn : 0 < n := Nat.pos_of_ne_zero fun h => by simp [h] at hr
  have hlt := Nat.mod_lt r hn
  have hdiv := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hr)
  have := blockPos_lt (n := n) (B := B) (a := t + r % n) hdiv (by omega)
  exact ⟨hlt, hdiv, by omega⟩

/-- **The input preparation**: started on the input `x` of length `n`, the preparation keeps the
qubits outside the blocks, and writes `x` on the qubits `t, …, t + n - 1` and a one on qubit
`t + u` of each block, leaving its other qubits zero. -/
private theorem readBit_repeatPrep {n B t u k V : ℕ} (hnu : n ≤ u) (htB : t + u < B)
    (hV : n + k * B ≤ V) {x : List Bool} (hx : x.length = n) :
    (∀ q, (q < n ∨ n + k * B ≤ q) →
      readBit (classicalRun (repeatPrepCodes n B t u k) (inputState V x)) q =
        readBit (inputState V x) q) ∧
    ∀ j < k, ∀ a < B, readBit (classicalRun (repeatPrepCodes n B t u k) (inputState V x))
      (n + j * B + a) =
        if t ≤ a ∧ a < t + n then x.getD (a - t) false else decide (a = t + u) := by
  have hdiv {r : ℕ} (hr : r < k * n) : r / n < k ∧ r % n < n :=
    ⟨(repeatPrep_lt (t := t) (by omega) hV hr).2.1, (repeatPrep_lt (t := t) (by omega) hV hr).1⟩
  have hcopy := readBit_classicalRun_cnotCopy (m := V) (k := k * n)
    (fun r => n + r / n * B + t + r % n) (fun r => r % n)
    (fun r hr => (repeatPrep_lt (t := t) (by omega) hV hr).2.2)
    (fun r hr r' hr' h => by
      have := (hdiv hr).2
      have := (hdiv hr').2
      have hj := blockPos_inj (n := n) (B := B) (j := r / n) (j' := r' / n) (a := t + r % n)
        (a' := t + r' % n) (by omega) (by omega) (by omega)
      have h1 := Nat.div_add_mod r n
      have h2 := Nat.div_add_mod r' n
      rw [hj.1] at h1
      omega)
    (fun r _ r' hr' => by have := (hdiv hr').2; omega) (inputState V x)
  dsimp only at hcopy
  have hflip := readBit_classicalRun_flipCodes (m := V)
    (S := (List.range k).map fun j => n + j * B + t + u)
    (List.nodup_range.map fun j j' h => (blockPos_inj (n := n) (B := B) (j := j) (j' := j')
      (a := t + u) (a' := t + u) htB htB (by omega)).1)
    (fun c hc => by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hc
      have := blockPos_lt (n := n) (B := B) (List.mem_range.mp hj) htB
      omega)
  have hx0 : ∀ q, n ≤ q → readBit (inputState V x) q = false := fun q hq =>
    readBit_inputState_of_le (by omega)
  simp only [repeatPrepCodes, classicalRun_append, hflip, List.mem_map, List.mem_range]
  refine ⟨fun q hq => ?_, fun j hj a ha => ?_⟩
  · rw [hcopy.2 q fun r hr => by
      have := (hdiv hr).2
      have := blockPos_lt (n := n) (B := B) (a := t + r % n) (hdiv hr).1 (by omega)
      omega]
    rw [decide_eq_false, Bool.xor_false]
    rintro ⟨j, hj, h⟩
    have := blockPos_lt (n := n) (B := B) hj htB
    omega
  have hmem : (∃ j' < k, n + j' * B + t + u = n + j * B + a) ↔ a = t + u :=
    ⟨fun ⟨j', _, h⟩ => (blockPos_inj (n := n) (B := B) (j := j') (j' := j)
      (a := t + u) htB ha (by omega)).2.symm, fun h => ⟨j, hj, by omega⟩⟩
  by_cases hin : t ≤ a ∧ a < t + n
  · have hr : j * n + (a - t) < k * n := by
      have := Nat.mul_le_mul_right n hj
      rw [Nat.succ_mul] at this
      omega
    have hd : (j * n + (a - t)) / n = j ∧ (j * n + (a - t)) % n = a - t := by
      rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega),
        Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      simp
    have := hcopy.1 _ hr
    rw [hd.1, hd.2] at this
    rw [show n + j * B + a = n + j * B + t + (a - t) by omega, this, hx0 _ (by omega),
      readBit_inputState (by omega), show n + j * B + t + (a - t) = n + j * B + a by omega]
    simp [hmem, hin, show a ≠ t + u by omega]
  · rw [hcopy.2 _ fun r hr h => hin ?_, hx0 _ (by omega)]
    · simp [hmem, hin]
    · have := (hdiv hr).2
      have := blockPos_inj (n := n) (B := B) (j := j) (j' := r / n) (a := a) (a' := t + r % n)
        ha (by omega) (by omega)
      omega

/-- The start state of a block: zeros, `x` on the qubits `t, …, t + n - 1` and a one on qubit
`t + u`. -/
private theorem readBit_blockInput {n t u B : ℕ} {x : List Bool} (hx : x.length = n)
    (hnu : n ≤ u) (hB : t + u < B) (a : ℕ) :
    readBit (inputState B (List.replicate t false ++ x ++ List.replicate (u - n) false ++ [true]))
      a = if t ≤ a ∧ a < t + n then x.getD (a - t) false else decide (a = t + u) := by
  rw [readBit_inputState (by simp; omega), List.getD_eq_getElem?_getD]
  by_cases h1 : a < t
  · simp [List.getElem?_append, h1, show a < t + n by omega, show ¬ t ≤ a by omega,
      show a ≠ t + u by omega]
  by_cases h2 : a < t + n
  · simp [List.getElem?_append, hx, h1, show t ≤ a by omega, show a - t < n by omega,
      show ¬ t + n ≤ a by omega]
  have hrest : (List.replicate (u - n) false ++ [true])[a - t - n]?.getD false =
      decide (a = t + u) := by
    rw [List.getElem?_append, List.length_replicate]
    by_cases h3 : a - t - n < u - n
    · simp [h3, show a ≠ t + u by omega]
    · by_cases h4 : a = t + u
      · simp [h4]
      · have hnone : [true].length ≤ a - t - n - (u - n) := by
          rw [List.length_singleton]
          omega
        simp [h3, h4, List.getElem?_eq_none hnone]
  rw [← hrest]
  simp [List.getElem?_append, hx, h1, h2, show ¬ a - t < n by omega, List.append_assoc]

/-! ### The run -/

private theorem isClassical_repeatPrepCodes {n B t u k V : ℕ} (htB : t + u < B) (hnu : n ≤ u)
    (hV : n + k * B ≤ V) : IsClassical V (repeatPrepCodes n B t u k) := by
  refine IsClassical.append.mpr ⟨isClassical_cnotCopy _ _ (fun r hr => ?_) (fun r hr => ?_)
    fun r hr => ?_, isClassical_flipCodes fun c hc => ?_⟩
  all_goals first
    | obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hc
      have := blockPos_lt (n := n) (B := B) (List.mem_range.mp hj) htB
      omega
    | have hd := repeatPrep_lt (t := t) (show t + n < B by omega) hV hr
      omega

private theorem isClassical_repeatTailCodes {n B k V : ℕ} {R : List GateCode}
    (hV : n + k * B + n ≤ V) (hRcl : IsClassical V R) : IsClassical V (repeatTailCodes n B k R) :=
  IsClassical.append.mpr ⟨hRcl, isClassical_cnotCopy _ _ (fun i hi => by omega)
    (fun i hi => by omega) fun i hi => by omega⟩

/-- The repeat-and-select circuit is well formed. -/
private theorem wellFormed_repeatSelectGates {n B t u k V : ℕ} {blk : List PhaseGateCode}
    {R : List GateCode} (hblk : ∀ c ∈ blk, c.WellFormed B) (hnu : n ≤ u)
    (htB : 0 < k → t + u < B) (hV : n + k * B + n ≤ V) (hRcl : IsClassical V R) :
    ∀ c ∈ repeatSelectGates n B t u k blk R, c.WellFormed V := by
  intro c hc
  simp only [repeatSelectGates, List.mem_append] at hc
  rcases hc with (hc | hc) | hc
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hc
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [repeatPrepCodes, GateCode.flipCodes] at hg
    · exact (isClassical_repeatPrepCodes (htB hk) hnu (by omega) g hg).2
  · exact wellFormed_repeatCodes (by omega) hblk c hc
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hc
    exact (isClassical_repeatTailCodes hV hRcl g hg).2

/-- **The circuit runs in three stages**: the classical input preparation, the repeated block
codes, and the classical tail. -/
private theorem run_repeatSelectGates {n B t u k V : ℕ} {blk : List PhaseGateCode}
    {R : List GateCode} (hnu : n ≤ u) (htB : t + u < B) (hV : n + k * B ≤ V) (X : Fin V → Bool) :
    Circuit.run (Circuit.ofPhaseCodes V (repeatSelectGates n B t u k blk R)) X =
      Circuit.eval (Circuit.ofCodes V (repeatTailCodes n B k R))
        (Circuit.run (Circuit.ofPhaseCodes V (repeatCodes B n k blk))
          (classicalRun (repeatPrepCodes n B t u k) X)) := by
  simp only [repeatSelectGates, Circuit.run, Circuit.ofPhaseCodes, List.filterMap_append,
    Circuit.eval_append]
  rw [← Circuit.ofPhaseCodes, ← Circuit.ofPhaseCodes, ← Circuit.ofPhaseCodes,
    Circuit.ofPhaseCodes_map, Circuit.ofPhaseCodes_map,
    Circuit.eval_ofCodes_ket (isClassical_repeatPrepCodes htB hnu hV)]

/-- **The selection reaches the output**: an outcome `Y` of the repeated block codes on the
prepared input, in its support, keeps `x` on its first `n` qubits, and the classical tail leaves
`F bits` there, for its measured bits `bits` of the input and all blocks. -/
private theorem repeatTail_mem {n B t u k V : ℕ} {blk : List PhaseGateCode} {R : List GateCode}
    {F : List Bool → List Bool} (hF : ∀ b, (F b).length = n) (hblk : ∀ c ∈ blk, c.WellFormed B)
    (hnu : n ≤ u) (htB : t + u < B) (hV : n + k * B + n ≤ V) (hRcl : IsClassical V R)
    (hRrun : ∀ (b : BitString (n + k * B)) (y : BitString n),
      (Circuit.ofCodes V R).eval (ket (inputState V (List.ofFn b ++ List.ofFn y))) =
        ket (inputState V (List.ofFn b ++ List.ofFn (y + Cslib.BitString.ofList n
          (List.zipWith xor ((List.ofFn b).take n) (F (List.ofFn b)))))))
    {x : List Bool} (hx : x.length = n) (P : List Bool → Prop) [DecidablePred P]
    (Y : Fin V → Bool)
    (hY : (Circuit.run (Circuit.ofPhaseCodes V (repeatCodes B n k blk))
      (classicalRun (repeatPrepCodes n B t u k) (inputState V x))).ofLp Y ≠ 0)
    (h : (List.ofFn fun i : Fin (n + k * B) => readBit Y i).take n = x →
      P (F (List.ofFn fun i : Fin (n + k * B) => readBit Y i))) :
    classicalRun (repeatTailCodes n B k R) Y ∈
      univ.filter fun Z : Fin V → Bool => P (List.ofFn fun i : Fin n => readBit Z i) := by
  have hprep := (readBit_repeatPrep (k := k) (V := V) hnu htB (by omega) hx).1
  have hagree (q : ℕ) (hq : q < n ∨ n + k * B ≤ q) :
      readBit Y q = readBit (inputState V x) q := by
    rw [← hprep q hq]
    by_cases hqV : q < V
    · rw [readBit_of_lt _ hqV, readBit_of_lt _ hqV]
      by_contra hne
      exact hY (run_repeatCodes_apply_eq_zero (by omega) hblk _ Y ⟨q, hqV⟩ hq hne)
    · rw [readBit_of_le _ (not_lt.mp hqV), readBit_of_le _ (not_lt.mp hqV)]
  have hout := ofFn_readBit_classicalRun_xorCopy (ℓ := n + k * B) (F := F)
    (Nat.le_add_right _ _) hV hRcl hF hRrun Y fun q hq =>
      (hagree q (.inr hq)).trans (readBit_inputState_of_le (by omega))
  rw [mem_filter, repeatTailCodes, hout]
  refine ⟨mem_univ _, h ?_⟩
  rw [← List.drop_zero (l := List.ofFn _), take_drop_ofFn_readBit (by omega)]
  refine List.ext_getElem (by simp [hx]) fun i hi hi' => ?_
  simp only [List.getElem_ofFn, Nat.zero_add, hagree i (.inl (by simpa using hi)),
    readBit_inputState (show x.length ≤ V by omega), List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hi', Option.getD_some]

/-- **The repeat-and-select circuit with phase gates succeeds with probability at least
`1 - (1 - q) ^ k`** when one run of the block codes reaches `Q` with probability at least `q`,
and the selection answers in `P` whenever some block reaches `Q`. -/
private theorem le_measureProb_run_repeatSelectGates {n B t u k V : ℕ} {blk : List PhaseGateCode}
    {R : List GateCode} {F : List Bool → List Bool} (hF : ∀ b, (F b).length = n)
    (hblk : ∀ c ∈ blk, c.WellFormed B) (hnu : n ≤ u) (htB : 0 < k → t + u < B)
    (hV : n + k * B + n ≤ V) (hRcl : IsClassical V R)
    (hRrun : ∀ (b : BitString (n + k * B)) (y : BitString n),
      (Circuit.ofCodes V R).eval (ket (inputState V (List.ofFn b ++ List.ofFn y))) =
        ket (inputState V (List.ofFn b ++ List.ofFn (y + Cslib.BitString.ofList n
          (List.zipWith xor ((List.ofFn b).take n) (F (List.ofFn b)))))))
    {x : List Bool} (hx : x.length = n) (Q : List Bool → Prop) [DecidablePred Q]
    (P : List Bool → Prop) [DecidablePred P] {q : ℝ}
    (hq : q ≤ measureProb (Circuit.run (Circuit.ofPhaseCodes B blk) (inputState B
      (List.replicate t false ++ x ++ List.replicate (u - n) false ++ [true])))
      (univ.filter fun Z => Q (List.ofFn Z)))
    (hpost : ∀ bits : List Bool, bits.length = n + k * B → bits.take n = x →
      (∃ j < k, Q ((bits.drop (n + j * B)).take B)) → P (F bits)) :
    1 - (1 - q) ^ k ≤ measureProb (Circuit.run (Circuit.ofPhaseCodes V
      (repeatSelectGates n B t u k blk R)) (inputState V x))
      (univ.filter fun Y => P (List.ofFn fun i : Fin n => readBit Y i)) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [pow_zero, sub_self]
    exact measureProb_nonneg _ _
  replace htB := htB hk
  have hT := isClassical_repeatTailCodes hV hRcl
  rw [run_repeatSelectGates hnu htB (by omega)]
  refine (one_sub_pow_le_measureProb_repeatCodes (by omega) hblk _ _ (fun j hj i hi => ?_) _
    hq).trans (Circuit.measureProb_le_eval_ofCodes hT _ _ _ fun Y hY hG =>
      repeatTail_mem hF hblk hnu htB hV hRcl hRrun hx P Y hY fun htake =>
        hpost _ (by simp) htake ?_)
  · rw [(readBit_repeatPrep hnu htB (by omega) hx).2 j hj i hi, readBit_blockInput hx hnu htB]
  · obtain ⟨j, hj, hQ⟩ := by simpa using hG
    have hj1 : (j + 1) * B ≤ k * B := Nat.mul_le_mul_right _ hj
    rw [Nat.succ_mul] at hj1
    refine ⟨j, hj, ?_⟩
    rw [take_drop_ofFn_readBit (by omega)]
    convert hQ using 2

/-! ### The uniform family -/

/-- Reading the qubits of a register without its last one. -/
private theorem readBit_init {m : ℕ} (z : Fin (m + 1) → Bool) {i : ℕ} (hi : i < m) :
    readBit (Fin.init z) i = readBit z i := by
  rw [readBit_of_lt _ hi, readBit_of_lt _ (by omega)]
  rfl

/-- The phase-gate version of `Cslib.Quantum.exists_uniformCircuitFamily_repeatSelect`. -/
private theorem exists_uniformPhaseCircuitFamily_repeatSelect {B t u k : ℕ → ℕ}
    {blk : ℕ → List PhaseGateCode} {F : ℕ × List Bool → List Bool}
    (hB : ComputableInPolyTime B encUnary encUnary) (ht : ComputableInPolyTime t encUnary encUnary)
    (hu : ComputableInPolyTime u encUnary encUnary) (hk : ComputableInPolyTime k encUnary encUnary)
    (hblk : ComputableInPolyTime blk encUnary (encList encPhaseGateCode))
    (hF : ComputableInPolyTime F (encProd encUnary encBits) encBits)
    (hFlen : ∀ n bits, (F (n, bits)).length = n) (hwf : ∀ n, ∀ c ∈ blk n, c.WellFormed (B n))
    (hnu : ∀ n, n ≤ u n) (htB : ∀ n, 0 < k n → t n + u n < B n) :
    ∃ G : UniformPhaseCircuitFamily, ∀ (x : List Bool) (Q : List Bool → Prop) [DecidablePred Q]
      (P : List Bool → Prop) [DecidablePred P] (q : ℝ),
      q ≤ measureProb (Circuit.run (Circuit.ofPhaseCodes (B x.length) (blk x.length))
          (inputState (B x.length) (List.replicate (t x.length) false ++ x ++
            List.replicate (u x.length - x.length) false ++ [true])))
        (univ.filter fun Z => Q (List.ofFn Z)) →
      (∀ bits : List Bool, bits.length = x.length + k x.length * B x.length →
        bits.take x.length = x →
        (∃ j < k x.length, Q ((bits.drop (x.length + j * B x.length)).take (B x.length))) →
        P (F (x.length, bits))) →
      1 - (1 - q) ^ k x.length ≤ measureProb (Circuit.run (Circuit.ofPhaseCodes
          (G.width x.length) (G.gates x.length)) (inputState (G.width x.length) x))
        (univ.filter fun Y => P (List.ofFn fun i : Fin x.length => readBit Y i)) := by
  have hℓ : ComputableInPolyTime (fun n => n + k n * B n) encUnary encUnary :=
    ComputableInPolyTime.unary_add' ComputableInPolyTime.id'
      (ComputableInPolyTime.unary_mul' hk hB)
  have hpost : ComputableInPolyTime (fun q : ℕ × List Bool =>
      List.zipWith xor (q.2.take q.1) (F q)) (encProd encUnary encBits) encBits :=
    ComputableInPolyTime.bitsZipWithInput xor (ComputableInPolyTime.bitsTakeWithInput
      (ComputableInPolyTime.snd _ _) (ComputableInPolyTime.fst _ _)) hF
  obtain ⟨wR, R, -, hwR, hR, hwRle, -, hRcl, hRrun⟩ :=
    exists_reversibleXorFamily_param (enc := encUnary) (m := id) hℓ ComputableInPolyTime.id' hpost
  have hV (n : ℕ) : n + k n * B n + n ≤ wR n + 1 := by
    have := hwRle n
    simp only [id] at this
    omega
  have hRcl' (n : ℕ) : IsClassical (wR n + 1) (R n) := (hRcl n).mono (Nat.le_succ _)
  let G : UniformPhaseCircuitFamily :=
    { width := fun n => wR n + 1
      gates := fun n => repeatSelectGates n (B n) (t n) (u n) (k n) (blk n) (R n)
      computableInPolyTime_width := by
        have := hwR
        fun_prop
      computableInPolyTime_gates :=
        repeatSelectGates_polyTime hB ht hu hk ComputableInPolyTime.id' hblk hR
      le_width := fun n => by
        have := hV n
        omega
      width_pos := fun n => Nat.succ_pos _
      wellFormed := fun n =>
        wellFormed_repeatSelectGates (hwf n) (hnu n) (htB n) (hV n) (hRcl' n) }
  refine ⟨G, fun x Q _ P _ q hq hpost => ?_⟩
  exact le_measureProb_run_repeatSelectGates (fun b => hFlen _ b) (hwf _) (hnu _) (htB _)
    (hV _) (hRcl' _) (hRrun _ _ (Nat.le_succ _)) rfl Q P hq hpost

/-- **Repeat a quantum subroutine, then select classically.** Take polynomial-time block codes
`blk n` on `B n` qubits and a polynomial-time selection `F` with answers of length `n`. A
polynomial-time uniform family of quantum circuits over the Hadamard, NOT, CNOT and Toffoli gates
does the following on every input `x` of length `n`. Each of `k n` blocks starts on
`|0…0⟩|x⟩|0…0⟩|1⟩`, with `t n` zeros before `x` and the one on qubit `t n + u n`. Suppose one run
of the block codes from that state reaches `Q` with probability at least `q`; the block must
hold this state when there are blocks at all. Suppose also that
`F (n, bits)` lies in `P` whenever `bits` holds `x` and the blocks, one of which lies in `Q`. Then
`P` holds on the first `n` qubits with probability at least `1 - (1 - q) ^ k n`. -/
theorem exists_uniformCircuitFamily_repeatSelect {B t u k : ℕ → ℕ}
    {blk : ℕ → List PhaseGateCode} {F : ℕ × List Bool → List Bool}
    (hB : ComputableInPolyTime B encUnary encUnary) (ht : ComputableInPolyTime t encUnary encUnary)
    (hu : ComputableInPolyTime u encUnary encUnary) (hk : ComputableInPolyTime k encUnary encUnary)
    (hblk : ComputableInPolyTime blk encUnary (encList encPhaseGateCode))
    (hF : ComputableInPolyTime F (encProd encUnary encBits) encBits)
    (hFlen : ∀ n bits, (F (n, bits)).length = n) (hwf : ∀ n, ∀ c ∈ blk n, c.WellFormed (B n))
    (hnu : ∀ n, n ≤ u n) (htB : ∀ n, 0 < k n → t n + u n < B n) :
    ∃ G : UniformCircuitFamily, ∀ (x : List Bool) (Q : List Bool → Prop) [DecidablePred Q]
      (P : List Bool → Prop) [DecidablePred P] (q : ℝ),
      q ≤ measureProb (Circuit.run (Circuit.ofPhaseCodes (B x.length) (blk x.length))
          (inputState (B x.length) (List.replicate (t x.length) false ++ x ++
            List.replicate (u x.length - x.length) false ++ [true])))
        (univ.filter fun Z => Q (List.ofFn Z)) →
      (∀ bits : List Bool, bits.length = x.length + k x.length * B x.length →
        bits.take x.length = x →
        (∃ j < k x.length, Q ((bits.drop (x.length + j * B x.length)).take (B x.length))) →
        P (F (x.length, bits))) →
      1 - (1 - q) ^ k x.length ≤ measureProb (Circuit.run (Circuit.ofCodes (G.width x.length)
          (G.gates x.length)) (inputState (G.width x.length) x))
        (univ.filter fun Y => P (List.ofFn fun i : Fin x.length => readBit Y i)) := by
  obtain ⟨G, hG⟩ := exists_uniformPhaseCircuitFamily_repeatSelect hB ht hu hk hblk hF hFlen hwf
    hnu htB
  refine ⟨G.realify, fun x Q _ P _ q hq hpost => ?_⟩
  set n := x.length
  have hS : (univ.filter fun Y : Fin (G.width n + 1) → Bool =>
      P (List.ofFn fun i : Fin n => readBit Y i)) =
      univ.filter fun z : Fin (G.width n + 1) → Bool => Fin.init z ∈
        univ.filter fun Y : Fin (G.width n) → Bool =>
          P (List.ofFn fun i : Fin n => readBit Y i) := by
    ext z
    simp only [mem_filter, mem_univ, true_and]
    rw [show (List.ofFn fun i : Fin n => readBit (Fin.init z) i) =
        List.ofFn fun i : Fin n => readBit z i from
      congrArg List.ofFn (funext fun i => readBit_init z (by have := G.le_width n; omega))]
  dsimp only [UniformPhaseCircuitFamily.realify]
  refine le_of_le_of_eq ?_ (congrArg (measureProb _) hS).symm
  rw [PhaseGateCode.measureProb_run_toRealCodes (G.wellFormed n) (G.le_width n)]
  exact hG x Q P q hq hpost

end Cslib.Quantum
