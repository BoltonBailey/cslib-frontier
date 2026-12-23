/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.CheckedPublicClock
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.OutputLength
import CslibFrontier.Computability.WordRAM.Trace.AdviceRecords
import CslibFrontier.Computability.WordRAM.Trace.PublicFetchActions
import CslibFrontier.Computability.WordRAM.Trace.PublicSelector
import CslibFrontier.Foundations.Data.Nat.Log
import CslibFrontier.Tactic.EncLen
import Cslib.Foundations.Data.Polynomial.Monotone
import Mathlib.Data.Nat.Size

/-!
# Gate count of the checked public clock

The checked public clock `graphCircuit` has one instruction frontend and one memory sorter.
Each tick adds one comparison bank and one event emitter. The frontend and the sorter sort in
logarithmic depth, and the two local circuits come from uniform families. So the gate count is
at most the number of live rows times a fixed polynomial of `sizeWidth`, which collects the
register, word and bus widths and the two sorting depths. When the register count, the program
counter, the clock, the program and the advice fit the word, `sizeWidth` is linear in the
register count and the word width.

## Main definitions

* `sizeWidth`: the local dimensions and the two sorting depths of the checked public clock.

## Main results

* `exists_publicSize_poly`: the gate count of `graphCircuit` is at most the number of live rows
  times a fixed polynomial of `sizeWidth`.
* `busWidth_le_word`: five extra bits suffice for the comparison bus when the register count,
  the clock and the program counter fit the word.
* `sizeWidth_le_word`: `sizeWidth` is linear in the register count and the word width when
  the register count, the program counter, the clock, the program and the advice fit the
  word.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Sections 14.1–14.2][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.PublicCount

open Circuits Circuits.Boolean Jobs PublicWiring OutputBuses PublicControl
open PublicClock PublicBuses RowAdjacency EventOutput
open Turing.MultiTapeTM ComputableInPolyTime Polynomial

/-- One instruction frontend and one memory sorter, and per tick one comparison bank and one
event emitter. -/
private theorem size_graphCircuit (emit : EventOutput.Family) (addr : AddressFamily)
    (sel : SelectFamily) (cmp : RowAdjacency.Family) (family : PublicControl.Family)
    (alu : ExactArithmetic.Family) {r : ℕ} (w : ℕ) (p : List (Instruction .exact r)) (t : ℕ)
    (s : Registers r) (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w))) :
    let k := busWidth r w s.pc t
    (graphCircuit emit addr sel cmp family alu w p t s advice).size =
      (fetchActions addr family alu w k t p).size +
        t * ((comparisonBank sel cmp r w k).size + (emit.circuitry w k).size) +
        (Probe.adviceTraceCheck (w + 1) w t advice).size := by
  simp [graphCircuit, checkMemory, EventOutput.circuitry, bindEvents, emitRow,
    size_join, size_rowAux, actionClock, size_shiftRows, size_fromRows]
  ring

/-- The serialized code of a circuit is at least as long as its gate count. -/
private theorem size_le_length_encCode {σ : Signature} {n m : ℕ} (encOp : σ.Op ↪ List Bool)
    (c : Circuit σ n m) : c.size ≤ (Circuit.encCode encOp c.code).length := by
  have h := SizedListEncoding.length_le (encA := Circuit.encGate encOp)
    (encL := encList (Circuit.encGate encOp)) c.code.1
  rw [Circuit.length_code_fst] at h
  rw [Circuit.encCode]
  enc_len at h ⊢

/-- The two local circuits have polynomial gate counts in the local port widths. -/
private theorem exists_rowOutput_size_le (emit : EventOutput.Family) (sel : SelectFamily)
    (cmp : RowAdjacency.Family) :
    ∃ A B : Polynomial ℕ, ∀ r w k : ℕ,
      (comparisonBank sel cmp r w k).size + (emit.circuitry w k).size ≤
        2 + (r + 2) * A.eval (2 * r + 1 + k) + B.eval (2 * w + 1 + k) := by
  obtain ⟨B, hB⟩ := emit.uniform.exists_polynomial_eval_length_le X
  refine ⟨cmp.bound + sel.bound, B, fun r w k => ?_⟩
  have ha : (comparison sel cmp r k).size ≤ (cmp.bound + sel.bound).eval (2 * r + 1 + k) := by
    rw [comparison, Circuit.size_comp, eval_add, Nat.add_comm]
    exact Nat.add_le_add (cmp.size_le r k)
      ((sel.size_le (0, k)).trans (sel.bound.eval_mono (by simp [encNat])))
  have hb : (emit.circuitry w k).size ≤ B.eval (2 * w + 1 + k) :=
    (size_le_length_encCode encOp _).trans (by
      simpa only [eval_X, length_encProd, encUnary_apply, List.length_replicate] using hB (w, k))
  rw [size_comparisonBank]
  exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left _ ha) 2) hb

/-- The gate count with the local circuits bounded by two fixed polynomials, and the frontend
and the memory sorter charged explicitly. -/
private theorem exists_graphCircuit_size_le (emit : EventOutput.Family) (addr : AddressFamily)
    (sel : SelectFamily) (cmp : RowAdjacency.Family) (family : PublicControl.Family)
    (alu : ExactArithmetic.Family) :
    ∃ A B : Polynomial ℕ, ∀ {r : ℕ} (w : ℕ) (p : List (Instruction .exact r)) (t : ℕ)
      (s : Registers r) (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w))),
      let k := busWidth r w s.pc t
      let f := pcBits p.length
      (graphCircuit emit addr sel cmp family alu w p t s advice).size ≤
        t * 125 + 48 * (t + 2 ^ f) * (Nat.clog 2 (t + 2 ^ f) + 1) ^ 2 *
          (f + (5 + (w + (w + w))) + 1) +
        t * (addr.bound.eval (2 * (encNat p.length).length + 1 + k) +
          family.bound.eval (2 * r + 1 + w) + alu.bound.eval (2 * r + 1 + w) +
          (2 + (r + 2) * A.eval (2 * r + 1 + k) + B.eval (2 * w + 1 + k))) +
        (Probe.traceCheck (Nat.clog 2 (advice.length + t)) (w + 1) w).size + 2 := by
  obtain ⟨A, B, hAB⟩ := exists_rowOutput_size_le emit sel cmp
  refine ⟨A, B, fun {r} w p t s advice => ?_⟩
  rw [size_graphCircuit, Probe.size_adviceTraceCheck]
  have hp := size_fetchActions addr family alu w (busWidth r w s.pc t) t p
  have hfetch := size_fetch w t p
  have hrow := Nat.mul_le_mul_left t (hAB r w (busWidth r w s.pc t))
  dsimp only at hp hrow ⊢
  linarith

/-- Eight times the gate count of a memory sorter of depth `d` is at most `2 ^ d` times a fixed
cubic of any `z` that is large compared with its depth and its record widths. -/
theorem eight_mul_size_traceCheck_le_cube {d a w z : ℕ} (hz : 32 * (a + w + d + 1) ≤ z) :
    8 * (Probe.traceCheck d a w).size ≤ 2 ^ d * (2 * z ^ 3 + 8 * z + 8) := by
  refine (Probe.eight_mul_size_traceCheck_le d a w).trans ?_
  have hd : d * (d + 1) ≤ z * z := Nat.mul_le_mul (by omega) (by omega)
  have hpos : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  have h1 := Nat.mul_le_mul (Nat.mul_le_mul_right (2 ^ d) hd)
    (show 6 * (a + d) + 6 * (a + d + (a + (w + w) + 1)) + 2 ≤ z by omega)
  have h2 := Nat.mul_le_mul_left (2 ^ d) (show 12 * (a + w) + 10 ≤ z by omega)
  nlinarith only [h1, h2, hpos]

/-- The local dimensions of the checked public clock: the register, word and bus widths, the
program counter width, the two logarithmic sorting depths and the length of the program
length. -/
@[expose] def sizeWidth (r w k t instructions advice : ℕ) : ℕ :=
  let f := pcBits instructions
  let fetchDepth := Nat.clog 2 (t + 2 ^ f)
  let memoryDepth := Nat.clog 2 (advice + t)
  64 * (r + w + k + f + fetchDepth + memoryDepth + (encNat instructions).length + 1)

/-- The gate count of the checked public clock is at most the number of live rows times a
fixed polynomial of `sizeWidth`. -/
theorem exists_publicSize_poly (emit : EventOutput.Family) (addr : AddressFamily)
    (sel : SelectFamily) (cmp : RowAdjacency.Family) (family : PublicControl.Family)
    (alu : ExactArithmetic.Family) :
    ∃ P : Polynomial ℕ, ∀ {r : ℕ} (w : ℕ) (p : List (Instruction .exact r)) (t : ℕ)
      (s : Registers r) (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w))),
      let k := busWidth r w s.pc t
      let rows := t + p.length + advice.length + 1
      (graphCircuit emit addr sel cmp family alu w p t s advice).size ≤
        rows * P.eval (sizeWidth r w k t p.length advice.length) := by
  obtain ⟨A, B, hAB⟩ := exists_graphCircuit_size_le emit addr sel cmp family alu
  refine ⟨C 137 + C 100 * X ^ 3 + C 16 * X + addr.bound + family.bound + alu.bound + X * A + B,
    fun {r} w p t s advice => ?_⟩
  have h := hAB w p t s advice
  dsimp only at h
  set f := pcBits p.length
  set e := Nat.clog 2 (t + 2 ^ f)
  set d := Nat.clog 2 (advice.length + t)
  set rows := t + p.length + advice.length + 1 with hrows
  set k := busWidth r w s.pc t
  set z := sizeWidth r w k t p.length advice.length
  have heq : z = 64 * (r + w + k + f + e + d + (encNat p.length).length + 1) := rfl
  have hfrows : t + 2 ^ f ≤ 2 * rows := by
    have h := (pc_table_bounds p.length).2
    change 2 ^ f ≤ 2 * (p.length + 1) at h
    omega
  have hdrows : 2 ^ d ≤ 2 * rows :=
    (Nat.pow_le_pow_right two_pos (Nat.clog_mono_right 2 (by omega))).trans
      (Nat.pow_clog_le_mul (by decide) (by omega))
  have hfetch : t * 125 + 48 * (t + 2 ^ f) * (e + 1) ^ 2 * (f + (5 + (w + (w + w))) + 1) ≤
      rows * 125 + 48 * (2 * rows) * z ^ 2 * z := by
    gcongr <;> omega
  -- `h` mentions the bus width unabbreviated, since the circuit's type depends on it.
  have hrow :
      t * (addr.bound.eval (2 * (encNat p.length).length + 1 + busWidth r w s.pc t) +
        family.bound.eval (2 * r + 1 + w) + alu.bound.eval (2 * r + 1 + w) +
        (2 + (r + 2) * A.eval (2 * r + 1 + busWidth r w s.pc t) +
          B.eval (2 * w + 1 + busWidth r w s.pc t))) ≤
        rows * (addr.bound.eval z + family.bound.eval z + alu.bound.eval z +
          (2 + z * A.eval z + B.eval z)) := by
    gcongr <;> omega
  have hmem := (eight_mul_size_traceCheck_le_cube (d := d) (a := w + 1) (w := w) (z := z)
    (by omega)).trans (Nat.mul_le_mul_right _ hdrows)
  change _ ≤ rows * (C 137 + C 100 * X ^ 3 + C 16 * X + addr.bound + family.bound +
    alu.bound + X * A + B).eval z
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X]
  linarith only [hmem, hfetch, hrow, h, hrows, Nat.zero_le (rows * z ^ 3), Nat.zero_le (rows * z)]

/-- When the register count, the program counter and the clock fit the word, five extra bits
suffice for the chronological comparison bus. -/
theorem busWidth_le_word (r w pc ticks : ℕ) (hr : Fits w r)
    (hpc : Fits w pc) (ht : Fits w ticks) : busWidth r w pc ticks ≤ w + 5 := by
  unfold Fits at hr hpc ht
  have hpos : 0 < 2 ^ w := Nat.two_pow_pos _
  unfold busWidth
  rw [Nat.log2_eq_log_two]
  have hsum : 16 + 2 ^ (w + 1) + r + 1 + pc + ticks < 2 ^ (w + 5) := by
    rw [pow_succ, pow_add]
    norm_num
    omega
  exact Nat.succ_le_of_lt ((Nat.log_lt_iff_lt_pow (by decide) (by omega)).2 hsum)

/-- When the register count, the program counter, the clock, the program and the advice fit
the word, `sizeWidth` is at most linear in the register count and the word width. -/
theorem sizeWidth_le_word (r w pc ticks instructions advice : ℕ) (hr : Fits w r)
    (hpc : Fits w pc) (ht : Fits w ticks) (hi : Fits w instructions) (ha : Fits w advice) :
    sizeWidth r w (busWidth r w pc ticks) ticks instructions advice ≤ 64 * (r + 6 * w + 8) := by
  have hb := busWidth_le_word r w pc ticks hr hpc ht
  have hf : pcBits instructions ≤ w := (Nat.clog_le_iff_le_pow (by decide)).2 hi
  have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) hf
  have hclog (x : ℕ) (hx : x ≤ 2 ^ w * 2) : Nat.clog 2 x ≤ w + 1 :=
    (Nat.clog_le_iff_le_pow (by decide)).2 (by rwa [pow_succ])
  unfold Fits at ht ha
  have he := hclog (ticks + 2 ^ pcBits instructions) (by omega)
  have hd := hclog (advice + ticks) (by omega)
  have henc : (encNat instructions).length ≤ w := by
    change instructions.bits.length ≤ w
    rw [Nat.size_eq_bits_len]
    exact Nat.size_le.2 hi
  dsimp only [sizeWidth]
  omega

end Cslib.WordRAM.RegisterTrace.Compiler.PublicCount
