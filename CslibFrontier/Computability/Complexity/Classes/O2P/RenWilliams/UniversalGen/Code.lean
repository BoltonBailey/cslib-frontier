/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Encoding
import CslibFrontier.Computability.Circuit.Encoding.Layer
import CslibFrontier.Foundations.Data.List.RowMajor

/-!
# Universal De Morgan Truth-Table Generator: Layout, Size Bounds, and Validity

This module defines the flat gate-list layout `rwGenCode` of the universal De Morgan truth-table
generator for Ren–Williams, proves its cubic size bound and well-formedness
(`isSome_ofCode_rwGenCode`), and packages the resulting certified circuit `rwGenCircuit`.

## Main definitions

* `Cslib.Complexity.RenWilliams.rwGateBudget`: gate-size budget `(2 * N) / (5 * (n + 1))` for
  `n`-input circuits encoded in `N = 2 ^ (n - 1)` bits.
* `Cslib.Complexity.RenWilliams.rwGenCode`: explicit gate list and output-wire list `(gates, outs)`
  evaluating an encoded `n`-input De Morgan circuit on all `2 * N = 2 ^ n` Boolean inputs.
* `Cslib.Complexity.RenWilliams.rwGenCircuit`: the certified
  `Circuit signature (2 ^ (n - 1)) (2 ^ n)` obtained from `rwGenCode` for every `n ≥ 6`.

## Main results

* `Cslib.Complexity.RenWilliams.rwCompactBudgetLe`: for `n ≥ 6`, the compact circuit description
  fits inside `N = 2 ^ (n - 1)` input bits (`n + rwGateBudget n N * (3 + 2 * n) ≤ N`).
* `Cslib.Complexity.RenWilliams.length_rwGenCode_snd`,
  `Cslib.Complexity.RenWilliams.length_rwGenCode_le`: exact output count and the bound
  `|(rwGenCode n (2 ^ (n - 1))).1| ≤ 32 * (2 ^ n) ^ 3`.
* `Cslib.Complexity.RenWilliams.isSome_ofCode_rwGenCode`,
  `Cslib.Complexity.RenWilliams.code_rwGenCircuit`,
  `Cslib.Complexity.RenWilliams.size_rwGenCircuit_le`: well-formedness and cubic size bound of
  `rwGenCircuit`.

## Implementation notes

`rwGenCode n N` concatenates four contiguous gate blocks after the `N` input wires:

1. `rwConstBlock` (2 gates): constants `false` and `true` at wires `N` and `N + 1`.
2. `rwNegBlock N` (`N` gates): negations of all `N` input wires at wires `N + 2 .. 2 * N + 1`.
3. `rwEqBlock n N`: equality comparators testing each `n`-bit wire-pointer slot against every
   simulated wire index `u < rwNumWires n N`.
4. `rwEvalBlock n N`: for each input assignment `idx < 2 * N`, a block `rwIdxGates` that loads
   the `n` bits of `idx`, simulates `rwGateBudget n N` universal De Morgan gates via two one-hot
   selectors and a 15-gate opcode evaluator (`rwOpGates`), and selects the designated output wire.

Well-formedness (`Program.IsCodeFrom`) is proved compositionally block by block using
`Program.isCodeFrom_append` and constant-length `flatMap` induction
(`Program.isCodeFrom_flatMap_range`), exposing the indexed gate-lookup lemmas needed by
`UniversalGen.Completeness`.
-/

public section

namespace Cslib.Complexity.RenWilliams

open Cslib.Circuits Cslib.Circuits.Boolean

/-! ### 1. Arithmetic budget and named blocks of `rwGenCode` -/

/-- Gate-size budget `(2 * N) / (5 * (n + 1))` for `n`-input circuits encoded in `N` bits. -/
@[expose] def rwGateBudget (n N : ℕ) : ℕ := (2 * N) / (5 * (n + 1))

theorem rwCompactBudgetLe {n : ℕ} (hn : 6 ≤ n) :
    n + rwGateBudget n (2 ^ (n - 1)) * (3 + 2 * n) ≤ 2 ^ (n - 1) := by
  have h2pow : 2 * 2 ^ (n - 1) = 2 ^ n := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  set s := 2 ^ n / (5 * (n + 1))
  have hsMul : s * (5 * (n + 1)) ≤ 2 ^ n := Nat.div_mul_le_self _ _
  rcases show n = 6 ∨ n = 7 ∨ 8 ≤ n by omega with rfl | rfl | hn8
  · decide
  · decide
  · have hge15 : 15 * (n + 1) ≤ 2 ^ n :=
      Nat.le_induction (by decide) (fun k _ ih => by simp only [pow_succ]; omega) n hn8
    have hs3 := Nat.mul_le_mul_right (n - 1)
      ((Nat.le_div_iff_mul_le (by omega)).2 (by omega) : 3 ≤ s)
    have : s * (5 * (n + 1)) = s * (n - 1) + 2 * (s * (3 + 2 * n)) := by
      rw [show 5 * (n + 1) = (n - 1) + 2 * (3 + 2 * n) by omega, Nat.mul_add, Nat.mul_left_comm]
    rw [rwGateBudget, h2pow]
    grind

/-- Wire index of constant `false` in `rwGenCode`. -/
@[expose] def rwConstFalse (N : ℕ) : ℕ := N
/-- Wire index of constant `true` in `rwGenCode`. -/
@[expose] def rwConstTrue (N : ℕ) : ℕ := N + 1
/-- Wire index of input bit `i` (positive if `b`, negated otherwise). -/
@[expose] def rwInLit (N i : ℕ) (b : Bool) : ℕ := if b then i else N + 2 + i
/-- Starting wire index of the equality-decoder block in `rwGenCode`. -/
@[expose] def rwEqBase (N : ℕ) : ℕ := 2 * N + 2
/-- Total number of simulated circuit wires `n + rwGateBudget n N`. -/
@[expose] def rwNumWires (n N : ℕ) : ℕ := n + rwGateBudget n N
/-- Number of wire-pointer equality slots `1 + 2 * rwGateBudget n N`. -/
@[expose] def rwNumEqSlots (n N : ℕ) : ℕ := 1 + 2 * rwGateBudget n N

/-- Starting input-bit position of pointer slot `slot` in the compact circuit encoding. -/
@[expose] def rwSlotBitBase (n slot : ℕ) : ℕ :=
  if slot = 0 then 0
  else
    let t := (slot - 1) / 2
    if (slot - 1) % 2 = 0 then n + t * (3 + 2 * n) + 3
    else n + t * (3 + 2 * n) + 3 + n

/-- Output wire index of the equality test `slot = u` in `rwGenCode`. -/
@[expose] def rwEqWire (n N slot u : ℕ) : ℕ :=
  rwEqBase N + (slot * rwNumWires n N + u) * n + (n - 1)

/-- Starting wire index of the truth-table evaluation block in `rwGenCode`. -/
@[expose] def rwEvalBase (n N : ℕ) : ℕ :=
  rwEqBase N + rwNumEqSlots n N * rwNumWires n N * n

/-- Number of gates per simulated gate in `rwGenCode`. -/
@[expose] def rwGateBlockLen (n N : ℕ) : ℕ := 4 * rwNumWires n N + 15

/-- Number of gates per input assignment `idx < 2 * N` in `rwGenCode`. -/
@[expose] def rwIdxBlockLen (n N : ℕ) : ℕ :=
  n + rwGateBudget n N * rwGateBlockLen n N + 2 * rwNumWires n N

/-- Starting wire index of the evaluation block for input `idx`. -/
@[expose] def rwIdxStart (n N idx : ℕ) : ℕ :=
  rwEvalBase n N + idx * rwIdxBlockLen n N

/-- Wire index holding simulated wire `u` during evaluation on input `idx`. -/
@[expose] def rwValWire (n N idx u : ℕ) : ℕ :=
  if u < n then rwIdxStart n N idx + u
  else rwIdxStart n N idx + n + (u - n) * rwGateBlockLen n N + (rwGateBlockLen n N - 1)

/-- Output wire index holding the simulated circuit output on input `idx`. -/
@[expose] def rwOutWire (n N idx : ℕ) : ℕ :=
  rwIdxStart n N idx + rwIdxBlockLen n N - 1

/-- Gate list testing whether the `n`-bit input slice at `base` equals `u`. -/
@[expose] def rwEqGates (N n start base u : ℕ) : List (Op × List ℕ) :=
  (List.range n).map fun r =>
    let prev := if r = 0 then rwConstTrue N else start + r - 1
    (Op.and, [prev, rwInLit N (base + r) (u.testBit r)])

/-- Gate list multiplexing simulated wire values `0 .. limit - 1` selected by `slot`. -/
@[expose] def rwSelectGates (n N idx slot limit start : ℕ) : List (Op × List ℕ) :=
  (List.range (rwNumWires n N)).flatMap fun u =>
    let wVal := if u < limit then rwValWire n N idx u else rwConstFalse N
    let andWire := start + 2 * u
    let prevOr := if u = 0 then rwConstFalse N else start + 2 * (u - 1) + 1
    [(Op.and, [rwEqWire n N slot u, wVal]), (Op.or, [prevOr, andWire])]

/-- Four-gate 2-to-1 multiplexer selecting `hi` when `sel` is `true` and `lo` otherwise. -/
@[expose] def rwMuxGates (start sel lo hi : ℕ) : List (Op × List ℕ) :=
  [(Op.not, [sel]), (Op.and, [start, lo]), (Op.and, [sel, hi]),
   (Op.or, [start + 1, start + 2])]

/-- Fifteen-gate universal De Morgan gate evaluator controlled by opcode bits `(op0, op1, op2)`. -/
@[expose] def rwOpGates (start op0 op1 op2 valA valB : ℕ) : List (Op × List ℕ) :=
  [(Op.not, [valA]), (Op.and, [valA, valB]), (Op.or, [valA, valB])] ++
  rwMuxGates (start + 3) op0 start (start + 1) ++
  rwMuxGates (start + 7) op1 op0 (start + 6) ++
  rwMuxGates (start + 11) op2 (start + 10) (start + 2)

/-- Gate list simulating gate `t` on input `idx` inside `rwGenCode`. -/
@[expose] def rwSimGateGates (n N idx t : ℕ) : List (Op × List ℕ) :=
  let W := rwNumWires n N
  let start := rwIdxStart n N idx + n + t * rwGateBlockLen n N
  let baseOp := n + t * (3 + 2 * n)
  rwSelectGates n N idx (1 + 2 * t) (n + t) start ++
  rwSelectGates n N idx (2 + 2 * t) (n + t) (start + 2 * W) ++
  rwOpGates (start + 4 * W) baseOp (baseOp + 1) (baseOp + 2)
    (start + 2 * W - 1) (start + 4 * W - 1)

/-- Gate list evaluating the encoded circuit on input assignment `idx`. -/
@[expose] def rwIdxGates (n N idx : ℕ) : List (Op × List ℕ) :=
  let W := rwNumWires n N
  let s := rwGateBudget n N
  ((List.range n).map fun r => (Op.const (idx.testBit r), [])) ++
  ((List.range s).flatMap fun t => rwSimGateGates n N idx t) ++
  rwSelectGates n N idx 0 W (rwIdxStart n N idx + n + s * rwGateBlockLen n N)

/-- Constant `false`/`true` gate block of `rwGenCode`. -/
@[expose] def rwConstBlock : List (Op × List ℕ) := [(Op.const false, []), (Op.const true, [])]
/-- Input-negation gate block of `rwGenCode`. -/
@[expose] def rwNegBlock (N : ℕ) : List (Op × List ℕ) := (List.range N).map fun i => (Op.not, [i])

/-- Equality-decoder gate block of `rwGenCode`. -/
@[expose] def rwEqBlock (n N : ℕ) : List (Op × List ℕ) :=
  (List.range (rwNumEqSlots n N)).flatMap fun slot =>
    (List.range (rwNumWires n N)).flatMap fun u =>
      rwEqGates N n (rwEqBase N + (slot * rwNumWires n N + u) * n) (rwSlotBitBase n slot) u

/-- Truth-table evaluation gate block of `rwGenCode`. -/
@[expose] def rwEvalBlock (n N : ℕ) : List (Op × List ℕ) :=
  (List.range (2 * N)).flatMap fun idx => rwIdxGates n N idx

/-- Circuit code `(gates, outputs)` for the universal De Morgan truth-table generator. -/
@[expose] def rwGenCode (n N : ℕ) : List (Op × List ℕ) × List ℕ :=
  (rwConstBlock ++ rwNegBlock N ++ rwEqBlock n N ++ rwEvalBlock n N,
    (List.range (2 * N)).map fun idx => rwOutWire n N idx)

/-! ### 2. Lengths, size bounds, and indexed gate lookup lemmas -/

section Lengths

variable (n N : ℕ)

/-- Bit offset of the left-argument wire-pointer slot for simulated gate `t`. -/
theorem rwSlotBitBase_left (t : ℕ) :
    rwSlotBitBase n (1 + 2 * t) = n + t * (3 + 2 * n) + 3 := by
  grind [rwSlotBitBase]

/-- Bit offset of the right-argument wire-pointer slot for simulated gate `t`. -/
theorem rwSlotBitBase_right (t : ℕ) :
    rwSlotBitBase n (2 + 2 * t) = n + t * (3 + 2 * n) + 3 + n := by
  grind [rwSlotBitBase]

private theorem length_rwEqGates (start base u : ℕ) :
    (rwEqGates N n start base u).length = n := by
  simp [rwEqGates]

private theorem length_rwSelectGates (idx slot limit start : ℕ) :
    (rwSelectGates n N idx slot limit start).length = 2 * rwNumWires n N := by
  simp [rwSelectGates, List.length_flatMap, List.map_const', List.sum_replicate, Nat.mul_comm]

private theorem length_rwSimGateGates (idx t : ℕ) :
    (rwSimGateGates n N idx t).length = rwGateBlockLen n N := by
  simp [rwSimGateGates, rwGateBlockLen, length_rwSelectGates, rwOpGates, rwMuxGates]; omega

private theorem length_rwIdxGates (idx : ℕ) :
    (rwIdxGates n N idx).length = rwIdxBlockLen n N := by
  simp [rwIdxGates, rwIdxBlockLen, length_rwSimGateGates, length_rwSelectGates,
    List.length_flatMap, List.map_const', List.sum_replicate, Nat.add_assoc]

private theorem length_rwEqBlock :
    (rwEqBlock n N).length = rwNumEqSlots n N * rwNumWires n N * n := by
  simp [rwEqBlock, List.length_flatMap, length_rwEqGates, List.map_const', List.sum_replicate,
    Nat.mul_assoc]

end Lengths

private theorem length_rwGenCode_fst (n N : ℕ) :
    (rwGenCode n N).1.length =
      2 + N + rwNumEqSlots n N * rwNumWires n N * n + 2 * N * rwIdxBlockLen n N := by
  simp [rwGenCode, rwConstBlock, rwNegBlock, length_rwEqBlock, rwEvalBlock, List.length_flatMap,
    length_rwIdxGates, List.map_const', List.sum_replicate]; grind

theorem length_rwGenCode_snd (n N : ℕ) : (rwGenCode n N).2.length = 2 * N := by
  simp [rwGenCode]

theorem length_rwGenCode_le {n : ℕ} (hn : 6 ≤ n) :
    (rwGenCode n (2 ^ (n - 1))).1.length ≤ 32 * (2 ^ n) ^ 3 := by
  set N := 2 ^ (n - 1)
  have h2N : 2 * N = 2 ^ n := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have hbud : n + rwGateBudget n N * (3 + 2 * n) ≤ N := rwCompactBudgetLe hn
  have hsN : rwGateBudget n N ≤ N :=
    (Nat.le_mul_of_pos_right (rwGateBudget n N) (by omega : 0 < 3 + 2 * n)).trans (by omega)
  have hEq : rwNumEqSlots n N * rwNumWires n N * n ≤ 6 * N ^ 3 :=
    (Nat.mul_le_mul (Nat.mul_le_mul (by grind [rwNumEqSlots] : rwNumEqSlots n N ≤ 3 * N)
      (by grind [rwNumWires] : rwNumWires n N ≤ 2 * N)) (by omega : n ≤ N)).trans_eq (by grind)
  have hsGB : rwGateBudget n N * rwGateBlockLen n N ≤ 23 * N ^ 2 :=
    (Nat.mul_le_mul hsN (by grind [rwGateBlockLen, rwNumWires] :
      rwGateBlockLen n N ≤ 23 * N)).trans_eq (by grind)
  have h2NIdx : 2 * N * rwIdxBlockLen n N ≤ 56 * N ^ 3 :=
    (Nat.mul_le_mul_left (2 * N) (by
      have := Nat.le_self_pow two_ne_zero N
      grind [rwIdxBlockLen, rwNumWires] : rwIdxBlockLen n N ≤ 28 * N ^ 2)).trans_eq (by grind)
  have := Nat.le_self_pow (by decide : 3 ≠ 0) N
  have := Nat.one_le_pow 3 N (Nat.one_le_two_pow (n := n - 1))
  rw [length_rwGenCode_fst, ← h2N]
  grind

section Lookup

variable (n N : ℕ)

/-- Gate `0` of `rwGenCode` is the constant-`false` gate. -/
theorem rwGenCode_getElem?_const0 :
    (rwGenCode n N).1[0]? = some (Op.const false, []) := by
  simp [rwGenCode, rwConstBlock]

/-- Gate `1` of `rwGenCode` is the constant-`true` gate. -/
theorem rwGenCode_getElem?_const1 :
    (rwGenCode n N).1[1]? = some (Op.const true, []) := by
  simp [rwGenCode, rwConstBlock]

/-- Gate `2 + i` (`i < N`) of `rwGenCode` negates input wire `i`. -/
theorem rwGenCode_getElem?_neg (i : ℕ) (hi : i < N) :
    (rwGenCode n N).1[2 + i]? = some (Op.not, [i]) := by
  simp only [rwGenCode]
  rw [List.getElem?_append_left (by simp [rwConstBlock, rwNegBlock]; omega),
    List.getElem?_append_left (by simp [rwConstBlock, rwNegBlock]; omega),
    List.getElem?_append_right (by simp [rwConstBlock])]
  simp [rwConstBlock, rwNegBlock, hi]

/-- Gate lookup inside the equality-comparator block `rwEqBlock` of `rwGenCode`. -/
theorem rwGenCode_getElem?_eq (slot u r : ℕ)
    (hslot : slot < rwNumEqSlots n N) (hu : u < rwNumWires n N) (hr : r < n) :
    (rwGenCode n N).1[2 + N + (slot * rwNumWires n N + u) * n + r]? =
      some (Op.and, [if r = 0 then rwConstTrue N
        else rwEqBase N + (slot * rwNumWires n N + u) * n + r - 1,
        rwInLit N (rwSlotBitBase n slot + r) (u.testBit r)]) := by
  set W := rwNumWires n N
  have := Nat.mul_le_mul_right W hslot
  have := Nat.mul_le_mul_right n hu
  have := Nat.mul_le_mul_right n (by grind : slot * W + u < rwNumEqSlots n N * W)
  simp only [rwGenCode]
  rw [List.getElem?_append_left (by simp [rwConstBlock, rwNegBlock, length_rwEqBlock]; grind),
    List.getElem?_append_right (by simp [rwConstBlock, rwNegBlock]; omega),
    show 2 + N + (slot * W + u) * n + r - (rwConstBlock ++ rwNegBlock N).length =
      slot * (W * n) + (u * n + r) by simp [rwConstBlock, rwNegBlock]; grind,
    rwEqBlock, List.getElem?_flatMap_mul_add (List.range (rwNumEqSlots n N)) _ (W * n)
      (fun _ _ => by
        simp [List.length_flatMap, length_rwEqGates, List.map_const', List.sum_replicate, W])
      (by simpa using hslot) (by grind),
    List.getElem_range,
    List.getElem?_flatMap_mul_add (List.range W) _ n (fun _ _ => length_rwEqGates ..)
      (by simpa using hu) hr]
  simp [rwEqGates, hr, W]

private theorem rwGenCode_getElem?_eval (idx rem : ℕ)
    (hidx : idx < 2 * N) (hrem : rem < rwIdxBlockLen n N) :
    (rwGenCode n N).1[rwIdxStart n N idx - N + rem]? = (rwIdxGates n N idx)[rem]? := by
  simp only [rwGenCode]
  rw [List.getElem?_append_right (by
      simp [rwConstBlock, rwNegBlock, length_rwEqBlock, rwIdxStart, rwEvalBase, rwEqBase]; omega),
    show rwIdxStart n N idx - N + rem - (rwConstBlock ++ rwNegBlock N ++ rwEqBlock n N).length =
      idx * rwIdxBlockLen n N + rem by
      simp [rwConstBlock, rwNegBlock, length_rwEqBlock, rwIdxStart, rwEvalBase, rwEqBase]; omega,
    rwEvalBlock, List.getElem?_flatMap_mul_add (List.range (2 * N)) _ (rwIdxBlockLen n N)
      (fun _ _ => length_rwIdxGates n N _) (by simpa using hidx) hrem]
  simp

/-- Even gate lookup in the one-hot wire selector `rwSelectGates`. -/
theorem rwSelectGates_getElem?_even (idx slot limit start u : ℕ)
    (hu : u < rwNumWires n N) :
    (rwSelectGates n N idx slot limit start)[2 * u]? =
      some (Op.and, [rwEqWire n N slot u,
        if u < limit then rwValWire n N idx u else rwConstFalse N]) := by
  rw [rwSelectGates, show 2 * u = u * 2 + 0 by omega,
    List.getElem?_flatMap_mul_add (List.range (rwNumWires n N)) _ 2 (fun _ _ => rfl)
      (by simpa using hu) (by omega)]
  simp

/-- Odd gate lookup in the one-hot wire selector `rwSelectGates`. -/
theorem rwSelectGates_getElem?_odd (idx slot limit start u : ℕ)
    (hu : u < rwNumWires n N) :
    (rwSelectGates n N idx slot limit start)[2 * u + 1]? =
      some (Op.or, [if u = 0 then rwConstFalse N else start + 2 * (u - 1) + 1,
        start + 2 * u]) := by
  rw [rwSelectGates, show 2 * u + 1 = u * 2 + 1 by omega,
    List.getElem?_flatMap_mul_add (List.range (rwNumWires n N)) _ 2 (fun _ _ => rfl)
      (by simpa using hu) (by omega)]
  simp

/-- Input-bit constant gate lookup in `rwGenCode` for input assignment `idx` and bit `u < n`. -/
theorem rwGenCode_getElem?_idxInput (idx u : ℕ) (hidx : idx < 2 * N) (hu : u < n) :
    (rwGenCode n N).1[rwIdxStart n N idx - N + u]? = some (Op.const (idx.testBit u), []) := by
  rw [rwGenCode_getElem?_eval n N idx u hidx (by grind [rwIdxBlockLen]), rwIdxGates,
    List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by simp; omega)]
  simp [hu]

/-- Gate lookup inside simulated gate block `t` of `rwGenCode` for input assignment `idx`. -/
theorem rwGenCode_getElem?_simGate (idx t off : ℕ) (hidx : idx < 2 * N)
    (ht : t < rwGateBudget n N) (hoff : off < rwGateBlockLen n N) :
    (rwGenCode n N).1[rwIdxStart n N idx + n + t * rwGateBlockLen n N - N + off]? =
      (rwSimGateGates n N idx t)[off]? := by
  have := Nat.mul_le_mul_right (rwGateBlockLen n N) ht
  rw [show rwIdxStart n N idx + n + t * rwGateBlockLen n N - N + off =
      rwIdxStart n N idx - N + (n + t * rwGateBlockLen n N + off) by
      grind [rwIdxStart, rwEvalBase, rwEqBase],
    rwGenCode_getElem?_eval n N idx _ hidx (by grind [rwIdxBlockLen]), rwIdxGates,
    List.getElem?_append_left (by
      simp [List.length_flatMap, length_rwSimGateGates, List.map_const', List.sum_replicate]
      grind),
    List.getElem?_append_right (by simp; omega),
    show n + t * rwGateBlockLen n N + off - _ = t * rwGateBlockLen n N + off by simp; omega,
    List.getElem?_flatMap_mul_add (List.range (rwGateBudget n N)) _ (rwGateBlockLen n N)
      (fun _ _ => length_rwSimGateGates n N idx _) (by simpa using ht) hoff]
  simp

/-- Gate lookup inside the output-wire selector block of `rwGenCode`. -/
theorem rwGenCode_getElem?_outSelect (idx off : ℕ) (hidx : idx < 2 * N)
    (hoff : off < 2 * rwNumWires n N) :
    (rwGenCode n N).1[
        rwIdxStart n N idx + n + rwGateBudget n N * rwGateBlockLen n N - N + off]? =
      (rwSelectGates n N idx 0 (rwNumWires n N)
        (rwIdxStart n N idx + n + rwGateBudget n N * rwGateBlockLen n N))[off]? := by
  rw [show rwIdxStart n N idx + n + rwGateBudget n N * rwGateBlockLen n N - N + off =
      rwIdxStart n N idx - N + (n + rwGateBudget n N * rwGateBlockLen n N + off) by
      grind [rwIdxStart, rwEvalBase, rwEqBase],
    rwGenCode_getElem?_eval n N idx _ hidx (by grind [rwIdxBlockLen]), rwIdxGates,
    List.getElem?_append_right (by
      simp [List.length_flatMap, length_rwSimGateGates, List.map_const', List.sum_replicate]),
    show n + rwGateBudget n N * rwGateBlockLen n N + off - _ = off by
      simp [List.length_flatMap, length_rwSimGateGates, List.map_const', List.sum_replicate]]

/-- Gate lookup inside the first argument selector of `rwSimGateGates`. -/
theorem rwSimGateGates_getElem?_selA (idx t off : ℕ) (hoff : off < 2 * rwNumWires n N) :
    (rwSimGateGates n N idx t)[off]? =
      (rwSelectGates n N idx (1 + 2 * t) (n + t)
        (rwIdxStart n N idx + n + t * rwGateBlockLen n N))[off]? := by
  rw [rwSimGateGates,
    List.getElem?_append_left (by simp [length_rwSelectGates]; omega),
    List.getElem?_append_left (by simp [length_rwSelectGates]; omega)]

/-- Gate lookup inside the second argument selector of `rwSimGateGates`. -/
theorem rwSimGateGates_getElem?_selB (idx t off : ℕ) (hoff : off < 2 * rwNumWires n N) :
    (rwSimGateGates n N idx t)[2 * rwNumWires n N + off]? =
      (rwSelectGates n N idx (2 + 2 * t) (n + t)
        (rwIdxStart n N idx + n + t * rwGateBlockLen n N + 2 * rwNumWires n N))[off]? := by
  rw [rwSimGateGates,
    List.getElem?_append_left (by simp [length_rwSelectGates]; omega),
    List.getElem?_append_right (by simp [length_rwSelectGates]),
    length_rwSelectGates, Nat.add_sub_cancel_left]

/-- Gate lookup inside the opcode evaluator of `rwSimGateGates`. -/
theorem rwSimGateGates_getElem?_op (idx t k : ℕ) :
    (rwSimGateGates n N idx t)[4 * rwNumWires n N + k]? =
      (rwOpGates (rwIdxStart n N idx + n + t * rwGateBlockLen n N + 4 * rwNumWires n N)
        (n + t * (3 + 2 * n)) (n + t * (3 + 2 * n) + 1) (n + t * (3 + 2 * n) + 2)
        (rwIdxStart n N idx + n + t * rwGateBlockLen n N + 2 * rwNumWires n N - 1)
        (rwIdxStart n N idx + n + t * rwGateBlockLen n N + 4 * rwNumWires n N - 1))[k]? := by
  rw [rwSimGateGates,
    List.getElem?_append_right (by simp [length_rwSelectGates]; omega),
    show 4 * rwNumWires n N + k - _ = k by simp [length_rwSelectGates]; omega]

end Lookup

/-! ### 3. Compositional well-formedness (`isSome_ofCode_rwGenCode`) and `rwGenCircuit` -/

/-- Every equality-comparator pointer slot lies inside the `2 ^ (n - 1)` input bits. -/
theorem rwSlotBitBase_add_le {n : ℕ} (hn : 6 ≤ n) {slot : ℕ}
    (hslot : slot < rwNumEqSlots n (2 ^ (n - 1))) :
    rwSlotBitBase n slot + n ≤ 2 ^ (n - 1) := by
  have hbud := rwCompactBudgetLe hn
  unfold rwSlotBitBase
  split_ifs
  · omega
  all_goals
    have := Nat.mul_le_mul_right (3 + 2 * n) (by grind [rwNumEqSlots] :
      (slot - 1) / 2 + 1 ≤ rwGateBudget n (2 ^ (n - 1)))
    grind

private theorem isCodeFrom_map_range {N m k : ℕ} {f : ℕ → Op × List ℕ}
    (hok : ∀ i < m, (f i).2.length = signature.Arity (f i).1 ∧ ∀ w ∈ (f i).2, w < N + k + i) :
    Program.IsCodeFrom signature N k ((List.range m).map f) :=
  Program.isCodeFrom_of_getElem fun j hj => by
    simpa [List.getElem_map, List.getElem_range] using hok j (by simpa using hj)

private theorem isCodeFrom_rwEqBlock {n : ℕ} (hn : 6 ≤ n) :
    Program.IsCodeFrom signature (2 ^ (n - 1)) (2 + 2 ^ (n - 1)) (rwEqBlock n (2 ^ (n - 1))) := by
  set N := 2 ^ (n - 1)
  refine Program.isCodeFrom_flatMap_range (K := rwNumWires n N * n)
    (fun _ _ => by
      simp [List.length_flatMap, length_rwEqGates, List.map_const', List.sum_replicate])
    fun slot hslot => Program.isCodeFrom_flatMap_range (K := n)
      (fun _ _ => length_rwEqGates n N ..) fun u _ =>
      isCodeFrom_map_range fun r hr => ⟨rfl, fun w hw => by
        have := rwSlotBitBase_add_le hn hslot
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        grind [rwConstTrue, rwInLit, rwEqBase]⟩

private theorem isCodeFrom_rwSelectGates {n N idx slot limit start k : ℕ}
    (hn : 0 < n) (hslot : slot < rwNumEqSlots n N)
    (hstart : N + k = start) (hst : rwEvalBase n N ≤ start)
    (hval : ∀ u < limit, rwValWire n N idx u < start) :
    Program.IsCodeFrom signature N k (rwSelectGates n N idx slot limit start) := by
  refine Program.isCodeFrom_flatMap_range (K := 2) (fun _ _ => rfl) fun u hu => ?_
  have := Nat.mul_le_mul_right (rwNumWires n N) hslot
  have := Nat.mul_le_mul_right n (by grind :
    slot * rwNumWires n N + u < rwNumEqSlots n N * rwNumWires n N)
  have := hval u
  simp only [Program.IsCodeFrom, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.length_cons, List.length_nil, true_and, and_true]
  grind [rwEqWire, rwEvalBase, rwConstFalse, rwEqBase]

private theorem isCodeFrom_rwOpGates {N k start op0 op1 op2 valA valB : ℕ}
    (hstart : N + k = start) (h0 : op0 < start) (h1 : op1 < start) (h2 : op2 < start)
    (hvA : valA < start) (hvB : valB < start) :
    Program.IsCodeFrom signature N k (rwOpGates start op0 op1 op2 valA valB) := by
  simp only [rwOpGates, rwMuxGates, List.cons_append, List.nil_append, Program.IsCodeFrom,
    List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, List.length_cons,
    List.length_nil, true_and, and_true]
  grind

private theorem rwValWire_lt {n N idx t u : ℕ} (hu : u < n + t) :
    rwValWire n N idx u < rwIdxStart n N idx + n + t * rwGateBlockLen n N := by
  unfold rwValWire
  split_ifs
  · omega
  · have := Nat.mul_le_mul_right (rwGateBlockLen n N) (by omega : u - n + 1 ≤ t)
    grind [rwGateBlockLen]

private theorem isCodeFrom_rwSimGateGates {n : ℕ} (hn : 6 ≤ n) (idx t k : ℕ)
    (ht : t < rwGateBudget n (2 ^ (n - 1)))
    (hk : 2 ^ (n - 1) + k =
      rwIdxStart n (2 ^ (n - 1)) idx + n + t * rwGateBlockLen n (2 ^ (n - 1))) :
    Program.IsCodeFrom signature (2 ^ (n - 1)) k (rwSimGateGates n (2 ^ (n - 1)) idx t) := by
  set N := 2 ^ (n - 1)
  have hbud := rwCompactBudgetLe hn
  have := Nat.mul_le_mul_right (3 + 2 * n) ht
  rw [rwSimGateGates, Program.isCodeFrom_append, Program.isCodeFrom_append,
    List.length_append, length_rwSelectGates, length_rwSelectGates]
  refine ⟨⟨isCodeFrom_rwSelectGates (by omega) (by grind [rwNumEqSlots]) hk
      (by grind [rwIdxStart]) (fun u hu => rwValWire_lt hu),
    isCodeFrom_rwSelectGates (by omega) (by grind [rwNumEqSlots]) (by omega)
      (by grind [rwIdxStart]) (fun u hu => (rwValWire_lt hu).trans_le (Nat.le_add_right _ _))⟩,
    isCodeFrom_rwOpGates (by omega) ?_ ?_ ?_ ?_ ?_⟩ <;>
    grind [rwNumWires, rwIdxStart, rwEvalBase, rwEqBase]

private theorem isCodeFrom_rwIdxGates {n : ℕ} (hn : 6 ≤ n) (idx k : ℕ)
    (hk : 2 ^ (n - 1) + k = rwIdxStart n (2 ^ (n - 1)) idx) :
    Program.IsCodeFrom signature (2 ^ (n - 1)) k (rwIdxGates n (2 ^ (n - 1)) idx) := by
  rw [rwIdxGates, Program.isCodeFrom_append, Program.isCodeFrom_append]
  have hlen_s : ((List.range (rwGateBudget n (2 ^ (n - 1)))).flatMap fun t =>
      rwSimGateGates n (2 ^ (n - 1)) idx t).length =
      rwGateBudget n (2 ^ (n - 1)) * rwGateBlockLen n (2 ^ (n - 1)) := by
    simp [List.length_flatMap, length_rwSimGateGates, List.map_const', List.sum_replicate]
  refine ⟨⟨isCodeFrom_map_range fun _ _ => ⟨rfl, by simp⟩, ?_⟩, ?_⟩
  · rw [List.length_map, List.length_range]
    exact Program.isCodeFrom_flatMap_range (fun t _ => length_rwSimGateGates ..)
      fun t ht => isCodeFrom_rwSimGateGates hn idx t _ ht (by omega)
  · rw [List.length_append, List.length_map, List.length_range, hlen_s]
    exact isCodeFrom_rwSelectGates (by omega) (by grind [rwNumEqSlots]) (by omega)
      (by grind [rwIdxStart]) (fun u hu => rwValWire_lt hu)

theorem isSome_ofCode_rwGenCode {n : ℕ} (hn : 6 ≤ n) :
    (Circuit.ofCode (σ := signature) (2 ^ (n - 1)) (2 ^ n)
      (rwGenCode n (2 ^ (n - 1)))).isSome := by
  set N := 2 ^ (n - 1)
  have h2N : 2 * N = 2 ^ n := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  rw [Circuit.isSome_ofCode_iff]
  refine ⟨?_, by rw [length_rwGenCode_snd, h2N], fun o ho => ?_⟩
  · dsimp only [rwGenCode]
    rw [Program.isCodeFrom_append, Program.isCodeFrom_append, Program.isCodeFrom_append]
    refine ⟨⟨⟨by simp [rwConstBlock, Program.IsCodeFrom],
      isCodeFrom_map_range fun i hi => ⟨rfl, by simp; omega⟩⟩, ?_⟩, ?_⟩
    · rw [show 0 + (rwConstBlock ++ rwNegBlock N).length = 2 + N by
        simp [rwConstBlock, rwNegBlock]; omega]
      exact isCodeFrom_rwEqBlock hn
    · exact Program.isCodeFrom_flatMap_range (fun idx _ => length_rwIdxGates n N idx)
        fun idx _ => isCodeFrom_rwIdxGates hn idx _ (by
          simp [rwConstBlock, rwNegBlock, length_rwEqBlock, rwIdxStart, rwEvalBase, rwEqBase]
          grind)
  · simp only [rwGenCode, List.mem_map, List.mem_range] at ho
    obtain ⟨idx, hidx, rfl⟩ := ho
    have := Nat.mul_le_mul_right (rwIdxBlockLen n N) hidx
    rw [length_rwGenCode_fst]
    grind [rwOutWire, rwIdxStart, rwEvalBase, rwEqBase, rwIdxBlockLen]

/-- Universal De Morgan circuit generator mapping `2 ^ (n - 1)`-bit descriptions to `2 ^ n`-bit
truth tables covering every circuit of size `≤ 2 ^ n / (5 * (n + 1))`. -/
def rwGenCircuit (n : ℕ) (hn : 6 ≤ n) : Circuit signature (2 ^ (n - 1)) (2 ^ n) :=
  (Circuit.ofCode (σ := signature) (2 ^ (n - 1)) (2 ^ n) (rwGenCode n (2 ^ (n - 1)))).get
    (isSome_ofCode_rwGenCode hn)

@[simp] theorem code_rwGenCircuit {n : ℕ} (hn : 6 ≤ n) :
    (rwGenCircuit n hn).code = rwGenCode n (2 ^ (n - 1)) :=
  Circuit.code_of_ofCode_eq_some (Option.some_get (isSome_ofCode_rwGenCode hn)).symm

theorem size_rwGenCircuit_le {n : ℕ} (hn : 6 ≤ n) :
    (rwGenCircuit n hn).size ≤ 32 * (2 ^ n) ^ 3 := by
  simpa only [← Circuit.length_code_fst, code_rwGenCircuit] using length_rwGenCode_le hn

end Cslib.Complexity.RenWilliams
