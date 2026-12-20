/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.O2P.RenWilliams.UniversalGen.Code
public import CslibFrontier.Computability.MCSP.NP
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Foundations.Data.BitString.List.LowBits
import CslibFrontier.Foundations.Data.List.RowMajor
import Mathlib.Data.List.GetD

/-!
# Semantic Completeness of the Universal De Morgan Truth-Table Generator

This module proves that for every `n ≥ 6`, the universal circuit `rwGenCircuit n hn` hits the
`2 ^ n`-bit truth table of every `n`-input De Morgan circuit of size at most
`2 ^ n / (5 * (n + 1))`.

## Main results

* `Cslib.Complexity.RenWilliams.rwGenCircuit_hits_of_size_le`: every `n`-input De Morgan circuit
  (`n ≥ 6`) of size at most `2 ^ n / (5 * (n + 1))` has its truth table in the range of
  `rwGenCircuit n hn`.

## Implementation notes

The proof factors cleanly along the sub-gadgets of `rwGenCode`:

1. Single-gate `evalCode` evaluation rules (`getD_evalCode_const`, `getD_evalCode_not`,
   `getD_evalCode_and`, `getD_evalCode_or`) eliminate boilerplate `interpretation` unfolding.
2. Gadget semantic lemmas verify the 4-gate multiplexer (`eval_rwMuxGates`), the 15-gate universal
   De Morgan opcode evaluator (`eval_rwOpGates`), the `n`-bit equality decoders (`eval_rwEqWire`),
   and the `rwNumWires`-way one-hot wire selector (`eval_rwSelectGates`).
3. Compact description lemmas (`rwCompactGateRow`, `rwCompactInput`) encode an arbitrary small
   circuit `D` into `2 ^ (n - 1)` bits and expose each output/opcode/argument bit slice, reducing
   `rwGenCircuit_hits_of_size_le` to a strong induction matching the simulated trace against `D`.
-/

public section

namespace Cslib.Complexity.RenWilliams

open Cslib.Circuits Cslib.Circuits.Boolean

/-! ### 1. Single-gate and multiplexer/opcode gadget evaluation in `evalCode` -/

section TraceGadgets

variable {xList : List Bool} {gates : List (Op × List ℕ)}
variable (hcode : Program.IsCodeFrom signature xList.length 0 gates)
include hcode

private theorem getD_evalCode_const {j w : ℕ} {b : Bool} (hw : xList.length + j = w)
    (hg : gates[j]? = some (Op.const b, [])) :
    (evalCode interpretation false xList gates).getD w false = b :=
  hw ▸ by simpa [interpretation] using getD_evalCode interpretation false xList hcode hg

private theorem getD_evalCode_not {j w a : ℕ} (hw : xList.length + j = w)
    (hg : gates[j]? = some (Op.not, [a])) :
    (evalCode interpretation false xList gates).getD w false =
      !((evalCode interpretation false xList gates).getD a false) :=
  hw ▸ by
    simpa [interpretation, Fin.val_zero] using getD_evalCode interpretation false xList hcode hg

private theorem getD_evalCode_and {j w a b : ℕ} (hw : xList.length + j = w)
    (hg : gates[j]? = some (Op.and, [a, b])) :
    (evalCode interpretation false xList gates).getD w false =
      ((evalCode interpretation false xList gates).getD a false &&
        (evalCode interpretation false xList gates).getD b false) :=
  hw ▸ by
    simpa [interpretation, Fin.val_zero, Fin.val_one] using
      getD_evalCode interpretation false xList hcode hg

private theorem getD_evalCode_or {j w a b : ℕ} (hw : xList.length + j = w)
    (hg : gates[j]? = some (Op.or, [a, b])) :
    (evalCode interpretation false xList gates).getD w false =
      ((evalCode interpretation false xList gates).getD a false ||
        (evalCode interpretation false xList gates).getD b false) :=
  hw ▸ by
    simpa [interpretation, Fin.val_zero, Fin.val_one] using
      getD_evalCode interpretation false xList hcode hg

private theorem eval_rwMuxGates {start sel lo hi : ℕ} (hle : xList.length ≤ start)
    (hmux : ∀ k < 4, gates[start - xList.length + k]? = (rwMuxGates start sel lo hi)[k]?) :
    (evalCode interpretation false xList gates).getD (start + 3) false =
      if (evalCode interpretation false xList gates).getD sel false
      then (evalCode interpretation false xList gates).getD hi false
      else (evalCode interpretation false xList gates).getD lo false := by
  rw [getD_evalCode_or hcode (w := start + 3) (by omega) (hmux 3 (by omega)),
    getD_evalCode_and hcode (w := start + 1) (by omega) (hmux 1 (by omega)),
    getD_evalCode_and hcode (w := start + 2) (by omega) (hmux 2 (by omega)),
    getD_evalCode_not hcode (w := start) (by omega) (hmux 0 (by omega))]
  grind

private def rwEvalOp (op : Op) (a b : Bool) : Bool :=
  match op with
  | .const c => c
  | .not => !a
  | .and => a && b
  | .or => a || b

private theorem eval_rwOpGates {start op0 op1 op2 valA valB : ℕ} (hle : xList.length ≤ start)
    (hop : ∀ k < 15,
      gates[start - xList.length + k]? = (rwOpGates start op0 op1 op2 valA valB)[k]?)
    (op : Op)
    (hb0 : (evalCode interpretation false xList gates).getD op0 false = op.bits.getD 0 false)
    (hb1 : (evalCode interpretation false xList gates).getD op1 false = op.bits.getD 1 false)
    (hb2 : (evalCode interpretation false xList gates).getD op2 false = op.bits.getD 2 false) :
    (evalCode interpretation false xList gates).getD (start + 14) false =
      rwEvalOp op
        ((evalCode interpretation false xList gates).getD valA false)
        ((evalCode interpretation false xList gates).getD valB false) := by
  have hmux (off sel lo hi : ℕ) (hoff : off + 4 ≤ 15)
      (heq : ∀ k < 4, (rwOpGates start op0 op1 op2 valA valB)[off + k]? =
        (rwMuxGates (start + off) sel lo hi)[k]?) :=
    eval_rwMuxGates hcode (start := start + off) (by omega) fun k hk => by
      rw [show start + off - xList.length + k = start - xList.length + (off + k) by omega,
        hop (off + k) (by omega), heq k hk]
  rw [show start + 14 = start + 11 + 3 by omega, hmux 11 op2 (start + 10) (start + 2) (by omega) ?_,
    show start + 10 = start + 7 + 3 by omega, hmux 7 op1 op0 (start + 6) (by omega) ?_,
    show start + 6 = start + 3 + 3 by omega, hmux 3 op0 start (start + 1) (by omega) ?_,
    getD_evalCode_not hcode (w := start) (by omega) (hop 0 (by omega)),
    getD_evalCode_and hcode (w := start + 1) (by omega) (hop 1 (by omega)),
    getD_evalCode_or hcode (w := start + 2) (by omega) (hop 2 (by omega)), hb0, hb1, hb2]
  · rcases op with (_ | _) | _ | _ | _ <;> rfl
  all_goals
    intro k hk
    rcases k with _ | _ | _ | _ | k <;> first | rfl | omega

end TraceGadgets

private theorem rwNumWires_lt_two_pow {n : ℕ} (hn : 6 ≤ n) :
    rwNumWires n (2 ^ (n - 1)) < 2 ^ n := by
  have h2N : 2 * 2 ^ (n - 1) = 2 ^ n := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have := rwCompactBudgetLe hn
  have := Nat.le_mul_of_pos_right (rwGateBudget n (2 ^ (n - 1))) (by omega : 0 < 3 + 2 * n)
  have : 0 < 2 ^ (n - 1) := Nat.two_pow_pos _
  grind [rwNumWires]

/-! ### 2. Equality-decoder and wire-selector semantics for `rwGenCode` -/

section GenTrace

variable {n : ℕ} (hn : 6 ≤ n) {xList : List Bool} (hx_len : xList.length = 2 ^ (n - 1))
include hn hx_len

private theorem isCodeFrom_rwGenCode_xList :
    Program.IsCodeFrom signature xList.length 0 (rwGenCode n (2 ^ (n - 1))).1 :=
  hx_len.symm ▸ (Circuit.isSome_ofCode_iff.mp (isSome_ofCode_rwGenCode hn)).1

private theorem eval_rwInLit {i : ℕ} (hi : i < 2 ^ (n - 1)) (b : Bool) :
    (evalCode interpretation false xList (rwGenCode n (2 ^ (n - 1))).1).getD
      (rwInLit (2 ^ (n - 1)) i b) false = (xList.getD i false == b) := by
  have hin := getD_evalCode_of_lt interpretation false xList (rwGenCode n (2 ^ (n - 1))).1
    (i := i) (by omega)
  cases b
  · simp only [rwInLit, Bool.false_eq_true, ↓reduceIte,
      getD_evalCode_not (isCodeFrom_rwGenCode_xList hn hx_len)
        (w := 2 ^ (n - 1) + 2 + i) (by omega) (rwGenCode_getElem?_neg n _ i hi), hin]
    grind
  · rw [rwInLit, ite_eq_left rfl, hin, beq_true]

private theorem eval_rwEqWire {slot u : ℕ}
    (hslot : slot < rwNumEqSlots n (2 ^ (n - 1))) (hu : u < rwNumWires n (2 ^ (n - 1))) :
    (evalCode interpretation false xList (rwGenCode n (2 ^ (n - 1))).1).getD
      (rwEqWire n (2 ^ (n - 1)) slot u) false =
      decide (∀ r < n, xList.getD (rwSlotBitBase n slot + r) false = u.testBit r) := by
  have hsbl := rwSlotBitBase_add_le hn hslot
  have hstep : ∀ r < n,
      (evalCode interpretation false xList (rwGenCode n (2 ^ (n - 1))).1).getD
        (rwEqBase (2 ^ (n - 1)) + (slot * rwNumWires n (2 ^ (n - 1)) + u) * n + r) false =
        decide (∀ k ≤ r, xList.getD (rwSlotBitBase n slot + k) false = u.testBit k) := by
    intro r hr
    induction r with
    | zero =>
      rw [getD_evalCode_and (isCodeFrom_rwGenCode_xList hn hx_len) (by grind [rwEqBase])
          (rwGenCode_getElem?_eq n _ slot u 0 hslot hu hr),
        ite_eq_left rfl,
        getD_evalCode_const (isCodeFrom_rwGenCode_xList hn hx_len)
          (w := rwConstTrue (2 ^ (n - 1))) (by grind [rwConstTrue])
          (rwGenCode_getElem?_const1 n _),
        eval_rwInLit hn hx_len (i := rwSlotBitBase n slot + 0) (by omega),
        Bool.true_and, Bool.eq_iff_iff]
      simp only [beq_iff_eq, decide_eq_true_eq, Nat.le_zero, forall_eq]
    | succ r ih =>
      rw [getD_evalCode_and (isCodeFrom_rwGenCode_xList hn hx_len) (by grind [rwEqBase])
          (rwGenCode_getElem?_eq n _ slot u (r + 1) hslot hu hr),
        ite_eq_right (Nat.succ_ne_zero r), ← Nat.add_assoc, Nat.add_sub_cancel, ih (by omega),
        eval_rwInLit hn hx_len (by omega), Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Nat.le_succ_iff,
        or_imp, forall_and, forall_eq, Nat.succ_eq_add_one]
  simpa only [rwEqWire, Nat.le_sub_one_iff_lt (by omega : 0 < n)] using hstep (n - 1) (by omega)

private theorem eval_rwSelectGates (idx slot limit start uT : ℕ)
    (hslot : slot < rwNumEqSlots n (2 ^ (n - 1)))
    (hlim : limit ≤ rwNumWires n (2 ^ (n - 1))) (hNst : 2 ^ (n - 1) ≤ start)
    (hmatch : ∀ off < 2 * rwNumWires n (2 ^ (n - 1)),
      (rwGenCode n (2 ^ (n - 1))).1[start - 2 ^ (n - 1) + off]? =
        (rwSelectGates n (2 ^ (n - 1)) idx slot limit start)[off]?)
    (huT : uT < limit)
    (hbits : ∀ r < n, xList.getD (rwSlotBitBase n slot + r) false = uT.testBit r) :
    (evalCode interpretation false xList (rwGenCode n (2 ^ (n - 1))).1).getD
      (start + 2 * rwNumWires n (2 ^ (n - 1)) - 1) false =
      (evalCode interpretation false xList (rwGenCode n (2 ^ (n - 1))).1).getD
        (rwValWire n (2 ^ (n - 1)) idx uT) false := by
  set N := 2 ^ (n - 1)
  set W := rwNumWires n N
  set trace := evalCode interpretation false xList (rwGenCode n N).1
  have heq_u (u : ℕ) (hu : u < W) : trace.getD (rwEqWire n N slot u) false = decide (u = uT) := by
    rw [eval_rwEqWire hn hx_len hslot hu, Bool.eq_iff_iff]
    simp only [decide_eq_true_eq]
    refine ⟨fun h => BitString.lowBits_injective_of_lt (hu.trans (rwNumWires_lt_two_pow hn))
        ((huT.trans_le hlim).trans (rwNumWires_lt_two_pow hn)) ?_, fun e r hr => e ▸ hbits r hr⟩
    simp only [BitString.lowBits, List.map_inj_left, List.mem_range]
    exact fun r hr => (h r hr).symm.trans (hbits r hr)
  have hstep (k : ℕ) (hk : k < W) :
      trace.getD (start + 2 * k + 1) false =
        (trace.getD (if k = 0 then rwConstFalse N else start + 2 * (k - 1) + 1) false ||
          (decide (k = uT) &&
            trace.getD (if k < limit then rwValWire n N idx k else rwConstFalse N) false)) := by
    rw [getD_evalCode_or (isCodeFrom_rwGenCode_xList hn hx_len) (by omega)
        ((hmatch (2 * k + 1) (by omega)).trans
          (rwSelectGates_getElem?_odd n N idx slot limit start k hk)),
      getD_evalCode_and (isCodeFrom_rwGenCode_xList hn hx_len) (w := start + 2 * k) (by omega)
        ((hmatch (2 * k) (by omega)).trans
          (rwSelectGates_getElem?_even n N idx slot limit start k hk)),
      heq_u k hk]
  have hloop : ∀ k < W, trace.getD (start + 2 * k + 1) false =
      if uT ≤ k then trace.getD (rwValWire n N idx uT) false else false := by
    intro k hk
    induction k with
    | zero =>
      rw [hstep 0 hk, ite_eq_left rfl,
        getD_evalCode_const (isCodeFrom_rwGenCode_xList hn hx_len)
          (w := rwConstFalse N) (by grind [rwConstFalse]) (rwGenCode_getElem?_const0 n N)]
      grind
    | succ k ih =>
      rw [hstep (k + 1) hk, ite_eq_right (Nat.succ_ne_zero k), Nat.add_sub_cancel, ih (by omega)]
      grind
  rw [show start + 2 * W - 1 = start + 2 * (W - 1) + 1 by grind [rwNumWires],
    hloop (W - 1) (by grind [rwNumWires]), ite_eq_left (by omega)]

end GenTrace

/-! ### 3. Compact circuit encoding and completeness of `rwGenCircuit` -/

private def rwCompactGateRow (n : ℕ) (g : Op × List ℕ) : List Bool :=
  g.1.bits ++ BitString.lowBits n (g.2.getD 0 0) ++ BitString.lowBits n (g.2.getD 1 0)

private theorem length_rwCompactGateRow (n : ℕ) (g : Op × List ℕ) :
    (rwCompactGateRow n g).length = 3 + 2 * n := by
  simp [rwCompactGateRow]; omega

private theorem getD_rwCompactGateRow_op {n : ℕ} (g : Op × List ℕ) {k : ℕ} (hk : k < 3) :
    (rwCompactGateRow n g).getD k false = g.1.bits.getD k false := by
  rw [rwCompactGateRow, List.append_assoc, List.getD_append _ _ _ _ (by simp [hk])]

private theorem getD_rwCompactGateRow_arg {n : ℕ} (g : Op × List ℕ) {b r : ℕ} (hb : b < 2)
    (hr : r < n) :
    (rwCompactGateRow n g).getD (3 + b * n + r) false = (g.2.getD b 0).testBit r := by
  unfold rwCompactGateRow
  rcases show b = 0 ∨ b = 1 by omega with rfl | rfl
  · rw [List.append_assoc, List.getD_append_right _ _ _ _ (by simp), Op.length_bits,
      show 3 + 0 * n + r - 3 = r by omega, List.getD_append _ _ _ _ (by simp [hr]),
      BitString.getD_lowBits hr]
  · rw [List.getD_append_right _ _ _ _ (by simp), List.length_append, Op.length_bits,
      BitString.length_lowBits, show 3 + 1 * n + r - (3 + n) = r by omega,
      BitString.getD_lowBits hr]

private def rwCompactInput (n : ℕ) (D : Circuit signature n 1) : List Bool :=
  let N := 2 ^ (n - 1)
  let s := rwGateBudget n N
  BitString.lowBits n (D.outputs 0).toNat ++
    D.code.1.flatMap (rwCompactGateRow n) ++
    List.replicate ((s - D.size) * (3 + 2 * n)) false ++
    List.replicate (N - (n + s * (3 + 2 * n))) false

private theorem length_flatMap_rwCompactGateRow {n : ℕ} (D : Circuit signature n 1) :
    (D.code.1.flatMap (rwCompactGateRow n)).length = D.size * (3 + 2 * n) := by
  rw [List.length_flatMap, List.map_congr_left fun g _ => length_rwCompactGateRow n g,
    List.map_const', Circuit.length_code_fst D, List.sum_replicate, smul_eq_mul]

private theorem length_rwCompactInput {n : ℕ} (hn : 6 ≤ n) (D : Circuit signature n 1)
    (hD : D.size ≤ rwGateBudget n (2 ^ (n - 1))) :
    (rwCompactInput n D).length = 2 ^ (n - 1) := by
  have := rwCompactBudgetLe hn
  have hsum : D.size * (3 + 2 * n) + (rwGateBudget n (2 ^ (n - 1)) - D.size) * (3 + 2 * n) =
      rwGateBudget n (2 ^ (n - 1)) * (3 + 2 * n) := by
    rw [← Nat.add_mul, Nat.add_sub_cancel' hD]
  simp only [rwCompactInput, List.length_append, BitString.length_lowBits,
    length_flatMap_rwCompactGateRow, List.length_replicate]
  omega

private theorem getD_rwCompactInput_gateRow {n : ℕ} (D : Circuit signature n 1) {t k : ℕ}
    (ht : t < D.size) (hk : k < 3 + 2 * n) :
    (rwCompactInput n D).getD (n + t * (3 + 2 * n) + k) false =
      (rwCompactGateRow n (D.code.1[t]'(Circuit.length_code_fst D ▸ ht))).getD k false := by
  have := Nat.mul_le_mul_right (3 + 2 * n) ht
  simp only [rwCompactInput, List.append_assoc]
  rw [List.getD_append_right _ _ _ _ (by simp; omega), BitString.length_lowBits,
    show n + t * (3 + 2 * n) + k - n = t * (3 + 2 * n) + k by omega,
    List.getD_append _ _ _ _ (by simp only [length_flatMap_rwCompactGateRow]; grind),
    List.getD_eq_getElem?_getD,
    List.getElem?_flatMap_mul_add D.code.1 (rwCompactGateRow n) (3 + 2 * n)
      (fun g _ => length_rwCompactGateRow n g) (Circuit.length_code_fst D ▸ ht) hk,
    ← List.getD_eq_getElem?_getD]

/-- Single-gate simulation soundness: if all earlier wires `u < n + t` of `rwGenCode` match the
trace of `D` on input `idx`, then the simulated wire `n + t` agrees as well. -/
private theorem eval_rwValWire_gate {n : ℕ} (hn : 6 ≤ n) (D : Circuit signature n 1)
    (hD : D.size ≤ rwGateBudget n (2 ^ (n - 1))) {idx t : ℕ}
    (hidx : idx < 2 * 2 ^ (n - 1)) (ht_lt : t < D.size)
    (hprev : ∀ u < n + t,
      (evalCode interpretation false (rwCompactInput n D) (rwGenCode n (2 ^ (n - 1))).1).getD
        (rwValWire n (2 ^ (n - 1)) idx u) false =
        (evalCode interpretation false (BitString.lowBits n idx) D.code.1).getD u false) :
    (evalCode interpretation false (rwCompactInput n D) (rwGenCode n (2 ^ (n - 1))).1).getD
      (rwValWire n (2 ^ (n - 1)) idx (n + t)) false =
      (evalCode interpretation false (BitString.lowBits n idx) D.code.1).getD (n + t) false := by
  set N := 2 ^ (n - 1)
  set W := rwNumWires n N
  set xList := rwCompactInput n D
  have hx_len : xList.length = N := length_rwCompactInput hn D hD
  set trace := evalCode interpretation false xList (rwGenCode n N).1
  set dTrace := evalCode interpretation false (BitString.lowBits n idx) D.code.1
  have hD_code := (Circuit.isSome_ofCode_iff.mp (by simp : (Circuit.ofCode n 1 D.code).isSome)).1
  set g := D.code.1[t]'(Circuit.length_code_fst D ▸ ht_lt)
  obtain ⟨hga, hgw⟩ := hD_code.getElem t (Circuit.length_code_fst D ▸ ht_lt)
  have harg_lt (pos : ℕ) : g.2.getD pos 0 < n + t := by
    rw [List.getD_eq_getElem?_getD]
    exact match h : g.2[pos]? with
      | none => by simp; omega
      | some w => hgw w (List.mem_of_getElem? h)
  set st := rwIdxStart n N idx + n + t * rwGateBlockLen n N
  have hst_ge : N ≤ st := by grind [rwIdxStart, rwEvalBase, rwEqBase]
  have hsel_arg (b : ℕ) (hb : b < 2) :
      trace.getD (st + (b + 1) * (2 * W) - 1) false = dTrace.getD (g.2.getD b 0) false := by
    have := Nat.mul_le_mul_right n (by omega : b ≤ 1)
    have := Nat.mul_le_mul_right (2 * W) (by omega : b ≤ 1)
    rw [show st + (b + 1) * (2 * W) - 1 = st + b * (2 * W) + 2 * W - 1 by grind,
      eval_rwSelectGates hn hx_len idx (1 + b + 2 * t) (n + t) (st + b * (2 * W)) (g.2.getD b 0)
        (by grind [rwNumEqSlots]) (by grind [rwNumWires]) (by omega) (fun off hoff => by
          rw [show st + b * (2 * W) - N + off = st - N + (b * (2 * W) + off) by omega,
            rwGenCode_getElem?_simGate n N idx t _ hidx (ht_lt.trans_le hD)
              (by grind [rwGateBlockLen])]
          rcases show b = 0 ∨ b = 1 by omega with rfl | rfl
          · simpa using rwSimGateGates_getElem?_selA n N idx t off hoff
          · simpa using rwSimGateGates_getElem?_selB n N idx t off hoff)
        (harg_lt b) fun r hr => by
          rw [show rwSlotBitBase n (1 + b + 2 * t) = n + t * (3 + 2 * n) + (3 + b * n) by
              rcases show b = 0 ∨ b = 1 by omega with rfl | rfl <;> grind [rwSlotBitBase],
            Nat.add_assoc, getD_rwCompactInput_gateRow D ht_lt (by grind),
            getD_rwCompactGateRow_arg g hb hr]]
    exact hprev _ (harg_lt b)
  set baseOp := n + t * (3 + 2 * n)
  have hsbl := rwSlotBitBase_left n t ▸
    rwSlotBitBase_add_le hn (slot := 1 + 2 * t) (by grind [rwNumEqSlots])
  have hop_bit (k : ℕ) (hk : k < 3) : trace.getD (baseOp + k) false = g.1.bits.getD k false := by
    rw [getD_evalCode_of_lt interpretation false xList _ (by omega),
      getD_rwCompactInput_gateRow D ht_lt (by omega), getD_rwCompactGateRow_op _ hk]
  have hd_step : dTrace.getD (n + t) false =
      interpretation g.1 fun a => g.2[a.val]?.elim false (dTrace.getD · false) := by
    simpa only [BitString.length_lowBits] using getD_evalCode interpretation false
      (BitString.lowBits n idx) ((BitString.length_lowBits n idx).symm ▸ hD_code)
      (List.getElem?_eq_getElem (Circuit.length_code_fst D ▸ ht_lt))
  rw [show rwValWire n N idx (n + t) = st + 4 * W + 14 by grind [rwValWire, rwGateBlockLen],
    eval_rwOpGates (isCodeFrom_rwGenCode_xList hn hx_len) (by omega) (fun k hk => by
        rw [show st + 4 * W - xList.length + k = st - N + (4 * W + k) by omega,
          rwGenCode_getElem?_simGate n N idx t (4 * W + k) hidx (ht_lt.trans_le hD)
            (by grind [rwGateBlockLen]), rwSimGateGates_getElem?_op n N idx t k])
      g.1 (by simpa only [add_zero] using hop_bit 0 (by omega)) (hop_bit 1 (by omega))
      (hop_bit 2 (by omega)), hd_step,
    show st + 2 * W - 1 = st + (0 + 1) * (2 * W) - 1 by omega, hsel_arg 0 (by decide),
    show st + 4 * W - 1 = st + (1 + 1) * (2 * W) - 1 by omega, hsel_arg 1 (by decide)]
  cases hgop : g.1 with
  | const _ => rfl
  | not => simp [rwEvalOp, interpretation, List.getElem?_eq_getElem (show 0 < g.2.length by grind)]
  | and | or =>
    simp [rwEvalOp, interpretation, List.getElem?_eq_getElem (show 0 < g.2.length by grind),
      List.getElem?_eq_getElem (show 1 < g.2.length by grind)]

/-- **Completeness of `rwGenCircuit`**: every `n`-input De Morgan circuit (`n ≥ 6`) of size at most
`2 ^ n / (5 * (n + 1))` has its `2 ^ n`-bit truth table in the range of `rwGenCircuit n hn`. -/
theorem rwGenCircuit_hits_of_size_le {n : ℕ} (hn : 6 ≤ n)
    (D : Circuit signature n 1) (hD : D.size ≤ 2 ^ n / (5 * (n + 1))) :
    ∃ w : BitString (2 ^ (n - 1)),
      List.ofFn ((rwGenCircuit n hn).eval interpretation w) =
        List.ofFn (MCSP.truthTable n (fun x => D.eval interpretation x 0)) := by
  set N := 2 ^ (n - 1)
  have h2N : 2 * N = 2 ^ n := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  set s := rwGateBudget n N
  have hD' : D.size ≤ s := by simpa only [s, rwGateBudget, h2N] using hD
  set W := rwNumWires n N
  set xList := rwCompactInput n D
  have hx_len : xList.length = N := length_rwCompactInput hn D hD'
  refine ⟨BitString.ofList N xList, List.ext_getElem (by simp) fun idx h1 _ => ?_⟩
  set trace := evalCode interpretation false xList (rwGenCode n N).1
  simp only [List.length_ofFn] at h1
  simp only [List.getElem_ofFn, MCSP.truthTable_apply]
  have hidx_2N : idx < 2 * N := h2N.symm ▸ h1
  rw [Circuit.eval_eq_evalOutput, code_rwGenCircuit, BitString.ofFn_ofList hx_len, evalOutput]
  have hcode_out : ((rwGenCircuit n hn).outputs ⟨idx, h1⟩).toNat = rwOutWire n N idx := by
    have h : (rwGenCircuit n hn).code.2[idx]? = (rwGenCode n N).2[idx]? :=
      congrArg (fun p => p.2[idx]?) (code_rwGenCircuit hn)
    simpa [Circuit.code, rwGenCode, h1, List.getElem?_range hidx_2N] using h
  let xIdx := BitString.lowBits n idx
  let dTrace := evalCode interpretation false xIdx D.code.1
  have hval_agree : ∀ u < n + D.size,
      trace.getD (rwValWire n N idx u) false = dTrace.getD u false := by
    intro u
    induction u using Nat.strong_induction_on with
    | ind u ih =>
      intro hu
      by_cases hun : u < n
      · rw [getD_evalCode_const (isCodeFrom_rwGenCode_xList hn hx_len)
            (by grind [rwValWire, rwIdxStart, rwEvalBase, rwEqBase])
            (rwGenCode_getElem?_idxInput n N idx u hidx_2N hun),
          getD_evalCode_of_lt interpretation false xIdx _ (by simp [xIdx, hun]),
          BitString.getD_lowBits hun]
      · rw [show u = n + (u - n) by omega]
        exact eval_rwValWire_gate hn D hD' hidx_2N (by omega) fun m hm => ih m (by omega) (by omega)
  rw [hcode_out,
    show rwOutWire n N idx = rwIdxStart n N idx + n + s * rwGateBlockLen n N + 2 * W - 1 by
      grind [rwOutWire, rwIdxBlockLen],
    eval_rwSelectGates hn hx_len idx 0 W
      (rwIdxStart n N idx + n + s * rwGateBlockLen n N) (D.outputs 0).toNat
      (by grind [rwNumEqSlots]) le_rfl (by grind [rwIdxStart, rwEvalBase, rwEqBase])
      (fun off hoff => rwGenCode_getElem?_outSelect n N idx off hidx_2N hoff)
      ((D.outputs 0).toNat_lt.trans_le (by grind [rwNumWires])) (fun r hr => by
        simp only [rwSlotBitBase, ↓reduceIte, zero_add, xList, rwCompactInput, List.append_assoc]
        rw [List.getD_append _ _ _ _ (by simp [hr]), BitString.getD_lowBits hr]),
    hval_agree _ (D.outputs 0).toNat_lt, Circuit.eval_eq_evalOutput, evalOutput]
  dsimp only [dTrace, xIdx]
  rw [BitString.lowBits_eq_ofFn_equivFin_symm n ⟨idx, h1⟩]

end Cslib.Complexity.RenWilliams
