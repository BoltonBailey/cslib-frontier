/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.InstructionFetch
public import CslibFrontier.Computability.Circuit.Boolean.Encoding
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Words
public import CslibFrontier.Computability.WordRAM.BoundedExec
import CslibFrontier.Computability.Complexity.Problems.CircuitValue.Compilation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
import CslibFrontier.Computability.WordRAM.Native
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.StrideOmega
import Mathlib.Data.List.GetD

/-!
# Uniform checked register arithmetic for the public word RAM

A polynomial-time tape evaluator reads a one-hot opcode, three word buses and the
register file. It computes an exact result or signals an undefined instruction or overflow.
A shift exponent is capped before constructing a power of two. Generic Boolean compilation
then certifies polynomial-time generation and polynomial size for the complete datapath,
including dynamic operand selection and writeback.

## Main definitions

* `result`: the value an opcode computes from its immediate and two source words.
* `readReg`, `withDecoded`, `runTape`: the tape evaluator reading a register, splitting a decoded
  row into its fields, and computing the next register file with a fault bit.
* `writeOutcome`: read a register file and fault bit as the outcome of a writing instruction.
* `Family`: a uniform polynomial-size circuit family computing `runTape`.

## Main results

* `exists_family`: such a family exists.
* `writeback`: the output register words and fault wire of a circuit computing `runTape` on a
  decoded row, for every opcode, destination and result.
* `step_row`: on a register-only instruction, such a circuit's outputs give its exact step.
* `readReg_poly`, `withDecoded_poly`: register reads and field decoding run in polynomial time.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, Section 14.1,
  encoding a random access trace][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler

/-- Read a register file and fault flag as the outcome of a sequential writing instruction. -/
@[expose] def writeOutcome {r w : ℕ} (out : BitString (r * w + 1)) (pc : ℕ)
    (mem : ℕ → ℕ) : Outcome r :=
  if out (Fin.last (r * w)) then .fault else .next ⟨pc + 1, regWords (Fin.init out), mem⟩

namespace ExactArithmetic

open Circuits Circuits.Boolean Turing.MultiTapeTM ComputableInPolyTime

/-- Compute a result or a number outside the word range. Immediate and source values come
from the fetched operand and register buses. The shift cap preserves success and fault. -/
@[expose] def result (w tag imm a b : ℕ) : ℕ :=
  if tag = 1 then imm else if tag = 2 then a else if tag = 3 then w
  else if tag = 4 then a + b else if tag = 5 then (if b ≤ a then a - b else 2 ^ w)
  else if tag = 6 then a * b else if tag = 7 then (if b = 0 then 2 ^ w else a / b)
  else if tag = 8 then (if b = 0 then 2 ^ w else a % b)
  else if tag = 9 then a &&& b else if tag = 10 then a ||| b else if tag = 11 then a ^^^ b
  else if tag = 12 then a * 2 ^ min w b else if tag = 13 then a >>> b else 2 ^ w

/-- The exact word write succeeds precisely for values representable at this width. -/
private def checked (w n : ℕ) : Option ℕ := if Fits w n then some n else none

/-- The numeric check agrees with all ten exact native binary operations, including
underflow, zero divisors and shifts whose exponent is itself a full word. -/
private theorem checked_binary (w : ℕ) (op : BinOp) (imm a b : ℕ) :
    checked w (result w (Uniform.binaryTag op) imm a b) =
      (op.evalExact a b).bind (checked w) := by
  have hs : checked w (a * 2 ^ min w b) = checked w (a <<< b) := by
    simpa [checked] using (checkedShiftLeft_eq w a b).symm
  cases op <;> simp [result, Uniform.binaryTag, hs]
  all_goals split <;> simp_all [checked, Fits]

/-- Read a little-endian register block, capping the tape index by the register count. -/
@[expose] def readReg (r w i : ℕ) (regs : List Bool) : ℕ :=
  ofBits ((regs.drop (min r i * w)).take w)

private def writeTape (r w d v : ℕ) (regs : List Bool) : List Bool :=
  (List.range (r * w)).map (fun j =>
    if j / w = d then v.testBit (j % w) else regs.getD j false) ++ [decide (2 ^ w ≤ v)]

/-- Read the first asserted opcode, three operand words and the remaining tape.
The arithmetic and control evaluators share this layout on arbitrary inputs. -/
@[expose] def withDecoded (w : ℕ) (u : List Bool)
    (k : ℕ → ℕ → ℕ → ℕ → List Bool → List Bool) : List Bool :=
  let tag := (u.take 32).idxOf true
  let args := u.drop 32
  let d := ofBits (args.take w)
  let rest := args.drop w
  let i := ofBits (rest.take w)
  let high := rest.drop w
  let j := ofBits (high.take w)
  k tag d i j (high.drop w)

/-- Evaluate a decoded instruction row followed by its register bits. The output contains
the complete next register file and a fault bit. It has the same width on malformed inputs. -/
def runTape (r w : ℕ) (u : List Bool) : List Bool :=
  withDecoded w u fun tag d i j regs =>
    writeTape r w d (result w tag i (readReg r w i regs) (readReg r w j regs)) regs

private theorem result_poly {α : Type} {enc : α ↪ List Bool} {w t v a b : α → ℕ}
    (hw : ComputableInPolyTime w enc encUnary) (ht : ComputableInPolyTime t enc encNat)
    (hv : ComputableInPolyTime v enc encNat) (ha : ComputableInPolyTime a enc encNat)
    (hb : ComputableInPolyTime b enc encNat) :
    ComputableInPolyTime (fun x => result (w x) (t x) (v x) (a x) (b x)) enc encNat := by
  polytime [result]

/-- Read a computed register address within polynomial time. -/
theorem readReg_poly {α : Type} {enc : α ↪ List Bool} {r w i : α → ℕ}
    {regs : α → List Bool} (hr : ComputableInPolyTime r enc encUnary)
    (hw : ComputableInPolyTime w enc encUnary) (hi : ComputableInPolyTime i enc encNat)
    (hx : ComputableInPolyTime regs enc encBits) :
    ComputableInPolyTime (fun x => readReg (r x) (w x) (i x) (regs x)) enc encNat := by
  polytime [readReg]

private theorem writeTape_poly {α : Type} {enc : α ↪ List Bool} {r w d v : α → ℕ}
    {regs : α → List Bool} (hr : ComputableInPolyTime r enc encUnary)
    (hw : ComputableInPolyTime w enc encUnary) (hd : ComputableInPolyTime d enc encNat)
    (hv : ComputableInPolyTime v enc encNat) (hx : ComputableInPolyTime regs enc encBits) :
    ComputableInPolyTime (fun x => writeTape (r x) (w x) (d x) (v x) (regs x)) enc encBits := by
  unfold writeTape
  apply bitsAppend
  · apply mapToBitsWithInput (range.comp (unary_mul' hr hw))
    have hq := fst enc encUnary
    have hj := snd enc encUnary
    have hwq := hw.comp hq
    have hdq := hd.comp hq
    have hvq := hv.comp hq
    have hxq := hx.comp hq
    have hjd := unary_to_binary.comp (unary_div' hj hwq)
    have hjm := unary_mod' hj hwq
    apply ite_decide (decide_eq' hjd hdq) (binary_testBit hvq hjm)
    exact bitsGetDWithInput hxq hj false
  · polytime

/-- A polynomial-time computation on decoded fields runs in polynomial time on raw tape. -/
theorem withDecoded_poly {α : Type} {enc : α ↪ List Bool} {w : α → ℕ} {u : α → List Bool}
    {k : α → ℕ → ℕ → ℕ → ℕ → List Bool → List Bool}
    (hw : ComputableInPolyTime w enc encUnary) (hu : ComputableInPolyTime u enc encBits)
    (hk : ∀ {t a b c : α → ℕ} {rest : α → List Bool},
      ComputableInPolyTime t enc encNat → ComputableInPolyTime a enc encNat →
      ComputableInPolyTime b enc encNat → ComputableInPolyTime c enc encNat →
      ComputableInPolyTime rest enc encBits →
      ComputableInPolyTime (fun x => k x (t x) (a x) (b x) (c x) (rest x)) enc encBits) :
    ComputableInPolyTime (fun x => withDecoded (w x) (u x) (k x)) enc encBits := by
  unfold withDecoded
  apply hk <;> polytime

/-- Native polynomial-time evaluation from unary register count and width, on arbitrary raw
input bits. It bounds the indices and the output before emitting unary work tapes. -/
private theorem runTape_poly :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × List Bool => runTape p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary encUnary) encBits) encBits := by
  have hr : ComputableInPolyTime (fun p : (ℕ × ℕ) × List Bool => p.1.1)
      (encProd (encProd encUnary encUnary) encBits) encUnary := by polytime
  have hw : ComputableInPolyTime (fun p : (ℕ × ℕ) × List Bool => p.1.2)
      (encProd (encProd encUnary encUnary) encBits) encUnary := by polytime
  unfold runTape
  apply withDecoded_poly hw (by polytime)
  intro t d i j regs ht hd hi hj hx
  exact writeTape_poly hr hw hd (result_poly hw ht hi (readReg_poly hr hw hi hx)
    (readReg_poly hr hw hj hx)) hx

/-- Scanning the opcode wires finds the asserted one, or runs past all 32 wires. -/
private theorem oneHotIndex (n : ℕ) :
    (List.ofFn (fun i : Fin 32 => decide (n = i))).idxOf true = min n 32 := by
  let tags := List.ofFn (fun i : Fin 32 => decide (n = i))
  by_cases h : n < 32
  · have hm : true ∈ tags := List.mem_ofFn.mpr ⟨⟨n, h⟩, by simp⟩
    have hg := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hm)
    simp only [tags, List.getElem_ofFn, decide_eq_true_eq] at hg
    rw [Nat.min_eq_left h.le]
    exact hg.symm
  · have hm : true ∉ tags := by
      simp only [tags, List.mem_ofFn, decide_eq_true_eq, not_exists]
      omega
    rw [Nat.min_eq_right (by omega), List.idxOf_eq_length hm, List.length_ofFn]

/-- Reading the packed register file agrees with its word-valued interpretation. -/
theorem readReg_ofFn {r w : ℕ} (x : BitString (r * w)) (i : Fin r) :
    readReg r w i (List.ofFn x) = regWords x i := by
  have he := BitString.listBlock_ofFn x i
  simp only [readReg, Nat.min_eq_right i.isLt.le]
  rw [← BitString.listBlock, he, ofBits_ofFn]
  rfl

private theorem withDecoded_decoded {w : ℕ} {f : Uniform.Record}
    (ha : Fits w f.first) (hb : Fits w f.second) (hc : Fits w f.third)
    (tail : List Bool) (k : ℕ → ℕ → ℕ → ℕ → List Bool → List Bool) :
    withDecoded w (List.ofFn (decoded w f) ++ tail) k =
      k (min f.opcode 32) f.first f.second f.third tail := by
  simp (disch := simp) only [withDecoded, decoded_eq, List.ofFn_fin_append, List.append_assoc,
    List.take_left', List.drop_left', oneHotIndex, ofBits_ofFn, word, Equiv.apply_symm_apply,
    Fin.val_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hc]

/-- Reading a decoded row recovers its fields and leaves the suffix untouched. -/
theorem withDecoded_append {w : ℕ} {f : Uniform.Record} (ho : f.opcode < 32)
    (ha : Fits w f.first) (hb : Fits w f.second) (hc : Fits w f.third)
    (tail : List Bool) (k : ℕ → ℕ → ℕ → ℕ → List Bool → List Bool) :
    withDecoded w (List.ofFn (decoded w f) ++ tail) k =
      k f.opcode f.first f.second f.third tail := by
  rw [withDecoded_decoded ha hb hc, Nat.min_eq_left ho.le]

private theorem result_of_lt {w tag imm a b : ℕ} (h : 13 < tag) :
    result w tag imm a b = 2 ^ w := by
  simp (disch := omega) only [result, ite_eq_right]

-- Every tag outside `1`–`13` gives the out-of-range value, so capping the tag changes nothing.
private theorem result_min (w tag imm a b : ℕ) :
    result w (min tag 32) imm a b = result w tag imm a b := by
  rcases Nat.lt_or_ge tag 32 with h | h
  · rw [Nat.min_eq_left h.le]
  · rw [Nat.min_eq_right h, result_of_lt (by omega), result_of_lt (by omega)]

private def written {r w : ℕ} (d v : ℕ) (x : BitString (r * w)) : BitString (r * w + 1) :=
  Fin.append (fun j => if j.val / w = d then v.testBit (j.val % w) else x j)
    (fun _ => decide (2 ^ w ≤ v))

private theorem writeTape_bits {r w : ℕ} (d v : ℕ) (x : BitString (r * w)) :
    writeTape r w d v (List.ofFn x) = List.ofFn (written d v x) := by
  rw [written, List.ofFn_fin_append, writeTape]
  congr 1
  apply List.ext_getElem
  · simp
  · intro k h₁ h₂
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    have hk : k < (List.ofFn x).length := by simpa using h₂
    rw [List.getD_eq_getElem _ _ hk, List.getElem_ofFn]

private def after {r w : ℕ} (x : BitString (r * w)) (dst : Fin r) (pc : ℕ)
    (mem : ℕ → ℕ) : Option ℕ → Outcome r
  | none => .fault
  | some v => .next ⟨pc + 1, Function.update (regWords x) dst v, mem⟩

-- The destination may be outside the register bank and the result may overflow.
-- Either way the low bits still describe the actual output wires.
private theorem written_reg {r w : ℕ} (d v : ℕ) (x : BitString (r * w)) (i : Fin r) :
    regWords (Fin.init (written d v x)) i = if i.val = d then v % 2 ^ w else regWords x i := by
  have block : BitString.block (Fin.init (written d v x)) i =
      if i.val = d then word w v else BitString.block x i := by
    funext k
    have hk := k.isLt
    have hq : (finProdFinEquiv (i,k)).val / w = i.val := by
      rw [finProdFinEquiv_apply_val]
      stride_omega
    have hm : (finProdFinEquiv (i,k)).val % w = k.val := by
      rw [finProdFinEquiv_apply_val]
      stride_omega
    simp only [BitString.block_apply, Fin.init, written,
      show (finProdFinEquiv (i,k)).castSucc = Fin.castAdd 1 (finProdFinEquiv (i,k)) from rfl,
      Fin.append_left, hq, hm, ite_apply, word, BitString.equivFin_symm_apply, Fin.val_ofNat,
      Nat.testBit_mod_two_pow, k.isLt, decide_true, Bool.true_and]
  simp only [regWords, block, apply_ite (BitString.equivFin w), apply_ite Fin.val,
    word, Equiv.apply_symm_apply, Fin.val_ofNat]

private theorem written_outcome {r w : ℕ} (dst : Fin r) (v : ℕ) (x : BitString (r * w))
    (pc : ℕ) (mem : ℕ → ℕ) :
    writeOutcome (written dst.val v x) pc mem = after x dst pc mem (checked w v) := by
  have hf : written dst.val v x (Fin.last (r * w)) = decide (2 ^ w ≤ v) :=
    Fin.append_right _ _ (0 : Fin 1)
  by_cases hv : Fits w v
  · have hn := Nat.not_le.mpr hv
    simp only [writeOutcome, hf, hn, decide_false, Bool.false_eq_true, ↓reduceIte,
      checked, hv, after]
    congr 3
    funext i
    rw [written_reg, Nat.mod_eq_of_lt hv]
    simp only [Function.update_apply, Fin.ext_iff]
  · have hn : 2 ^ w ≤ v := Nat.le_of_not_gt hv
    simp [writeOutcome, hf, hn, checked, hv, after]

/-- Circuits computing `runTape` exactly, one for every register count `r` and width `w`, with a
polynomial-time code generator and one polynomial gate bound in the unary encoding of `(r, w)`. -/
structure Family where
  /-- One multi-output Boolean circuit at each register count and word width. -/
  circuitry : (r w : ℕ) → Circuit signature (aluWidth w + r * w) (r * w + 1)
  /-- Polynomial-time generation of the binary code. -/
  uniform : ComputableInPolyTime (fun q : ℕ × ℕ => (circuitry q.1 q.2).code)
    (encProd encUnary encUnary) encCode
  /-- One size polynomial works at every pair of widths. -/
  bound : Polynomial ℕ
  /-- Gate count charged against the unary parameter encoding. -/
  size_le : ∀ r w, (circuitry r w).size ≤ bound.eval ((encProd encUnary encUnary) (r,w)).length
  /-- The compiled wires produce exactly the tape evaluator's bits. -/
  correct : ∀ r w (x : BitString (aluWidth w + r * w)),
    List.ofFn ((circuitry r w).eval interpretation x) = runTape r w (List.ofFn x)

/-- Compile the certified tape evaluator to a polynomial-size uniform De Morgan family. -/
theorem exists_family : Nonempty Family := by
  let arity := fun q : ℕ × ℕ => aluWidth q.2 + q.1 * q.2
  let outputs := fun q : ℕ × ℕ => q.1 * q.2 + 1
  have hn : ComputableInPolyTime arity (encProd encUnary encUnary) encUnary := by
    unfold arity aluWidth
    fun_prop
  have hm : ComputableInPolyTime outputs (encProd encUnary encUnary) encUnary := by
    unfold outputs
    fun_prop
  obtain ⟨cs, p, hcode, hbound, he⟩ := Complexity.CircuitValue.exists_uniformCircuitFamily_exact
    hn hm runTape_poly (fun q u _ => by simp [runTape, withDecoded, writeTape, outputs])
  refine ⟨⟨fun r w => cs (r,w), hcode, p, fun r w => hbound (r,w), ?_⟩⟩
  intro r w x
  simpa only [Complexity.evalCircuitOutputs_code] using he (r,w) (List.ofFn x) (by simp [arity])

private theorem eval_fields {r w : ℕ} {c : Circuit signature (aluWidth w + r * w) (r * w + 1)}
    (hc : ∀ x, List.ofFn (c.eval interpretation x) = runTape r w (List.ofFn x))
    (x : BitString (r * w)) (f : Uniform.Record) (hd : Fits w f.first) (hi : Fits w f.second)
    (hj : Fits w f.third) :
    c.eval interpretation (Fin.append (decoded w f) x) =
      written f.first (result w f.opcode f.second (readReg r w f.second (List.ofFn x))
        (readReg r w f.third (List.ofFn x))) x := by
  apply List.ofFn_inj.mp
  rw [hc, runTape, List.ofFn_fin_append, withDecoded_decoded hd hi hj, writeTape_bits, result_min]

/-- The low output words and overflow wire of a circuit computing `runTape` on a decoded row,
for every opcode, even when the destination lies outside the register file or the computed
value does not fit. -/
theorem writeback {r w : ℕ} {c : Circuit signature (aluWidth w + r * w) (r * w + 1)}
    (hc : ∀ x, List.ofFn (c.eval interpretation x) = runTape r w (List.ofFn x))
    (x : BitString (r * w)) (f : Uniform.Record) (hd : Fits w f.first) (hi : Fits w f.second)
    (hj : Fits w f.third) :
    let v := result w f.opcode f.second (readReg r w f.second (List.ofFn x))
      (readReg r w f.third (List.ofFn x))
    let out := c.eval interpretation (Fin.append (decoded w f) x)
    out (Fin.last (r * w)) = decide (2 ^ w ≤ v) ∧
      ∀ i, regWords (Fin.init out) i = if i.val = f.first then v % 2 ^ w else regWords x i := by
  dsimp only
  rw [eval_fields hc x f hd hi hj]
  exact ⟨Fin.append_right _ _ (0 : Fin 1), written_reg _ _ x⟩

private theorem step_binary {r w : ℕ} (p : Program .exact r) (pc : ℕ) (x : BitString (r * w))
    (mem : ℕ → ℕ) (op : BinOp) (dst a b : Fin r) (hp : p[pc]? = some (.op (.exactBin op dst a b))) :
    step w p ⟨pc, regWords x, mem⟩ = after x dst pc mem
      ((op.evalExact (regWords x a) (regWords x b)).bind (checked w)) := by
  cases he : op.evalExact (regWords x a) (regWords x b) with
  | none => exact step_op_fault hp (by simp only [Op.eval_exactBin, he, Option.bind_none])
  | some v =>
    have hs : (Op.exactBin op dst a b).eval w ⟨regWords x, mem⟩ =
        Data.put w ⟨regWords x, mem⟩ dst v := by
      simp only [Op.eval_exactBin, he, Option.bind_some]
    by_cases hv : Fits w v
    · rw [step_op hp (x := (Data.mk (regWords x) mem).set dst v) (by simp [hs, Data.put, hv])]
      simp [hv, checked, after, Data.set]
    · rw [step_op_fault hp (by simp [hs, Data.put, hv])]
      simp [hv, checked, after]

/-- On a register-only instruction, a circuit computing `runTape` gives its exact step. -/
theorem step_row {r w : ℕ} {c : Circuit signature (aluWidth w + r * w) (r * w + 1)}
    (hc : ∀ x, List.ofFn (c.eval interpretation x) = runTape r w (List.ofFn x))
    (p : Program .exact r) (pc : ℕ) (x : BitString (r * w)) (mem : ℕ → ℕ) (o : Op .exact r)
    (ho : IsRegOnlyOp o) (hp : p[pc]? = some (.op o)) :
    let f := fields (some (.native (.op o)))
    Fits w f.first → Fits w f.second → Fits w f.third →
    step w p ⟨pc,regWords x,mem⟩ = writeOutcome
      (c.eval interpretation (Fin.append (decoded w f) x)) pc mem := by
  intro f hd hi hj
  rw [eval_fields hc x f hd hi hj]
  cases o with
  | load _ _ | store _ _ => simp [IsRegOnlyOp] at ho
  | const dst v =>
    have h : f = ⟨1,dst.val,v,0⟩ := by simp [f,fields,Uniform.record]
    rw [h] at hi ⊢
    simp only [written_outcome]
    simp [step, hp, result, checked, hi, after, Data.put, Data.set]
  | copy dst a =>
    have h : f = ⟨2,dst.val,a.val,0⟩ := by simp [f,fields,Uniform.record]
    rw [h]
    have hv : Fits w (regWords x a) := fits_regWords x a
    simp [written_outcome, step, hp, result, readReg_ofFn, checked, hv, after, Data.set]
  | alu op dst args =>
    cases op with
    | width =>
      change Fin 0 → Fin r at args
      obtain rfl : args = ![] := Subsingleton.elim _ _
      have h : f = ⟨3,dst.val,0,0⟩ := by simp [f,fields,Uniform.record]
      rw [h]
      have hv : Fits w w := Nat.lt_two_pow_self
      simp [written_outcome, step, hp, result, checked, hv, after, Op.eval, StandardOp.evalExact,
        Data.put, Data.set]
    | bin op =>
      change Fin 2 → Fin r at args
      obtain ⟨a, b, rfl⟩ : ∃ a b : Fin r, args = ![a, b] :=
        ⟨args 0, args 1, funext fun i => by fin_cases i <;> rfl⟩
      have h : f = ⟨Uniform.binaryTag op,dst.val,a.val,b.val⟩ := by
        simp [f, fields, Uniform.record]
      rw [h]
      simp only [readReg_ofFn, written_outcome, checked_binary]
      exact step_binary p pc x mem op dst a b hp

end ExactArithmetic

end Cslib.WordRAM.RegisterTrace.Compiler
