/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.AugmentedFreeSites
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
import CslibFrontier.Computability.WordRAM.Trace.ProcessorSlotBits
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryTestBit
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Sqrt
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Tactic.PolyTime

/-!
# The pins and free sites of the augmented public graph in polynomial time

`AugmentedFreeSites` fixes the pins `augmentedExteriorSpec w n t s` of the augmented public graph
and numbers its free exterior sites in closed form. This file computes both in polynomial time.

`augmentedInputPin` and `augmentedOutputPin` evaluate one input or output pin by arithmetic on
the block widths of the two clocks. An input pin of the main clock's start row also reads the
observed words of its initial registers `s`, passed as a list; the writer's start row is
computed from the public bounds. `augmentedOutputPin_eq` shows that at the word size `w + 1` the
output evaluator gives the output pins of `augmentedExteriorSpec w n t s`.
`augmentedInputPin_eq` shows the same for the input evaluator at the word size `w + 1` and the
program counter `s.pc`, when the list holds the observed words of `s` in its first `r + 2`
entries. Both evaluators are polynomial-time on binary naturals in every word size `W`, and so
are the counts and positions of the free sites.

On the way, the bus width, the event stride, and the writer's tick count, stream bit count and
tape base are shown to be polynomial-time. The bus width is computed from a binary word size
without the power `2 ^ (W + 1)`.

## Main definitions

* `Cslib.WordRAM.Probe.NativeTraceCheck.augmentedInputPin`,
  `Cslib.WordRAM.Probe.NativeTraceCheck.augmentedOutputPin`: closed-form evaluators that agree
  with the input and output pins of `augmentedExteriorSpec w n t s` at the word size `w + 1`
  (the input pin at `pc = s.pc`, when the list holds the observed words of `s`; see
  `Cslib.WordRAM.Probe.NativeTraceCheck.augmentedInputPin_eq`).

## Main results

* `Cslib.WordRAM.Probe.NativeTraceCheck.augmentedInputPin_eq`: if `origStartRow.getD c 0` is the
  observed word of column `columnAt c` of `s` for every `c : Fin (r + 2)`, then
  `augmentedInputPin r (w + 1) n t s.pc origStartRow` is the input pin of
  `augmentedExteriorSpec w n t s` at every input index.
* `Cslib.WordRAM.Probe.NativeTraceCheck.augmentedOutputPin_eq`:
  `augmentedOutputPin r (w + 1) n t` is the output pin of `augmentedExteriorSpec w n t s` at
  every output index.
* `Cslib.WordRAM.Probe.NativeTraceCheck.augmentedInputPin_polyTime`: the input pin is
  polynomial-time, with the start row a list of binary naturals and all numbers in binary.
* `Cslib.WordRAM.Probe.NativeTraceCheck.augmentedOutputPin_polyTime`: the output pin is
  polynomial-time, with all numbers in binary.
* `Cslib.WordRAM.Probe.NativeTraceCheck.augmentedFreeInputCount_polyTime`,
  `Cslib.WordRAM.Probe.NativeTraceCheck.augmentedFreeInputAt_polyTime`,
  `Cslib.WordRAM.Probe.NativeTraceCheck.augmentedInputWidth_polyTime`,
  `Cslib.WordRAM.Probe.NativeTraceCheck.augmentedFreeSiteCount_polyTime`: the counts and
  positions of the free input sites, the input width and the free-site count are
  polynomial-time, with all numbers in binary.
* `Cslib.WordRAM.Probe.NativeTraceCheck.augmentedFreeOutputAt_polyTime`: the positions of the
  free output sites are polynomial-time, with all numbers in binary.
* `Cslib.WordRAM.RegisterTrace.Compiler.RowAdjacency.busWidth_binary_polyTime`: the bus width
  is polynomial-time on binary naturals, with the result in binary.
* `Cslib.WordRAM.RegisterTrace.Compiler.RowAdjacency.busWidth_polyTime`: the bus width is
  polynomial-time with the word size in unary, the other numbers in binary, and the result in
  unary.
* `Cslib.WordRAM.RegisterTrace.Compiler.EventOutput.outputWidth_polyTime`,
  `Cslib.WordRAM.RegisterTrace.Jobs.Writer.StreamPipeline.bitCount_polyTime`,
  `Cslib.WordRAM.RegisterTrace.Compiler.PublicCount.writerTicks_polyTime`,
  `Cslib.WordRAM.RegisterTrace.Compiler.PublicCount.writerBase_polyTime`: the event stride, the
  stream bit count, and the writer's tick count and tape base are polynomial-time on binary
  naturals.
-/

public section

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-! ### Widths of the clocks and the writer -/

namespace Cslib.WordRAM.RegisterTrace.Compiler.RowAdjacency

/-- `busWidth r w pc t` is polynomial-time, with `w` in unary, `r`, `pc` and `t` in binary, and
the result in unary. -/
@[fun_prop]
theorem busWidth_polyTime {γ : Type} {encIn : γ ↪ List Bool} {r w pc t : γ → ℕ}
    (hr : ComputableInPolyTime r encIn encNat) (hw : ComputableInPolyTime w encIn encUnary)
    (hpc : ComputableInPolyTime pc encIn encNat) (ht : ComputableInPolyTime t encIn encNat) :
    ComputableInPolyTime (fun x => busWidth (r x) (w x) (pc x) (t x)) encIn encUnary := by
  simp only [busWidth, Nat.log2_eq_log_two]
  fun_prop

/-- Adding `2 ^ (w + 1)` to `m` raises the base-two logarithm `L` of `m` to `w + 1` when
`L ≤ w`. Otherwise it adds one to `L` exactly when the sum reaches `2 ^ (L + 1)`, that is, when
the gap `2 ^ (L + 1) - m - 1` is below `2 ^ (w + 1)`. -/
private theorem log_add_two_pow (m w : ℕ) :
    Nat.log 2 (m + 2 ^ (w + 1)) =
      if Nat.log 2 m ≤ w then w + 1
      else if Nat.log 2 (2 ^ (Nat.log 2 m + 1) - m - 1) ≤ w then Nat.log 2 m + 1
      else Nat.log 2 m := by
  obtain ⟨L, hL⟩ : ∃ L, Nat.log 2 m = L := ⟨_, rfl⟩
  have hmL : m < 2 ^ (L + 1) := hL ▸ Nat.lt_pow_succ_log_self (by norm_num) m
  have h2L : 2 ^ (L + 1) = 2 * 2 ^ L := by rw [Nat.pow_succ, Nat.mul_comm]
  rw [hL]
  split_ifs with h1 h2
  · refine Nat.log_eq_of_pow_le_of_lt_pow (Nat.le_add_left _ _) ?_
    have := Nat.pow_le_pow_right (n := 2) (by norm_num) (Nat.succ_le_succ h1)
    rw [Nat.pow_succ 2 (w + 1)]
    omega
  · have hd := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (2 ^ (L + 1) - m - 1)
    have hdw := Nat.pow_le_pow_right (n := 2) (by norm_num) (Nat.succ_le_succ h2)
    have hwL := Nat.pow_le_pow_right (n := 2) (by norm_num) (Nat.succ_le_of_lt (not_le.mp h1))
    refine Nat.log_eq_of_pow_le_of_lt_pow (by omega) ?_
    rw [Nat.pow_succ 2 (L + 1)]
    omega
  · have hm0 : m ≠ 0 := by
      rintro rfl
      simp only [Nat.log_zero_right] at hL
      omega
    have hd0 : 2 ^ (L + 1) - m - 1 ≠ 0 := by
      intro h
      simp only [h, Nat.log_zero_right] at h2
      omega
    have hd := Nat.pow_log_le_self 2 hd0
    have hdw := Nat.pow_le_pow_right (n := 2) (by norm_num) (not_le.mp h2)
    exact Nat.log_eq_of_pow_le_of_lt_pow (hL ▸ Nat.pow_log_le_self 2 hm0 |>.trans
      (Nat.le_add_right _ _)) (by omega)

/-- `busWidth r w pc t` is polynomial-time on binary naturals, with the result in binary. The
proof never computes `2 ^ (w + 1)`, which is exponential in the length of `w`. -/
@[fun_prop]
theorem busWidth_binary_polyTime {γ : Type} {encIn : γ ↪ List Bool} {r w pc t : γ → ℕ}
    (hr : ComputableInPolyTime r encIn encNat) (hw : ComputableInPolyTime w encIn encNat)
    (hpc : ComputableInPolyTime pc encIn encNat) (ht : ComputableInPolyTime t encIn encNat) :
    ComputableInPolyTime (fun x => busWidth (r x) (w x) (pc x) (t x)) encIn encNat := by
  have h (r w pc t : ℕ) :
      busWidth r w pc t = Nat.log 2 ((16 + r + 1 + pc + t) + 2 ^ (w + 1)) + 1 := by
    rw [busWidth, Nat.log2_eq_log_two]
    congr 2
    omega
  simp only [h, log_add_two_pow]
  have hm : ComputableInPolyTime (fun x => 16 + r x + 1 + pc x + t x) encIn encNat := by
    fun_prop
  have hL := binary_log_two.comp hm
  have hd := binary_log_two.comp
    (binary_sub' (binary_sub' (binary_two_pow.comp (unary_add' hL (const 1))) hm) (const 1))
  have hLB := unary_to_binary.comp hL
  have hdB := unary_to_binary.comp hd
  polytime

end Cslib.WordRAM.RegisterTrace.Compiler.RowAdjacency

namespace Cslib.WordRAM.RegisterTrace.Compiler.EventOutput

/-- The event stride `outputWidth` is polynomial-time on binary naturals. -/
@[fun_prop]
theorem outputWidth_polyTime {γ : Type} {encIn : γ ↪ List Bool} {w : γ → ℕ}
    (hw : ComputableInPolyTime w encIn encNat) :
    ComputableInPolyTime (fun x => outputWidth (w x)) encIn encNat := by
  unfold outputWidth probeWidth
  fun_prop

end Cslib.WordRAM.RegisterTrace.Compiler.EventOutput

namespace Cslib.WordRAM.RegisterTrace.Jobs.Writer.StreamPipeline

/-- The stream bit count `bitCount` is polynomial-time on binary naturals. -/
@[fun_prop]
theorem bitCount_polyTime {γ : Type} {encIn : γ ↪ List Bool} {w n t : γ → ℕ}
    (hw : ComputableInPolyTime w encIn encNat) (hn : ComputableInPolyTime n encIn encNat)
    (ht : ComputableInPolyTime t encIn encNat) :
    ComputableInPolyTime (fun x => bitCount (w x) (n x) (t x)) encIn encNat := by
  unfold bitCount processorCount
  fun_prop

end Cslib.WordRAM.RegisterTrace.Jobs.Writer.StreamPipeline

namespace Cslib.WordRAM.RegisterTrace.Compiler.PublicCount

/-- The writer's tick count `writerTicks` is polynomial-time on binary naturals. -/
@[fun_prop]
theorem writerTicks_polyTime {γ : Type} {encIn : γ ↪ List Bool} {w n t : γ → ℕ}
    (hw : ComputableInPolyTime w encIn encNat) (hn : ComputableInPolyTime n encIn encNat)
    (ht : ComputableInPolyTime t encIn encNat) :
    ComputableInPolyTime (fun x => writerTicks (w x) (n x) (t x)) encIn encNat := by
  unfold writerTicks
  fun_prop

/-- The writer's tape base `writerBase` is polynomial-time on binary naturals. -/
@[fun_prop]
theorem writerBase_polyTime {γ : Type} {encIn : γ ↪ List Bool} {r w t : γ → ℕ}
    (hr : ComputableInPolyTime r encIn encNat) (hw : ComputableInPolyTime w encIn encNat)
    (ht : ComputableInPolyTime t encIn encNat) :
    ComputableInPolyTime (fun x => writerBase (r x) (w x) (t x)) encIn encNat := by
  unfold writerBase writerInput commandSource
  fun_prop

end Cslib.WordRAM.RegisterTrace.Compiler.PublicCount

namespace Cslib.WordRAM.Probe.NativeTraceCheck

open RegisterTrace RegisterTrace.Jobs RegisterTrace.Jobs.Writer
open RegisterTrace.Compiler.VerifierDiagram RegisterTrace.Compiler.PublicCount
open RegisterTrace.Compiler.RowAdjacency RegisterTrace.Compiler.PublicBuses
open RegisterTrace.Compiler.PublicClock RegisterTrace.Compiler.OutputBuses
open RegisterTrace.Compiler.EventOutput

/-! ### The start row of the writer's clock -/

/-- The `42` observed words `[status, pc, reg 0, ..., reg 39]` of the writer's initial
registers `writerInitial r W n t` (`writerStartRow_getD`). -/
private def writerStartRow (r W n t : ℕ) : List ℕ :=
  let src := commandSource r W t 0
  let inp := writerInput r W t
  let base := writerBase r W t
  let hw := headerWidth n
  let sq := n.sqrt
  let q := n / 8
  [0, 0,
   src, inp, t, outputWidth W, 0, 1, 0, 0, 0, 0, 0, 0,
   base, base + q, q, 1 + hw + sq, hw, 0, 0, 0, 0, 1, 0, 0,
   0, 0, sq, 0, 0, 2, 3,
   inp, t, 1, 0,
   base, StreamPipeline.bitCount W n t, 1, 0, 0]

private theorem writerStartRow_getD (r W n t : ℕ) (c : Fin 42) :
    (writerStartRow r W n t).getD c.val 0 =
      (columnAt c).observe (some (.next (writerInitial r W n t))) := by
  rcases c with ⟨c, hc⟩
  interval_cases c <;> rfl

@[local fun_prop]
private theorem writerStartRow_polyTime (r : ℕ) {γ : Type} {encIn : γ ↪ List Bool}
    {W n t : γ → ℕ} (hW : ComputableInPolyTime W encIn encNat)
    (hn : ComputableInPolyTime n encIn encNat) (ht : ComputableInPolyTime t encIn encNat) :
    ComputableInPolyTime (fun x => writerStartRow r (W x) (n x) (t x))
      encIn (encList encNat) := by
  unfold writerStartRow writerInput commandSource
  repeat' apply cons'
  all_goals first | exact const _ | fun_prop

/-! ### The pins -/

/-- The input pin `clockInputPins S T (initialRow k s)` of one clock at index `i`, read from the
observed words `startRow` of `s`. -/
private def clockInputPin (r k T : ℕ) (startRow : List ℕ) (i : ℕ) : Option Bool :=
  let rowW := (r + 2) * k
  if i < rowW then
    some ((startRow.getD (i / k) 0).testBit (i % k))
  else if i < (T + 1) * rowW then
    let off := i - rowW
    if off / rowW + 1 = T ∧ off % rowW / k < 2 then some (decide (off % rowW % k = 0)) else none
  else none

private theorem clockInputPin_eq {r k S T : ℕ} (s : Registers r)
    (startRow : List ℕ) (hstart : ∀ c : Fin (r + 2),
      startRow.getD c.val 0 = (columnAt c).observe (some (.next s)))
    (i : Fin (clockWidth (rowWidth r k) S T)) :
    clockInputPin r k T startRow i.val = clockInputPins S T (initialRow k s) i := by
  let rowW := (r + 2) * k
  have hrowW : rowWidth r k = rowW := rfl
  unfold clockInputPin clockInputPins
  refine Fin.addCases (fun i1 => ?_) (fun i2 => ?_) i
  · refine Fin.addCases (fun i0 => ?_) (fun i1 => ?_) i1
    · simp only [Fin.append_left, Fin.val_castAdd, i0.isLt, ↓reduceIte, packedRow,
        BitString.blocksEquiv_symm_apply, BitString.equivFin_symm_apply]
      let c := (finProdFinEquiv.symm i0).1
      let b := (finProdFinEquiv.symm i0).2
      change some ((startRow.getD c.val 0).testBit b.val) =
        some (((initialRow k s) (columnAt c)).val.testBit b.val)
      rw [hstart c]
      simp [initialRow_val, Nat.testBit_mod_two_pow, b.isLt]
    · have hi1Lt : i1.val < T * rowW := i1.isLt
      simp only [Fin.append_left, Fin.append_right, Fin.val_castAdd, Fin.val_natAdd, hrowW]
      rw [ite_eq_right (by omega), ite_eq_left (by rw [Nat.add_mul, Nat.one_mul]; omega),
        Nat.add_sub_cancel_left, haltRowPins_apply]
  · simp only [Fin.append_right, Fin.val_natAdd, hrowW,
      show rowW + T * rowW + i2.val = (T + 1) * rowW + i2.val by ring]
    rw [ite_eq_right (by rw [Nat.add_mul, Nat.one_mul]; omega),
      ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right _ _))]

/-- Closed form of the input pins of `augmentedExteriorSpec w n t s`, from the word size `W`, the
input width `n`, the tick count `t`, the program counter `pc` and the list `origStartRow` of
observed words of the main clock's initial registers. By `augmentedInputPin_eq`, for
`W = w + 1`, `pc = s.pc` and `origStartRow` holding the observed words of `s` in its first
`r + 2` entries, its value at an input index `i` is the pin at `i`. -/
def augmentedInputPin (r W n t pc : ℕ) (origStartRow : List ℕ) (i : ℕ) : Option Bool :=
  let k1 := busWidth r W pc t
  let u := writerTicks W n t
  let k2 := busWidth 40 W 0 u
  let w1 := clockWidth (rowWidth r k1) (W + 1) t
  let w2 := clockWidth (rowWidth 40 k2) (W + 1) u
  if i < w1 then clockInputPin r k1 t origStartRow i
  else if i < w1 + w2 then clockInputPin 40 k2 u (writerStartRow r W n t) (i - w1)
  else none

/-- If `origStartRow.getD c 0` is the observed word of column `columnAt c` of `s` for every
`c : Fin (r + 2)`, then `augmentedInputPin r (w + 1) n t s.pc origStartRow` is the input pin of
`augmentedExteriorSpec w n t s` at every input index. -/
theorem augmentedInputPin_eq {r : ℕ} (w n t : ℕ) (s : Registers r)
    (origStartRow : List ℕ) (hstart : ∀ c : Fin (r + 2),
      origStartRow.getD c.val 0 = (columnAt c).observe (some (.next s)))
    (i : Fin (augmentedInputWidth r (w + 1) n t s.pc)) :
    augmentedInputPin r (w + 1) n t s.pc origStartRow i.val =
      (augmentedExteriorSpec w n t s).input i := by
  revert i
  unfold augmentedInputWidth augmentedInputPin augmentedExteriorSpec
  dsimp only
  intro i
  refine Fin.addCases (fun i1 => ?_) (fun i0 => ?_) i
  · refine Fin.addCases (fun i0 => ?_) (fun i0 => ?_) i1
    · simp only [Fin.append_left, Fin.val_castAdd, i0.isLt, ↓reduceIte]
      exact clockInputPin_eq s origStartRow hstart i0
    · simp only [Fin.append_left, Fin.append_right, Fin.val_castAdd, Fin.val_natAdd]
      rw [ite_eq_right (by omega), ite_eq_left (Nat.add_lt_add_left i0.isLt _),
        Nat.add_sub_cancel_left]
      exact clockInputPin_eq (writerInitial r (w + 1) n t)
        (writerStartRow r (w + 1) n t) (writerStartRow_getD r (w + 1) n t) i0
  · simp only [Fin.append_right, Fin.val_natAdd]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]

/-- Closed form of the output pins of `augmentedExteriorSpec w n t s`, from the word size `W`, the
input width `n` and the tick count `t`. By `augmentedOutputPin_eq`, for `W = w + 1` its value at
an output index `j` is the pin at `j`. -/
def augmentedOutputPin (r W n t j : ℕ) : Option Bool :=
  let o1 := t * ((r + 2) * 1)
  let f1 := t * outputWidth W
  let u := writerTicks W n t
  let o2 := u * ((40 + 2) * 1)
  let f2 := u * outputWidth W
  let b := StreamPipeline.bitCount W n t
  if j < o1 then some true
  else if j < o1 + f1 then none
  else if j < o1 + f1 + 1 then some true
  else if j < (o1 + f1 + 1) + o2 then some true
  else if j < (o1 + f1 + 1) + (o2 + f2) then none
  else if j < ((o1 + f1 + 1) + (o2 + f2)) + b then some false
  else some true

/-- `augmentedOutputPin r (w + 1) n t` is the output pin of `augmentedExteriorSpec w n t s` at
every output index, for all registers `s`. -/
theorem augmentedOutputPin_eq {r : ℕ} (w n t : ℕ) (s : Registers r)
    (j : Fin ((((t * ((r + 2) * 1) + t * outputWidth (w + 1) + 1) +
      (writerTicks (w + 1) n t * ((40 + 2) * 1) +
        writerTicks (w + 1) n t * outputWidth (w + 1))) +
      StreamPipeline.bitCount (w + 1) n t) + 1)) :
    augmentedOutputPin r (w + 1) n t j.val = (augmentedExteriorSpec w n t s).output j := by
  unfold augmentedOutputPin augmentedExteriorSpec
  dsimp only
  induction j using Fin.addCases
  case' left i => induction i using Fin.addCases
  case' left.left i => induction i using Fin.addCases
  case' left.left.left i => induction i using Fin.addCases
  case' left.left.left.left i => induction i using Fin.addCases
  case' left.left.right i => induction i using Fin.addCases
  all_goals
    rename_i pos
    have := pos.isLt
    simp only [Fin.append_left, Fin.append_right, Fin.val_castAdd, Fin.val_natAdd]
    split_ifs <;> first | rfl | omega

/-! ### Polynomial time -/

attribute [local fun_prop] binary_mod'

@[local fun_prop]
private theorem clockInputPin_polyTime (r : ℕ) {γ : Type} {encIn : γ ↪ List Bool}
    {k T i : γ → ℕ} {startRow : γ → List ℕ} (hk : ComputableInPolyTime k encIn encNat)
    (hT : ComputableInPolyTime T encIn encNat)
    (hstart : ComputableInPolyTime startRow encIn (encList encNat))
    (hi : ComputableInPolyTime i encIn encNat) :
    ComputableInPolyTime (fun x => clockInputPin r (k x) (T x) (startRow x) (i x))
      encIn (encOption encBool) := by
  have hbit := binary_testBit_binary
    (listGetD_binary (encA := encNat) (encL := encList encNat) 0 hstart (binary_div' hi hk))
    (binary_mod' hi hk)
  have hlast : ComputableInPolyTime (fun x =>
      decide ((i x - (r + 2) * k x) / ((r + 2) * k x) + 1 = T x ∧
        (i x - (r + 2) * k x) % ((r + 2) * k x) / k x < 2)) encIn encBool :=
    decide_and (decide_eq' (by fun_prop) hT) (binary_lt' (by fun_prop) (const 2))
  polytime [clockInputPin]

/-- `augmentedInputPin r W n t pc origStartRow i` is polynomial-time, with `W`, `n`, `t`, `pc` and
`i` in binary, and `origStartRow` a list of binary naturals. -/
theorem augmentedInputPin_polyTime (r : ℕ) {γ : Type} {encIn : γ ↪ List Bool}
    {W n t pc i : γ → ℕ} {origStartRow : γ → List ℕ}
    (hW : ComputableInPolyTime W encIn encNat) (hn : ComputableInPolyTime n encIn encNat)
    (ht : ComputableInPolyTime t encIn encNat) (hpc : ComputableInPolyTime pc encIn encNat)
    (hstart : ComputableInPolyTime origStartRow encIn (encList encNat))
    (hi : ComputableInPolyTime i encIn encNat) :
    ComputableInPolyTime
      (fun x => augmentedInputPin r (W x) (n x) (t x) (pc x) (origStartRow x) (i x))
      encIn (encOption encBool) := by
  dsimp only [augmentedInputPin, clockWidth, rowWidth]
  fun_prop

/-- `augmentedOutputPin r W n t j` is polynomial-time, with `W`, `n`, `t` and `j` in binary. -/
theorem augmentedOutputPin_polyTime (r : ℕ) {γ : Type} {encIn : γ ↪ List Bool}
    {W n t j : γ → ℕ} (hW : ComputableInPolyTime W encIn encNat)
    (hn : ComputableInPolyTime n encIn encNat) (ht : ComputableInPolyTime t encIn encNat)
    (hj : ComputableInPolyTime j encIn encNat) :
    ComputableInPolyTime (fun x => augmentedOutputPin r (W x) (n x) (t x) (j x))
      encIn (encOption encBool) := by
  polytime [augmentedOutputPin]

/-! ### Free-site counts and positions in polynomial time -/

/-- `augmentedFreeInputCount r W n t pc` is polynomial-time, with `W`, `n`, `t` and `pc` in
binary. -/
theorem augmentedFreeInputCount_polyTime (r : ℕ) {γ : Type} {encIn : γ ↪ List Bool}
    {W n t pc : γ → ℕ} (hW : ComputableInPolyTime W encIn encNat)
    (hn : ComputableInPolyTime n encIn encNat) (ht : ComputableInPolyTime t encIn encNat)
    (hpc : ComputableInPolyTime pc encIn encNat) :
    ComputableInPolyTime (fun x => augmentedFreeInputCount r (W x) (n x) (t x) (pc x))
      encIn encNat := by
  polytime [augmentedFreeInputCount, clockFreeInputCount]

/-- `augmentedFreeInputAt r W n t pc idx` is polynomial-time, with `W`, `n`, `t`, `pc` and `idx`
in binary. -/
theorem augmentedFreeInputAt_polyTime (r : ℕ) {γ : Type} {encIn : γ ↪ List Bool}
    {W n t pc idx : γ → ℕ} (hW : ComputableInPolyTime W encIn encNat)
    (hn : ComputableInPolyTime n encIn encNat) (ht : ComputableInPolyTime t encIn encNat)
    (hpc : ComputableInPolyTime pc encIn encNat) (hidx : ComputableInPolyTime idx encIn encNat) :
    ComputableInPolyTime (fun x => augmentedFreeInputAt r (W x) (n x) (t x) (pc x) (idx x))
      encIn encNat := by
  simp only [augmentedFreeInputAt, clockFreeInputCount, clockFreeInputAt, clockWidth, rowWidth]
  fun_prop

/-- `augmentedFreeOutputAt r W n t idx` is polynomial-time, with `W`, `n`, `t` and `idx` in
binary. -/
theorem augmentedFreeOutputAt_polyTime (r : ℕ) {γ : Type} {encIn : γ ↪ List Bool}
    {W n t idx : γ → ℕ} (hW : ComputableInPolyTime W encIn encNat)
    (hn : ComputableInPolyTime n encIn encNat) (ht : ComputableInPolyTime t encIn encNat)
    (hidx : ComputableInPolyTime idx encIn encNat) :
    ComputableInPolyTime (fun x => augmentedFreeOutputAt r (W x) (n x) (t x) (idx x))
      encIn encNat := by
  polytime [augmentedFreeOutputAt]

/-- `augmentedInputWidth r W n t pc` is polynomial-time, with `W`, `n`, `t` and `pc` in
binary. -/
theorem augmentedInputWidth_polyTime (r : ℕ) {γ : Type} {encIn : γ ↪ List Bool}
    {W n t pc : γ → ℕ} (hW : ComputableInPolyTime W encIn encNat)
    (hn : ComputableInPolyTime n encIn encNat) (ht : ComputableInPolyTime t encIn encNat)
    (hpc : ComputableInPolyTime pc encIn encNat) :
    ComputableInPolyTime (fun x => augmentedInputWidth r (W x) (n x) (t x) (pc x))
      encIn encNat := by
  polytime [augmentedInputWidth]

/-- `augmentedFreeSiteCount r W n t pc Csize` is polynomial-time, with `W`, `n`, `t`, `pc` and
`Csize` in binary. -/
theorem augmentedFreeSiteCount_polyTime (r : ℕ) {γ : Type} {encIn : γ ↪ List Bool}
    {W n t pc Csize : γ → ℕ} (hW : ComputableInPolyTime W encIn encNat)
    (hn : ComputableInPolyTime n encIn encNat) (ht : ComputableInPolyTime t encIn encNat)
    (hpc : ComputableInPolyTime pc encIn encNat) (hC : ComputableInPolyTime Csize encIn encNat) :
    ComputableInPolyTime
      (fun x => augmentedFreeSiteCount r (W x) (n x) (t x) (pc x) (Csize x)) encIn encNat := by
  polytime [augmentedFreeSiteCount, augmentedFreeOutputCount, augmentedInputWidth,
    augmentedFreeInputCount, clockFreeInputCount]

end Cslib.WordRAM.Probe.NativeTraceCheck
