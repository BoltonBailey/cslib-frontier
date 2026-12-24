/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.AugmentedPublicGraph
public import CslibFrontier.Computability.WordRAM.Trace.VerifierExteriorSpec

/-!
# The free exterior sites of the augmented public graph

The augmented public graph runs the public clock next to the writer's clock. A verifier diagram
for it pins some boundary cells and guesses one bit at each remaining exterior site. This file
fixes the pins and numbers the free sites explicitly.

Each clock's input holds a public start row, the guessed rows and the slot bits. The start row
and the status and value words of the last guessed row are pinned; every other row bit and every
slot bit is free, and so are the stream bits. On the output side only the event blocks are free.
The free inputs of one clock therefore form two intervals, and the free sites of the augmented
graph are a concatenation of intervals. `augmentedSiteEquiv` lists them in that order, so each
site has a closed-form position, unlike under a `Fintype.equivFin` ordering.

## Main definitions

* `haltRowPins`, `clockInputPins`: the input pins of one clock.
* `augmentedExteriorSpec`: the pins of `augmentedGraphCircuit`.
* `augmentedFreeInputEquiv`, `augmentedFreeOutputEquiv`: the free inputs and outputs, numbered
  in order, with closed-form positions `augmentedFreeInputAt` and `augmentedFreeOutputAt`.
* `augmentedSiteEquiv`: all exterior sites, numbered in order.

## Main results

* `augmentedExteriorSpec_output_not_stream`: no stream output is free.
* `haltRowPins_apply`: the halt pins in closed form.
* `haltRowPins_iff`: for a positive word width and at least one row, the halt pins of the last
  row hold exactly when that row decodes to a halt with value one.
* `augmentedFreeInputEquiv_val`, `augmentedFreeOutputEquiv_val`: the position of each free input
  and free output.
* `augmentedSiteEquiv_apply_of_lt`, `augmentedSiteEquiv_apply_of_le_of_lt`,
  `augmentedSiteEquiv_apply_of_le`: `augmentedSiteEquiv` sends the first indices to the terminal
  ports, the next ones to the free inputs and the rest to the free outputs, in order.
-/

public section

namespace Cslib.WordRAM.Probe.NativeTraceCheck

open RegisterTrace
open RegisterTrace.Compiler.VerifierDiagram RegisterTrace.Compiler.PublicCount
open RegisterTrace.Compiler.RowAdjacency RegisterTrace.Compiler.PublicBuses
open RegisterTrace.Compiler.PublicClock RegisterTrace.Compiler.OutputBuses
open RegisterTrace.Compiler.EventOutput RegisterTrace.Compiler.PublicWiring
open RegisterTrace.Jobs.Writer

/-! ### The pins of the augmented public graph -/

/-- Pins of `t` flattened rows of `r + 2` words of `k` bits: the status and value words of the
last row read `1`, and every other bit is free. -/
@[expose] def haltRowPins (r k t : ℕ) : Fin (t * rowWidth r k) → Option Bool :=
  BitString.blocksEquiv.symm fun j => BitString.blocksEquiv.symm fun c b =>
    if j.val + 1 = t ∧ c.val < 2 then some ((BitString.equivFin k).symm 1 b) else none

/-- Pins of one clock's input `graphInput`: the public start row is pinned, the guessed rows
carry the halt pins of their last row, and the slot bits are free. -/
@[expose] def clockInputPins {r k : ℕ} (S t : ℕ) (start : Row r k) :
    Fin (clockWidth (rowWidth r k) S t) → Option Bool :=
  Fin.append (Fin.append (fun i => some (packedRow start i)) (haltRowPins r k t)) fun _ => none

/-- The pins of the augmented public graph `augmentedGraphCircuit`.

* Inputs: both public start rows and the halt words of both clocks' last rows are pinned; the
  remaining row bits, the slot bits and the stream bits are free.
* Outputs: the check bits and final verdict of the main clock, the check bits of the auxiliary
  clock and the overall verdict are pinned to `true`. The event blocks are free. The stream
  outputs are pinned to `false`; they are linked, so this pin never reaches a word. -/
@[expose] def augmentedExteriorSpec {r : ℕ} (w n t : ℕ) (s : Registers r) :
    ExteriorSpec
      ((clockWidth (rowWidth r (busWidth r (w + 1) s.pc t)) ((w + 1) + 1) t +
        clockWidth (rowWidth 40 (busWidth 40 (w + 1) 0 (writerTicks (w + 1) n t))) ((w + 1) + 1)
          (writerTicks (w + 1) n t)) + StreamPipeline.bitCount (w + 1) n t)
      (((t * ((r + 2) * 1) + t * outputWidth (w + 1) + 1) +
        (writerTicks (w + 1) n t * ((40 + 2) * 1) +
          writerTicks (w + 1) n t * outputWidth (w + 1))) +
        StreamPipeline.bitCount (w + 1) n t + 1) where
  input := Fin.append (Fin.append
      (clockInputPins ((w + 1) + 1) t (initialRow (busWidth r (w + 1) s.pc t) s))
      (clockInputPins ((w + 1) + 1) (writerTicks (w + 1) n t)
        (initialRow (busWidth 40 (w + 1) 0 (writerTicks (w + 1) n t))
          (writerInitial r (w + 1) n t))))
    fun _ => none
  output := Fin.append (Fin.append (Fin.append
      (Fin.append (Fin.append (fun _ => some true) fun _ => none) fun _ => some true)
      (Fin.append (fun _ => some true) fun _ => none))
    fun _ => some false) fun _ => some true

/-- The augmented spec leaves no stream output free. -/
theorem augmentedExteriorSpec_output_not_stream {r : ℕ} (w n t : ℕ) (s : Registers r) (j)
    (hj : (augmentedExteriorSpec w n t s).output j = none) :
    j ∉ Set.range (augmentedReadOutputIndex r (w + 1) n t) := by
  rintro ⟨i, rfl⟩
  unfold augmentedExteriorSpec augmentedReadOutputIndex Fin.castSucc at hj
  dsimp only at hj
  rw [Fin.append_left, Fin.append_right] at hj
  exact Option.some_ne_none _ hj

/-! ### The free inputs of one clock -/

/-- Number of free input bits of one clock with `r` registers, bus width `k`, slot width `S`
and `t` ticks, for `1 ≤ t`. -/
@[expose] def clockFreeInputCount (r k S t : ℕ) : ℕ :=
  (t - 1) * ((r + 2) * k) + (r * k + t * S)

/-- The position of the `idx`-th free input bit of one clock, for `1 ≤ t`. -/
@[expose] def clockFreeInputAt (r k t idx : ℕ) : ℕ :=
  let rowW := (r + 2) * k
  if idx < (t - 1) * rowW then rowW + idx
  else t * rowW + 2 * k + (idx - (t - 1) * rowW)

/-- The inverse of `clockFreeInputAt` on free positions. -/
private def clockFreeInputRank (r k t i : ℕ) : ℕ :=
  let rowW := (r + 2) * k
  if i < t * rowW then i - rowW
  else (t - 1) * rowW + (i - (t * rowW + 2 * k))

/-- `haltRowPins` in closed form: bit `i` is pinned exactly when it lies in the status or value
word of the last row, and it is pinned to the corresponding bit of `1`. -/
theorem haltRowPins_apply {r k t : ℕ} (i : Fin (t * rowWidth r k)) :
    haltRowPins r k t i =
      if i.val / ((r + 2) * k) + 1 = t ∧ i.val % ((r + 2) * k) / k < 2 then
        some (decide (i.val % ((r + 2) * k) % k = 0)) else none := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact absurd i.isLt (by simp)
  rw [haltRowPins, BitString.blocksEquiv_symm_apply, BitString.blocksEquiv_symm_apply,
    BitString.equivFin_symm_apply,
    show (1 : Fin (2 ^ k)).val = 1 from
      Nat.mod_eq_of_lt ((by decide : 1 < 2 ^ 1).trans_le (Nat.pow_le_pow_right (by decide) hk))]
  have one (v : ℕ) : Nat.testBit 1 v = decide (v = 0) := by
    cases v with
    | zero => simp
    | succ _ => simp [Nat.testBit_succ]
  rw [one]
  rfl

/-- A row decodes to a halt with value one exactly when its status and value words are one. -/
private theorem readRow_eq_halt_one {r k : ℕ} (y : Row r k) :
    readRow y = some (.halt 1) ↔ (y .status).val = 1 ∧ (y .value).val = 1 := by
  unfold readRow
  split <;> simp_all

/-- For `0 < k` and `0 < t`, a flattened sequence of `t` guessed rows agrees with the halt pins
exactly when its last row decodes to a halt with value one. -/
theorem haltRowPins_iff {r k t : ℕ} (hk : 0 < k) (ht : 0 < t) (start : Row r k)
    (y : BitString (t * ((r + 2) * k))) :
    (∀ i, (haltRowPins r k t i).getD (y i) = y i) ↔
      readRow (terminalRow start (rowBits r k t y)) = some (.halt 1) := by
  obtain ⟨t, rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
  rw [show terminalRow start _ = _ from Fin.cons_last _ _, readRow_eq_halt_one]
  let row := rowBits r k (t + 1) y (Fin.last t)
  have hrow (c : Fin (r + 2)) : BitString.block (BitString.block y (Fin.last t)) c =
      (BitString.equivFin k).symm (row (columnAt c)) := by
    rw [← block_packedRow, ← block_rowBits_symm, Equiv.symm_apply_apply]
  have hval (a : Fin (2 ^ k)) : a.val = 1 ↔ (BitString.equivFin k).symm a =
      (BitString.equivFin k).symm 1 := by
    rw [(BitString.equivFin k).symm.injective.eq_iff, Fin.ext_iff,
      show ((1 : Fin (2 ^ k)) : ℕ) = 1 from Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega))]
  change (∀ i, _) ↔ (row (columnAt 0)).val = 1 ∧ (row (columnAt 1)).val = 1
  rw [hval, hval, ← hrow 0, ← hrow 1, ← finProdFinEquiv.forall_congr_right]
  simp only [Prod.forall, ← finProdFinEquiv.forall_congr_right, haltRowPins,
    BitString.blocksEquiv_symm_apply, Equiv.symm_apply_apply]
  refine ⟨fun h => ⟨funext fun b => by simpa using (h (Fin.last t) 0 b).symm,
      funext fun b => by simpa using (h (Fin.last t) 1 b).symm⟩,
    fun ⟨hs, hv⟩ j c b => ?_⟩
  split_ifs with hjc
  · obtain rfl : j = Fin.last t := Fin.ext (by simpa using hjc.1)
    rcases c with ⟨_ | _ | c, hc'⟩
    · exact (congrFun hs b).symm
    · exact (congrFun hv b).symm
    · exact absurd hjc.2 (by simp)
  · rfl

/-- The free inputs of one clock are the bits of the guessed rows other than the status and value
words of the last row, and the slot bits. -/
private theorem clockInputPins_eq_none_iff {r k S t : ℕ} (ht : 1 ≤ t) (start : Row r k)
    (i : Fin (clockWidth (rowWidth r k) S t)) :
    clockInputPins S t start i = none ↔
      ((r + 2) * k ≤ i.val ∧ i.val < t * ((r + 2) * k)) ∨ t * ((r + 2) * k) + 2 * k ≤ i.val := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine Fin.addCases (fun i1 => absurd i1.isLt (by simp)) (fun i2 => ?_) i
    rw [clockInputPins, Fin.append_right]
    simp
  let rowW := (r + 2) * k
  have hrowW : rowWidth r k = rowW := rfl
  have hrowLe : (r + 2) * k ≤ t * ((r + 2) * k) := Nat.le_mul_of_pos_left _ ht
  unfold clockInputPins
  refine Fin.addCases (fun i1 => ?_) (fun i2 => ?_) i
  · refine Fin.addCases (fun i0 => ?_) (fun i1 => ?_) i1
    · simp only [Fin.append_left, Fin.val_castAdd, Option.some_ne_none, false_iff]
      have : i0.val < rowW := i0.isLt
      omega
    · simp only [Fin.append_left, Fin.append_right, haltRowPins_apply, Fin.val_castAdd,
        Fin.val_natAdd, hrowW, Nat.div_lt_iff_lt_mul hk]
      have pos : 0 < rowW := Nat.mul_pos (by omega) hk
      have lt : i1.val / rowW < t := (Nat.div_lt_iff_lt_mul pos).mpr i1.isLt
      by_cases last : i1.val / rowW + 1 = t
      · rw [show rowW + i1.val = t * rowW + i1.val % rowW by
          nlinarith [Nat.div_add_mod i1.val rowW]]
        simp only [last, true_and]
        split <;> simp <;> omega
      · have : rowW + i1.val < t * rowW := by
          have : i1.val / rowW + 2 ≤ t := by omega
          nlinarith [Nat.div_add_mod i1.val rowW, Nat.mod_lt i1.val pos]
        simp only [last, false_and, ↓reduceIte, true_iff]
        omega
  · have h2 : 2 * k ≤ rowW := Nat.mul_le_mul_right k (by omega)
    simp only [Fin.append_right, Fin.val_natAdd, hrowW, true_iff]
    exact Or.inr (by omega)

/-- The free inputs of one clock, numbered in order. -/
private def clockFreeInputEquiv {r k S t : ℕ} (ht : 1 ≤ t) (start : Row r k) :
    Fin (clockFreeInputCount r k S t) ≃
      {i : Fin (clockWidth (rowWidth r k) S t) // clockInputPins S t start i = none} :=
  have hmul := (Nat.succ_mul (t - 1) ((r + 2) * k)).symm.trans
    (congrArg (· * ((r + 2) * k)) (Nat.sub_add_cancel ht))
  have h2k : 2 * k + r * k = (r + 2) * k := by ring
  { toFun := fun idx =>
      ⟨⟨clockFreeInputAt r k t idx.val, by
          have hidx : idx.val < (t - 1) * ((r + 2) * k) + (r * k + t * S) := idx.isLt
          change clockFreeInputAt r k t idx.val < (r + 2) * k + t * ((r + 2) * k) + t * S
          dsimp only [clockFreeInputAt]; split_ifs <;> omega⟩, by
        rw [clockInputPins_eq_none_iff ht start]
        dsimp only [clockFreeInputAt]; split_ifs <;> [left; right] <;> omega⟩
    invFun := fun x =>
      ⟨clockFreeInputRank r k t x.val.val, by
        have hx := (clockInputPins_eq_none_iff ht start x.val).mp x.property
        have hval : x.val.val < (r + 2) * k + t * ((r + 2) * k) + t * S := x.val.isLt
        dsimp only [clockFreeInputRank, clockFreeInputCount] at hx ⊢; split_ifs <;> omega⟩
    left_inv := fun idx => Fin.ext <| by
      dsimp only [clockFreeInputRank, clockFreeInputAt]; split_ifs <;> omega
    right_inv := fun x => Subtype.ext <| Fin.ext <| by
      have hx := (clockInputPins_eq_none_iff ht start x.val).mp x.property
      dsimp only [clockFreeInputRank, clockFreeInputAt] at hx ⊢; split_ifs <;> omega }

/-! ### The free sites of the augmented public graph -/

/-- Number of free input bits of `augmentedExteriorSpec`, for the word size `W = w + 1` and
`1 ≤ t`. -/
@[expose] def augmentedFreeInputCount (r W n t pc : ℕ) : ℕ :=
  let k1 := busWidth r W pc t
  let u := writerTicks W n t
  let k2 := busWidth 40 W 0 u
  clockFreeInputCount r k1 (W + 1) t +
    clockFreeInputCount 40 k2 (W + 1) u +
    StreamPipeline.bitCount W n t

/-- The position of the `idx`-th free input bit of `augmentedExteriorSpec`, for the word size
`W = w + 1` and `1 ≤ t`. -/
@[expose] def augmentedFreeInputAt (r W n t pc idx : ℕ) : ℕ :=
  let k1 := busWidth r W pc t
  let u := writerTicks W n t
  let k2 := busWidth 40 W 0 u
  let c1 := clockFreeInputCount r k1 (W + 1) t
  let c2 := clockFreeInputCount 40 k2 (W + 1) u
  let w1 := clockWidth (rowWidth r k1) (W + 1) t
  let w2 := clockWidth (rowWidth 40 k2) (W + 1) u
  if idx < c1 then clockFreeInputAt r k1 t idx
  else if idx < c1 + c2 then w1 + clockFreeInputAt 40 k2 u (idx - c1)
  else (w1 + w2) + (idx - (c1 + c2))

/-- Number of free output bits of `augmentedExteriorSpec`, for the word size `W = w + 1`. -/
@[expose] def augmentedFreeOutputCount (W n t : ℕ) : ℕ :=
  t * outputWidth W + writerTicks W n t * outputWidth W

/-- The position of the `idx`-th free output bit of `augmentedExteriorSpec`, for the word size
`W = w + 1`. -/
@[expose] def augmentedFreeOutputAt (r W n t idx : ℕ) : ℕ :=
  let o1 := t * ((r + 2) * 1)
  let f1 := t * outputWidth W
  let u := writerTicks W n t
  if idx < f1 then o1 + idx
  else (o1 + f1 + 1) + u * ((40 + 2) * 1) + (idx - f1)

/-- Number of inputs of `augmentedGraphCircuit`, for the word size `W = w + 1`. -/
@[expose] def augmentedInputWidth (r W n t pc : ℕ) : ℕ :=
  let k1 := busWidth r W pc t
  let u := writerTicks W n t
  let k2 := busWidth 40 W 0 u
  (clockWidth (rowWidth r k1) (W + 1) t + clockWidth (rowWidth 40 k2) (W + 1) u) +
    StreamPipeline.bitCount W n t

/-- Number of exterior sites of the augmented verifier diagram for a circuit with `Csize` gates,
for the word size `W = w + 1` and `1 ≤ t`: one terminal port per input and per gate, then the
free inputs and the free outputs. -/
@[expose] def augmentedFreeSiteCount (r W n t pc Csize : ℕ) : ℕ :=
  (augmentedInputWidth r W n t pc + Csize) + augmentedFreeInputCount r W n t pc +
    augmentedFreeOutputCount W n t

/-- The free outputs of `augmentedExteriorSpec` are the event blocks of both clocks. -/
private theorem augmentedExteriorSpec_output_eq_none_iff {r : ℕ} (w n t : ℕ) (s : Registers r)
    (y : Fin ((((t * ((r + 2) * 1) + t * outputWidth (w + 1) + 1) +
      (writerTicks (w + 1) n t * ((40 + 2) * 1) +
        writerTicks (w + 1) n t * outputWidth (w + 1))) +
      StreamPipeline.bitCount (w + 1) n t) + 1)) :
    let W := w + 1
    let o1 := t * ((r + 2) * 1)
    let f1 := t * outputWidth W
    let u := writerTicks W n t
    let o2 := u * ((40 + 2) * 1)
    let f2 := u * outputWidth W
    (augmentedExteriorSpec w n t s).output y = none ↔
      (o1 ≤ y.val ∧ y.val < o1 + f1) ∨
      ((o1 + f1 + 1) + o2 ≤ y.val ∧ y.val < (o1 + f1 + 1) + o2 + f2) := by
  unfold augmentedExteriorSpec
  dsimp only
  revert y
  simp only [Fin.forall_fin_add, Fin.append_left, Fin.append_right, Fin.val_castAdd,
    Fin.val_natAdd, Option.some_ne_none, false_iff, true_iff]
  repeat' apply And.intro
  all_goals intro i; omega

/-- The unpinned positions of `Fin.append f g` are those of `f` followed by those of `g`. -/
private def appendNoneEquiv {m m' : ℕ} (f : Fin m → Option Bool) (g : Fin m' → Option Bool) :
    {i : Fin m // f i = none} ⊕ {j : Fin m' // g j = none} ≃
      {k : Fin (m + m') // Fin.append f g k = none} :=
  (Equiv.subtypeSum (p := fun c => Sum.elim f g c = none)).symm.trans <|
    finSumFinEquiv.subtypeEquiv fun c => by rcases c with i | j <;> simp

/-- The free inputs of `augmentedExteriorSpec`, numbered in order: the free inputs of the main
clock, then those of the writer's clock, then the stream bits. -/
def augmentedFreeInputEquiv {r : ℕ} (w n t : ℕ) (s : Registers r) (ht : 1 ≤ t) :
    Fin (augmentedFreeInputCount r (w + 1) n t s.pc) ≃
      (augmentedExteriorSpec w n t s).FreeInput :=
  (finSumFinEquiv.symm.trans (Equiv.sumCongr (finSumFinEquiv.symm.trans
    ((Equiv.sumCongr
      (clockFreeInputEquiv (S := w + 1 + 1) ht (initialRow (busWidth r (w + 1) s.pc t) s))
      (clockFreeInputEquiv (S := w + 1 + 1) (t := writerTicks (w + 1) n t)
        (by unfold writerTicks; omega)
        (initialRow (busWidth 40 (w + 1) 0 (writerTicks (w + 1) n t))
          (writerInitial r (w + 1) n t)))).trans
      (appendNoneEquiv _ _)))
    (Equiv.subtypeUnivEquiv fun _ => rfl).symm)).trans
    ((appendNoneEquiv _ _).trans (Equiv.subtypeEquivRight fun _ => Iff.rfl))

/-- The position of each free input in `augmentedFreeInputEquiv`. -/
theorem augmentedFreeInputEquiv_val {r : ℕ} (w n t : ℕ) (s : Registers r) (ht : 1 ≤ t)
    (idx : Fin (augmentedFreeInputCount r (w + 1) n t s.pc)) :
    (augmentedFreeInputEquiv w n t s ht idx).val.val =
      augmentedFreeInputAt r (w + 1) n t s.pc idx.val := by
  let c1 := clockFreeInputCount r (busWidth r (w + 1) s.pc t) (w + 1 + 1) t
  let c2 := clockFreeInputCount 40 (busWidth 40 (w + 1) 0 (writerTicks (w + 1) n t))
    (w + 1 + 1) (writerTicks (w + 1) n t)
  let b := StreamPipeline.bitCount (w + 1) n t
  let e : Fin (c1 + c2 + b) ≃ (augmentedExteriorSpec w n t s).FreeInput :=
    augmentedFreeInputEquiv w n t s ht
  change (e idx).val.val = augmentedFreeInputAt r (w + 1) n t s.pc idx.val
  refine Fin.addCases (Fin.addCases (fun pos => ?_) (fun pos => ?_)) (fun pos => ?_)
    (idx : Fin (c1 + c2 + b))
  all_goals
    have := pos.isLt
    simp only [e, augmentedFreeInputEquiv, augmentedFreeInputAt, Equiv.trans_apply,
      Equiv.sumCongr_apply, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd,
      Sum.map_inl, Sum.map_inr, Fin.val_castAdd, Fin.val_natAdd]
    split_ifs <;> (try simp only [Nat.add_sub_cancel_left]) <;> first | rfl | omega

/-- The free outputs of `augmentedExteriorSpec`, numbered in order: the event blocks of the main
clock, then those of the writer's clock. -/
def augmentedFreeOutputEquiv {r : ℕ} (w n t : ℕ) (s : Registers r) :
    Fin (augmentedFreeOutputCount (w + 1) n t) ≃ (augmentedExteriorSpec w n t s).FreeOutput where
  toFun idx :=
    ⟨⟨augmentedFreeOutputAt r (w + 1) n t idx.val, by
        have : idx.val < t * outputWidth (w + 1) + writerTicks (w + 1) n t * outputWidth (w + 1) :=
          idx.isLt
        dsimp only [augmentedFreeOutputAt]; split_ifs <;> omega⟩,
      (augmentedExteriorSpec_output_eq_none_iff w n t s _).mpr <| by
        have : idx.val < t * outputWidth (w + 1) + writerTicks (w + 1) n t * outputWidth (w + 1) :=
          idx.isLt
        dsimp only [augmentedFreeOutputAt]; split_ifs <;> [left; right] <;> omega⟩
  invFun y :=
    ⟨if y.val.val < t * ((r + 2) * 1) + t * outputWidth (w + 1) then
        y.val.val - t * ((r + 2) * 1)
      else t * outputWidth (w + 1) + (y.val.val - ((t * ((r + 2) * 1) + t * outputWidth (w + 1) +
        1) + writerTicks (w + 1) n t * ((40 + 2) * 1))), by
      have h := (augmentedExteriorSpec_output_eq_none_iff w n t s y.val).mp y.property
      change _ < t * outputWidth (w + 1) + writerTicks (w + 1) n t * outputWidth (w + 1)
      split_ifs <;> omega⟩
  left_inv idx := Fin.ext <| by
    have : idx.val < t * outputWidth (w + 1) + writerTicks (w + 1) n t * outputWidth (w + 1) :=
      idx.isLt
    dsimp only [augmentedFreeOutputAt]; split_ifs <;> omega
  right_inv y := Subtype.ext <| Fin.ext <| by
    have h := (augmentedExteriorSpec_output_eq_none_iff w n t s y.val).mp y.property
    dsimp only [augmentedFreeOutputAt] at h ⊢; split_ifs <;> omega

/-- The position of each free output in `augmentedFreeOutputEquiv`. -/
theorem augmentedFreeOutputEquiv_val {r : ℕ} (w n t : ℕ) (s : Registers r)
    (idx : Fin (augmentedFreeOutputCount (w + 1) n t)) :
    (augmentedFreeOutputEquiv w n t s idx).val.val =
      augmentedFreeOutputAt r (w + 1) n t idx.val := by
  unfold augmentedFreeOutputEquiv
  rfl

/-- The exterior sites of the augmented verifier diagram for a circuit with `Csize` gates, numbered
in order: the terminal ports of the inputs and gates, then the free inputs as in
`augmentedFreeInputEquiv`, then the free outputs as in `augmentedFreeOutputEquiv`. -/
def augmentedSiteEquiv {r : ℕ} (w n t : ℕ) (s : Registers r) (Csize : ℕ)
    (ht : 1 ≤ t) :
    Fin (augmentedFreeSiteCount r (w + 1) n t s.pc Csize) ≃
      (augmentedExteriorSpec w n t s).Site (augmentedInputWidth r (w + 1) n t s.pc + Csize) :=
  (finSumFinEquiv.symm.trans (Equiv.sumCongr finSumFinEquiv.symm (Equiv.refl _))).trans
    ((Equiv.sumAssoc _ _ _).trans (Equiv.sumCongr (Equiv.refl _)
      (Equiv.sumCongr (augmentedFreeInputEquiv w n t s ht) (augmentedFreeOutputEquiv w n t s))))

section SiteEquiv

variable {r : ℕ} (w n t : ℕ) (s : Registers r) (Csize : ℕ) (ht : 1 ≤ t)
  (i : Fin (augmentedFreeSiteCount r (w + 1) n t s.pc Csize))

/-- `augmentedSiteEquiv` sends the first `augmentedInputWidth + Csize` indices to the terminal
ports, in order. -/
theorem augmentedSiteEquiv_apply_of_lt
    (hi : i.val < augmentedInputWidth r (w + 1) n t s.pc + Csize) :
    augmentedSiteEquiv w n t s Csize ht i = .inl ⟨i.val, hi⟩ := by
  let i' : Fin ((augmentedInputWidth r (w + 1) n t s.pc + Csize +
      augmentedFreeInputCount r (w + 1) n t s.pc) + augmentedFreeOutputCount (w + 1) n t) := i
  change (((finSumFinEquiv.symm i').map finSumFinEquiv.symm id |> Equiv.sumAssoc _ _ _).map id
    (Sum.map (augmentedFreeInputEquiv w n t s ht) (augmentedFreeOutputEquiv w n t s))) = _
  have h : i' = Fin.castAdd _ (Fin.castAdd _ ⟨i.val, hi⟩) := rfl
  rw [h, finSumFinEquiv_symm_apply_castAdd, Sum.map_inl, finSumFinEquiv_symm_apply_castAdd]
  rfl

/-- `augmentedSiteEquiv` sends the next `augmentedFreeInputCount` indices to the free inputs, in
the order of `augmentedFreeInputEquiv`. -/
theorem augmentedSiteEquiv_apply_of_le_of_lt
    (hi : augmentedInputWidth r (w + 1) n t s.pc + Csize ≤ i.val)
    (hi' : i.val < augmentedInputWidth r (w + 1) n t s.pc + Csize +
      augmentedFreeInputCount r (w + 1) n t s.pc) :
    augmentedSiteEquiv w n t s Csize ht i = .inr (.inl (augmentedFreeInputEquiv w n t s ht
      ⟨i.val - (augmentedInputWidth r (w + 1) n t s.pc + Csize), by omega⟩)) := by
  let i' : Fin ((augmentedInputWidth r (w + 1) n t s.pc + Csize +
      augmentedFreeInputCount r (w + 1) n t s.pc) + augmentedFreeOutputCount (w + 1) n t) := i
  change (((finSumFinEquiv.symm i').map finSumFinEquiv.symm id |> Equiv.sumAssoc _ _ _).map id
    (Sum.map (augmentedFreeInputEquiv w n t s ht) (augmentedFreeOutputEquiv w n t s))) = _
  have h : i' = Fin.castAdd _ (Fin.natAdd _ ⟨i.val - (augmentedInputWidth r (w + 1) n t s.pc +
      Csize), by omega⟩) :=
    Fin.ext (Nat.add_sub_of_le hi).symm
  rw [h, finSumFinEquiv_symm_apply_castAdd, Sum.map_inl, finSumFinEquiv_symm_apply_natAdd]
  rfl

/-- `augmentedSiteEquiv` sends the remaining indices to the free outputs, in the order of
`augmentedFreeOutputEquiv`. -/
theorem augmentedSiteEquiv_apply_of_le
    (hi : augmentedInputWidth r (w + 1) n t s.pc + Csize +
      augmentedFreeInputCount r (w + 1) n t s.pc ≤ i.val) :
    augmentedSiteEquiv w n t s Csize ht i = .inr (.inr (augmentedFreeOutputEquiv w n t s
      ⟨i.val - (augmentedInputWidth r (w + 1) n t s.pc + Csize +
        augmentedFreeInputCount r (w + 1) n t s.pc), Nat.sub_lt_left_of_lt_add hi i.isLt⟩)) := by
  let i' : Fin ((augmentedInputWidth r (w + 1) n t s.pc + Csize +
      augmentedFreeInputCount r (w + 1) n t s.pc) + augmentedFreeOutputCount (w + 1) n t) := i
  change (((finSumFinEquiv.symm i').map finSumFinEquiv.symm id |> Equiv.sumAssoc _ _ _).map id
    (Sum.map (augmentedFreeInputEquiv w n t s ht) (augmentedFreeOutputEquiv w n t s))) = _
  have h : i' = Fin.natAdd _ ⟨i.val - (augmentedInputWidth r (w + 1) n t s.pc + Csize +
      augmentedFreeInputCount r (w + 1) n t s.pc), Nat.sub_lt_left_of_lt_add hi i.isLt⟩ :=
    Fin.ext (Nat.add_sub_of_le hi).symm
  rw [h, finSumFinEquiv_symm_apply_natAdd]
  rfl

end SiteEquiv

end Cslib.WordRAM.Probe.NativeTraceCheck
