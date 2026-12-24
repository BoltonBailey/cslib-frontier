/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.BlockComputation.Encoding
public import CslibFrontier.Computability.Machines.Turing.MultiTape.BlockComputation.QueryReplayAccess
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatSize
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.List.OfFnPositions
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Pi
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.ListSlice
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import Mathlib.Data.List.Induction
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.FinIndex
import CslibFrontier.Tactic.Space

/-!
# Native decoding of runtime-width Boolean block labels

The decoder checks the positive width and exact word length before reading the existing explicit
layout. It reads only fixed control tags by a finite table. Every runtime residue is binary,
and work windows are decoded by streaming pairs of actual input bits. A malformed short word
never allocates cells according to an untrusted binary width.
-/

public section

namespace Turing.MultiTapePTM.BlockComputation.Encoding.NativeDecode

open Cslib Cslib.BitString MultiTapeTM MultiTapeTM.ComputableInSpaceWithOutput
open QueryReplay

variable {k s : ℕ} {Q : Type}

/-- Read a little-endian numeric field from an explicitly stored bit word. -/
@[expose] def readNat (word : List Bool) (offset count : ℕ) : ℕ :=
  ofBits ((word.drop offset).take count)

/-- Canonical replay codes distinguish blank, written zero and written one. -/
@[expose] def cellCode (first second : Bool) : ℕ :=
  if first then if second then 2 else 1 else 0

/-- Decode adjacent bit pairs, discarding an unmatched final bit. -/
@[expose] def cells : List Bool → List ℕ
  | first :: second :: rest => cellCode first second :: cells rest
  | _ => []

/-- Decode the fixed finite control rank, treating unused ranks as halted. -/
@[expose] def state (e : Q ≃ Fin s) (rank : ℕ) : Option Q :=
  if h : rank < s + 1 then (stateIndex e).symm ⟨rank, h⟩ else none

/-- First output-track bit in the full word, including the outer FAIL bit. -/
@[expose] def trackOffset (k s b : ℕ) : ℕ := 1 + (s + 1).size + (k + 1) * b.size

/-- Decode fields without a width-dependent runtime type. Window slices are bounded by actual
input storage, even when their declared binary width is malformed. -/
@[expose] noncomputable def payload (e : Q ≃ Fin s) (b : ℕ) (word : List Bool) : RawResult k Q :=
  (state e (readNat word 1 (s + 1).size),
    fun h => readNat word (1 + (s + 1).size + ((finSuccEquiv k).symm h).val * b.size)
      b.size % b,
    if word.getD (trackOffset k s b + 1) false then .other
    else if word.getD (trackOffset k s b) false then .accept else .empty,
    fun h => cells ((word.drop (trackOffset k s b + 2 + h.val * (6 * b))).take (6 * b)))

/-- Reject zero width, malformed word length and the existing outer FAIL tag. -/
@[expose] noncomputable def parse (e : Q ≃ Fin s) (p : ℕ × List Bool) : Option (RawResult k Q) :=
  if p.1 = 0 ∨ p.2.length ≠ width k s p.1 then none
  else if p.2.headD false then some (payload e p.1 p.2) else none

/-- Successful parsing exposes the exact input shape and the decoded payload. -/
theorem parse_eq_some_iff (e : Q ≃ Fin s) (b : ℕ) (word : List Bool) (raw : RawResult k Q) :
    parse e (b, word) = some raw ↔ b ≠ 0 ∧ word.length = width k s b ∧
      word.headD false = true ∧ raw = payload e b word := by
  simp only [parse]
  grind


/-- Native length measurement of an actual stored bit word. -/
theorem wordLength_inSpace : ComputableInSpaceWithOutput List.length encBits encNat
    (fun w => w.length) :=
  (of_inO ComputableInOWithOutput.lengthNat).weaken (.of_le_linear 1 1 fun _ => by omega)

private theorem wordTake_inSpace : ComputableInSpaceWithOutput
    (fun p : List Bool × ℕ => p.1.take p.2) (encProd encBits encNat) encBits
    (fun p => (encProd encBits encNat p).length) := by
  refine (budget_comp_linear bitsReverse (budget_comp_linear bitsDrop
    (f := fun p : List Bool × ℕ => (p.1.reverse, p.1.length - p.2)) (by space))).of_enc_eq
    fun p => by rw [← List.reverse_take, List.reverse_reverse]

/-- Slice a runtime bit word using binary offset and count, in linear encoded-input space. -/
theorem slice_inSpace : ComputableInSpaceWithOutput
    (fun p : List Bool × ℕ × ℕ => (p.1.drop p.2.1).take p.2.2)
    (encProd encBits (encProd encNat encNat)) encBits
    (fun p => (encProd encBits (encProd encNat encNat) p).length) :=
  budget_comp_linear wordTake_inSpace
    (budget_prod (budget_comp_linear bitsDrop
      (f := fun p : List Bool × ℕ × ℕ => (p.1, p.2.1)) (by space)) (by space))

/-- Numeric fields use the direct charged binary-word normalization machine. -/
theorem readNat_inSpace : ComputableInSpaceWithOutput
    (fun p : List Bool × ℕ × ℕ => readNat p.1 p.2.1 p.2.2)
    (encProd encBits (encProd encNat encNat)) encNat
    (fun p => (encProd encBits (encProd encNat encNat) p).length) :=
  budget_comp_linear (of_inO ComputableInOWithOutput.bitsToNat) slice_inSpace

private structure Scan where
  hasFirst : Bool
  firstBit : Bool
  acc : List ℕ

/-- Pending-bit flag, buffered first bit and reversed decoded cell codes, in that order; the first
two fields are framed. -/
private enc_structure encScan : Scan where
  hasFirst : encBool, firstBit : encBool, acc : (encList encNat)

private def scan (q : Scan) (bit : Bool) : Scan :=
  if q.hasFirst then ⟨false, false, cellCode q.firstBit bit :: q.acc⟩
  else ⟨true, bit, q.acc⟩

private theorem scan_inSpace : ComputableInSpaceWithOutput (fun p : Scan × Bool => scan p.1 p.2)
    (encProd encScan encBool) encScan (fun p => (encProd encScan encBool p).length) := by
  space [scan, cellCode]

private theorem scan_length (q : Scan) (bit : Bool) :
    (encList encNat (scan q bit).acc).length ≤ (encList encNat q.acc).length + 5 := by
  rcases q with ⟨a, b, acc⟩
  cases a <;> cases b <;> cases bit <;>
    simp [scan, cellCode, encList_cons, show Nat.bits 2 = [false, true] from rfl]

private theorem scan_fold_length (word : List Bool) (q : Scan) :
    (encList encNat (word.foldl scan q).acc).length ≤
      (encList encNat q.acc).length + 5 * word.length := by
  induction word generalizing q with
  | nil => simp
  | cons bit word ih =>
    have h := ih (scan q bit)
    have hstep := scan_length q bit
    enc_len [List.foldl_cons]

private theorem scan_fold_cells (word : List Bool) (acc : List ℕ) :
    (word.foldl scan ⟨false, false, acc⟩).acc = (cells word).reverse ++ acc := by
  induction word using List.twoStepInduction generalizing acc with
  | nil => rfl
  | singleton bit => rfl
  | cons_cons first second word ih _ =>
    change (word.foldl scan ⟨false, false, cellCode first second :: acc⟩).acc =
      (cellCode first second :: cells word).reverse ++ acc
    rw [ih]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

/-- Decode actual pairs of input bits in linear space, with at most one cell per two bits. -/
theorem cells_inSpace : ComputableInSpaceWithOutput cells encBits (encList encNat)
    (fun word => word.length) := by
  have hl : ComputableInSpaceWithOutput (fun word : List Bool => word) encBits encBits
      (fun word => word.length) := of_inO ComputableInDegree.id'.inO_one
  have hinit :
    ComputableInSpaceWithOutput (fun _ : List Bool => (⟨false, false, []⟩ : Scan)) encBits
      encScan (fun word => word.length) := budget_const _
  have hstate (word : List Bool) (i : ℕ) (hi : i ≤ word.length) :
      (encScan ((word.take i).foldl scan ⟨false, false, []⟩)).length ≤ 6 + 5 * word.length := by
    have h := scan_fold_length (word.take i) ⟨false, false, []⟩
    simp only [encList_nil, List.length_nil, List.length_take] at h
    enc_len [encScan_apply, encScanFields, List.length_singleton]
  have hspace (word : List Bool) (i : ℕ) (hi : i < word.length) :
      (encProd encScan encBool ((word.take i).foldl scan ⟨false, false, []⟩, word[i])).length ≤
        20 * (word.length + 1) := by
    have h := hstate word i hi.le
    enc_len [List.length_singleton]
  have hf := ComputableInSpaceWithOutput.foldl hl hinit scan_inSpace hspace hstate
  have hout := budget_comp_linear (listReverse encNat) (encScan_acc_budget hf)
  refine hout.weaken (.of_le_linear 100 100 fun _ => by
    simp only [encBits_apply]
    omega) |>.of_enc_eq ?_
  intro word
  simp only [scan_fold_cells, List.append_nil, List.reverse_reverse]

/-- Streaming bit pairs creates exactly one cell for every two input bits. -/
theorem length_cells (word : List Bool) : (cells word).length = word.length / 2 := by
  induction word using List.twoStepInduction with
  | nil => rfl
  | singleton bit => simp [cells]
  | cons_cons first second word ih _ =>
    enc_len [cells, ih]

/-- Every streamed cell is one of the three canonical replay codes. -/
theorem mem_cells_le (word : List Bool) : ∀ n ∈ cells word, n ≤ 2 := by
  induction word using List.twoStepInduction with
  | nil => simp [cells]
  | singleton bit => simp [cells]
  | cons_cons first second word ih _ =>
    intro n hn
    simp only [cells, List.mem_cons] at hn
    rcases hn with rfl | hn
    · cases first <;> cases second <;> decide
    · exact ih n hn

/-- A correctly sized full label yields exactly three blocks of cells on every work tape,
including unused bit words and labels whose outer tag is FAIL. -/
theorem length_payload_cells_of_length (e : Q ≃ Fin s) (b : ℕ) (word : List Bool)
    (hlen : word.length = width k s b) (h : Fin k) :
    let (_, _, _, tapeCells) := payload e b word
    (tapeCells h).length = 3 * b := by
  change (cells ((word.drop (trackOffset k s b + 2 + h.val * (6 * b))).take (6 * b))).length = _
  rw [length_cells]
  have hoff : trackOffset k s b + 2 + h.val * (6 * b) + 6 * b ≤ word.length := by
    have hmul := Nat.mul_le_mul_right (6 * b) (Nat.succ_le_of_lt h.isLt)
    rw [hlen, width_eq]
    unfold trackOffset
    nlinarith
  simp only [List.length_take, List.length_drop]
  rw [min_eq_left (by omega)]
  omega

/-- The explicit fixed-width Boolean representation supplies canonical-sized replay windows. -/
theorem length_payload_cells (e : Q ≃ Fin s) (b : ℕ) (bits : BitString (width k s b))
    (h : Fin k) :
    let (_, _, _, tapeCells) := payload e b (List.ofFn bits)
    (tapeCells h).length = 3 * b :=
  length_payload_cells_of_length e b (List.ofFn bits) (List.length_ofFn) h

variable [Finite Q]

/-- Decode a finite control rank natively, including unused halted ranks for root classification. -/
theorem state_inSpace (e : Q ≃ Fin s) : ComputableInSpaceWithOutput (state e) encNat
    (encFinite (Option Q)) (fun n => (encNat n).length) := by
  classical
  let tags := List.ofFn fun i : Fin (s + 1) => (stateIndex e).symm i
  have h := dispatch tags none (fun tag _ => tag)
    (fun tag _ => budget_const (encB := encFinite (Option Q)) tag)
    (of_inO (ComputableInDegree.id' (enc := encNat)).inO_one)
  refine h.of_enc_eq ?_
  intro n
  by_cases hn : n < s + 1
  · simp only [state, hn, ↓reduceDIte]
    rw [List.getD_eq_getElem _ _ (by simpa only [tags, List.length_ofFn] using hn)]
    simp only [tags, List.getElem_ofFn]
  · simp only [state, hn, ↓reduceDIte]
    rw [List.getD_eq_default _ _ (by simpa only [tags, List.length_ofFn] using Nat.le_of_not_gt hn)]

/-- Runtime width and an actual stored Boolean label. -/
abbrev encArgs : (ℕ × List Bool) ↪ List Bool := encProd encNat encBits

/-- Compute the output-summary offset without allocating the skipped head or window fields. -/
theorem trackOffset_inSpace : ComputableInSpaceWithOutput
    (fun p : ℕ × List Bool => trackOffset k s p.1) encArgs encNat
    (fun p => (encArgs p).length) := by
  space [trackOffset]

private theorem payload_inSpace (e : Q ≃ Fin s) : ComputableInSpaceWithOutput
    (fun p : ℕ × List Bool => payload (k := k) e p.1 p.2) encArgs encRawResult
    (fun p => (encArgs p).length) := by
  classical
  have := state_inSpace e
  have := trackOffset_inSpace (k := k) (s := s)
  have := budget_comp_linear (encIn := encArgs) readNat_inSpace
    (f := fun p : ℕ × List Bool => (p.2, 1, (s + 1).size)) (by space)
  have hheads :
    ComputableInSpaceWithOutput (fun p : ℕ × List Bool => (payload (k := k) e p.1 p.2).2.1)
      encArgs (encPi (Index := Option (Fin k)) encNat) (fun p => (encArgs p).length) :=
    pi_linear fun i => by
      dsimp only [payload]
      have := budget_comp_linear (encIn := encArgs) readNat_inSpace
        (f := fun p : ℕ × List Bool =>
          (p.2, 1 + (s + 1).size + ((finSuccEquiv k).symm i).val * p.1.size, p.1.size)) (by space)
      space
  have hcells :
    ComputableInSpaceWithOutput (fun p : ℕ × List Bool => (payload (k := k) e p.1 p.2).2.2.2)
      encArgs (encPi (Index := Fin k) (encList encNat)) (fun p => (encArgs p).length) :=
    pi_linear fun i => by
      dsimp only [payload]
      exact budget_comp_linear cells_inSpace (budget_comp_linear (encIn := encArgs) slice_inSpace
        (f := fun p : ℕ × List Bool =>
          (p.2, trackOffset k s p.1 + 2 + i.val * (6 * p.1), 6 * p.1)) (by space))
  dsimp only [payload] at hheads hcells
  unfold encRawResult
  space [payload]

/-- Uniform native parser. Zero width, malformed length and FAIL all return `none`. -/
theorem parse_inSpace (e : Q ≃ Fin s) : ComputableInSpaceWithOutput (parse (k := k) e) encArgs
    (encSilentOption encRawResult) (fun p => (encArgs p).length) := by
  have := budget_comp_linear (encIn := encArgs)
    (of_inO (.of_linear (ListEncoding.headD (enc₁ := encBool) (enc := encBits) false)))
    (snd encNat encBits)
  have := payload_inSpace (k := k) e
  have hwidth (p : ℕ × List Bool) :
      width k s p.1 = 1 + (s + 1).size + (k + 1) * p.1.size + (2 + 6 * k * p.1) := by
    rw [width_eq]
    omega
  refine (by space : ComputableInSpaceWithOutput
    (fun p : ℕ × List Bool =>
      if (p.1 = 0 || !decide (p.2.length =
          1 + (s + 1).size + (k + 1) * p.1.size + (2 + 6 * k * p.1))) then
        none
      else if p.2.headD false then some (payload (k := k) e p.1 p.2) else none)
    encArgs (encSilentOption encRawResult) fun p => (encArgs p).length).of_enc_eq fun p => by
      simp only [parse, ← hwidth p, Bool.or_eq_true, Bool.not_eq_true', Bool.decide_iff,
        decide_eq_false_iff_not]

private theorem cellOfCode_cellCode (first second : Bool) :
    cellOfCode (cellCode first second) = if first then some second else none := by
  cases first <;> cases second <;> rfl

private theorem cells_getD (word : List Bool) (i : ℕ) (hi : 2 * i + 1 < word.length) :
    (cells word).getD i 0 = cellCode (word.getD (2 * i) false) (word.getD (2 * i + 1) false) := by
  induction i generalizing word with
  | zero =>
    rcases word with _ | ⟨_, _ | ⟨_, _⟩⟩
    · simp at hi
    · simp at hi
    · rfl
  | succ i ih =>
    rcases word with _ | ⟨_, _ | ⟨_, word⟩⟩
    · simp at hi
    · simp at hi
    · simp only [cells, Nat.mul_succ, List.getD_cons_succ]
      exact ih word (by simp only [List.length_cons] at hi; omega)

/-- Reading an in-range numeric field agrees with the existing finite bit-string numbering. -/
theorem readNat_ofFn {n : ℕ} (bits : BitString n) (offset count : ℕ)
    (h : offset + count ≤ n) :
    readNat (List.ofFn bits) offset count =
      (equivFin count (fun i : Fin count => bits ⟨offset + i.val, by omega⟩)).val := by
  rw [readNat, Cslib.ForMathlib.List.drop_take_ofFn bits h, ofBits_ofFn]

private theorem slice_getD_ofFn {n : ℕ} (bits : BitString n) (offset count : ℕ)
    (h : offset + count ≤ n) (i : ℕ) (hi : i < count) :
    (((List.ofFn bits).drop offset).take count).getD i false =
      bits ⟨offset + i, by omega⟩ := by
  rw [List.getD_eq_getElem _ _ (by
    simp only [List.length_take, List.length_drop, List.length_ofFn]; omega)]
  simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn]

private theorem readNat_field {n count : ℕ} (bits : BitString n) (field : BitString count)
    (offset : ℕ) (h : offset + count ≤ n)
    (hfield : ∀ i, bits ⟨offset + i.val, by omega⟩ = field i) :
    readNat (List.ofFn bits) offset count = (equivFin count field).val := by
  rw [readNat_ofFn bits offset count h]
  apply congrArg (fun f : BitString count => (equivFin count f).val)
  funext i
  exact hfield i

omit [Finite Q] in
/-- The untyped payload agrees field by field with the explicit semantic codec. -/
theorem toView_payload (e : Q ≃ Fin s) (b : ℕ) [NeZero b]
    (bits : BitString (width k s b)) :
    (payload e b (List.ofFn bits)).toView b = decodePayload e (Fin.tail bits) := by
  change BitString ((s + 1).size + ((k + 1) * b.size + (2 + windowBits k b)) + 1) at bits
  have hw : (s + 1).size + ((k + 1) * b.size + (2 + windowBits k b)) + 1 =
      1 + (s + 1).size + (k + 1) * b.size + 2 + 6 * k * b := by
    unfold windowBits
    ring
  have hstate : readNat (List.ofFn bits) 1 (s + 1).size =
      (equivFin (s + 1).size (fstBits (Fin.tail bits))).val := by
    apply readNat_field bits (fstBits (Fin.tail bits)) 1 (by omega)
    intro i
    simp only [fstBits_apply, Fin.tail]
    apply congrArg bits
    fin_index
  have hheads (head : Option (Fin k)) :
      readNat (List.ofFn bits)
        (1 + (s + 1).size + ((finSuccEquiv k).symm head).val * b.size) b.size =
      (equivFin b.size
        (blocksEquiv (fstBits (sndBits (Fin.tail bits))) ((finSuccEquiv k).symm head))).val := by
    apply readNat_field bits
      (blocksEquiv (fstBits (sndBits (Fin.tail bits))) ((finSuccEquiv k).symm head))
      (1 + (s + 1).size + ((finSuccEquiv k).symm head).val * b.size)
      (by
        have hindex := Nat.mul_le_mul_right b.size
          (Nat.succ_le_of_lt ((finSuccEquiv k).symm head).isLt)
        nlinarith)
    intro i
    simp only [blocksEquiv_apply, block_apply, fstBits_apply, sndBits_apply, Fin.tail]
    apply congrArg bits
    apply Fin.ext
    simp only [Fin.val_succ, Fin.val_castAdd, Fin.val_natAdd, finProdFinEquiv_apply_val]
    ring
  have htrack (i : Fin 2) :
      (List.ofFn bits).getD (trackOffset k s b + i.val) false =
      fstBits (sndBits (sndBits (Fin.tail bits))) i := by
    rw [List.getD_ofFn_of_lt bits (by unfold trackOffset; have := i.isLt; omega)]
    simp only [fstBits_apply, sndBits_apply, Fin.tail]
    congr 1
    ext
    simp only [trackOffset, Fin.val_succ, Fin.val_castAdd, Fin.val_natAdd]
    omega
  apply View.ext
  · apply BlockControl.ext
    · change state e (readNat (List.ofFn bits) 1 (s + 1).size) = _
      rw [hstate]
      rfl
    · funext head
      change (readNat (List.ofFn bits)
        (1 + (s + 1).size + ((finSuccEquiv k).symm head).val * b.size) b.size % b :
        ZMod b) = _
      rw [ZMod.natCast_mod, hheads]
      rfl
    · change (if (List.ofFn bits).getD (trackOffset k s b + 1) false then _ else
        if (List.ofFn bits).getD (trackOffset k s b) false then _ else _) = _
      have hzero := htrack (0 : Fin 2)
      have hone := htrack (1 : Fin 2)
      simp only [Fin.val_zero, Fin.val_one, Nat.add_zero] at hzero hone
      rw [hzero, hone]
      rfl
  · funext tape port residue
    let offset := trackOffset k s b + 2 + tape.val * (6 * b)
    let index := port.val * b + residue.val
    have hp := port.isLt
    have hr := ZMod.val_lt residue
    have ht := tape.isLt
    have hoff : offset + 6 * b ≤
        (s + 1).size + ((k + 1) * b.size + (2 + windowBits k b)) + 1 := by
      have hmul := Nat.mul_le_mul_right (6 * b) (Nat.succ_le_of_lt ht)
      dsimp [offset, trackOffset]
      nlinarith
    have hind : 2 * index + 1 < 6 * b := by
      have hmul := Nat.mul_le_mul_right b (Nat.le_of_lt_succ hp)
      dsimp [index]
      nlinarith
    change cellOfCode ((cells (((List.ofFn bits).drop offset).take (6 * b))).getD index 0) = _
    rw [cells_getD _ index (by
      simp only [List.length_take, List.length_drop, List.length_ofFn]; omega),
      slice_getD_ofFn bits offset (6 * b) hoff (2 * index) (by omega),
      slice_getD_ofFn bits offset (6 * b) hoff (2 * index + 1) hind,
      cellOfCode_cellCode]
    have hbit (i : Fin 2) : bits ⟨offset + (2 * index + i.val), by have := i.isLt; omega⟩ =
        blocksEquiv (blocksEquiv (blocksEquiv
          (sndBits (sndBits (sndBits (Fin.tail bits)))) tape) port)
          ⟨residue.val, hr⟩ i := by
      simp only [blocksEquiv_apply, block_apply, sndBits_apply]
      congr 1
      ext
      dsimp [offset, index, trackOffset, windowBits]
      simp only [finProdFinEquiv_apply_val]
      ring
    have hzero := hbit (0 : Fin 2)
    have hone := hbit (1 : Fin 2)
    simp only [Fin.val_zero, Fin.val_one, Nat.add_zero] at hzero hone
    rw [hzero, hone]
    rfl

omit [Finite Q] in
/-- Native parsing realizes the existing explicit label decoder, including FAIL and unused
control/cell/track words. Only the finite machine control is enumerated. -/
theorem parse_ofFn (e : Q ≃ Fin s) (b : ℕ) [NeZero b]
    (bits : BitString (width k s b)) :
    (parse e (b, List.ofFn bits)).map (RawResult.toView b) = decode e bits := by
  have hlen : (List.ofFn bits).length = width k s b := List.length_ofFn
  have htag : (List.ofFn bits).headD false = bits ⟨0, width_pos k s b⟩ := by
    rw [List.headD_eq_head?_getD, List.head?_eq_getElem?]
    exact List.getD_ofFn_of_lt bits (width_pos k s b) false
  simp only [parse, NeZero.ne b, hlen, ne_eq, not_true_eq_false, or_self, ↓reduceIte]
  rw [htag]
  by_cases h : bits ⟨0, width_pos k s b⟩ = true
  · simp only [h, ↓reduceIte, Option.map_some, decode]
    exact congrArg some (toView_payload e b bits)
  · simp [decode, h]

end Turing.MultiTapePTM.BlockComputation.Encoding.NativeDecode
