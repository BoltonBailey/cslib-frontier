/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.BitonicCircuit
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Boolean adjacency checks for sorted memory probes

A successful read leaves its claimed value in the cell, and a write installs its
claimed value. Hence adjacent equal addresses need just one word comparison for a
read, and the first read of a block compares to its given initial word. These tests
verify chronological memory replay on the address/time-sorted records.

## Main results

* `replay_sorted_iff_adjacent` reduces sorted memory replay to adjacent comparisons.
* `eval_traceCheck_padded` checks a trace padded to a power of two.
* `eight_mul_size_traceCheck_le` bounds the gate count including sorting.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14, public memory trace][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.Probe

open Circuits Circuits.Boolean BitString

/-- The word read or written by a probe. -/
@[expose] def value : Probe → ℕ
  | .read _ v | .write _ v => v

/-- The tag selecting a write instead of a read. -/
@[expose] def isWrite : Probe → Bool
  | .read _ _ => false
  | .write _ _ => true

private theorem replay_cons_iff (p : Probe) (ts : List Probe) (m : ℕ → ℕ) :
    (replayMemory (p :: ts) m).isSome ↔
      (p.isWrite = true ∨ p.value = m p.address) ∧
      (replayMemory ts (Function.update m p.address p.value)).isSome := by
  cases p with
  | write a v => simp [replayMemory, isWrite, address, value]
  | read a v =>
    by_cases h : m a = v
    · subst v
      simp [replayMemory, isWrite, address, value]
    · simp [replayMemory, isWrite, address, value, h, Ne.symm h]

/-- The word expected on entry to a row of a sorted transcript. -/
@[expose] def incoming {n : ℕ} (rows : Fin n → Probe) (m : ℕ → ℕ) (i : Fin n) : ℕ :=
  if h : 0 < i.val then
    let prev := rows ⟨i.val - 1, by omega⟩
    if prev.address = (rows i).address then prev.value else m (rows i).address
  else m (rows i).address

/-- On an address-sorted trace, successful replay is equivalent to checking each read
against the preceding row of its block or against its initial word. -/
theorem replay_sorted_iff_adjacent {n : ℕ} (rows : Fin n → Probe) (m : ℕ → ℕ)
    (hs : Monotone (fun i => (rows i).address)) :
    (replayMemory (List.ofFn rows) m).isSome ↔
      ∀ i, (rows i).isWrite = true ∨ (rows i).value = incoming rows m i := by
  induction n generalizing m with
  | zero => simp [replayMemory]
  | succ n ih =>
    let tail (i : Fin n) := rows i.succ
    let m' := Function.update m (rows 0).address (rows 0).value
    have hs' : Monotone (fun i => (tail i).address) := fun i j hij =>
      hs (show i.succ ≤ j.succ from Nat.succ_le_succ hij)
    have he (i : Fin n) : incoming tail m' i = incoming rows m i.succ := by
      by_cases h : i.val = 0
      · simp [incoming, h, m', Function.update_apply, tail, eq_comm]
      · have hpos : 0 < i.val := by omega
        let j : Fin n := ⟨i.val - 1, by omega⟩
        have heq : j.succ = i.castSucc := Fin.ext (by change i.val - 1 + 1 = i.val; omega)
        simp only [incoming, dite_eq_left hpos, Fin.val_succ, Nat.zero_lt_succ,
          ↓reduceDIte, Nat.add_sub_cancel, tail]
        change (if (rows j.succ).address = _ then _ else _) =
          (if (rows i.castSucc).address = _ then _ else _)
        rw [heq]
        split_ifs with ha
        · rfl
        · apply Function.update_of_ne
          have h₁ := hs (Fin.zero_le i.castSucc)
          have h₂ := hs (Fin.castSucc_le_succ i)
          dsimp at h₁ h₂
          omega
    rw [List.ofFn_succ, replay_cons_iff, ih tail m' hs', Fin.forall_fin_succ]
    have hzero : incoming rows m 0 = m (rows 0).address := by simp [incoming]
    simp only [he, hzero, tail]

/-- The write tag, address bits, observed value and initial cell contents, in that order. -/
@[expose] def memoryRow (a w : ℕ) (m : ℕ → ℕ) (p : Probe) : BitString ((a + (w + w)) + 1) :=
  Fin.cons p.isWrite (Fin.append (highBits a p.address)
    (Fin.append (highBits w p.value) (highBits w (m p.address))))

private abbrev width (a w : ℕ) := (a + (w + w)) + 1

private def rowPin {n : ℕ} (a w : ℕ) (i : Fin n) (j : Fin (width a w)) :
    Fin (n * width a w) := finProdFinEquiv (i, j)

private def addrPin {n : ℕ} (a w : ℕ) (i : Fin n) (j : Fin a) :=
  rowPin a w i (Fin.succ (Fin.castAdd (w + w) j))

private def wordPin {n : ℕ} (a w : ℕ) (i : Fin n) (j : Fin w) :=
  rowPin a w i (Fin.succ (Fin.natAdd a (Fin.castAdd w j)))

private def initPin {n : ℕ} (a w : ℕ) (i : Fin n) (j : Fin w) :=
  rowPin a w i (Fin.succ (Fin.natAdd a (Fin.natAdd w j)))

/-- Check one row against the preceding row or the initial word at its address. -/
def rowCheck {n : ℕ} (a w : ℕ) (i : Fin n) :
    Formula signature (n * ((a + (w + w)) + 1)) :=
  let write := Formula.input (rowPin a w i 0)
  let first := Formula.equalBits (wordPin a w i) (initPin a w i)
  if h : 0 < i.val then
    let j : Fin n := ⟨i.val - 1, by omega⟩
    let same := Formula.equalBits (addrPin a w j) (addrPin a w i)
    let previous := Formula.equalBits (wordPin a w i) (wordPin a w j)
    write.or ((same.and previous).or (same.not.and first))
  else write.or first

/-- The fixed Boolean formula checking all of the sorted memory rows. -/
def adjacentCheck (n a w : ℕ) : Formula signature (n * ((a + (w + w)) + 1)) :=
  Formula.andList (List.ofFn (rowCheck (n := n) a w))

private theorem eval_rowCheck {n : ℕ} (a w : ℕ) (rows : Fin n → Probe) (m : ℕ → ℕ)
    (ha : ∀ i, (rows i).address < 2 ^ a) (hv : ∀ i, (rows i).value < 2 ^ w)
    (hm : ∀ i, m (rows i).address < 2 ^ w) (i : Fin n) :
    (rowCheck a w i).eval interpretation (BitString.blocksEquiv.symm (memoryRow a w m ∘ rows)) =
      true ↔ (rows i).isWrite = true ∨ (rows i).value = incoming rows m i := by
  let x := BitString.blocksEquiv.symm (memoryRow a w m ∘ rows)
  have hpin (j : Fin n) (s) : x (rowPin a w j s) = memoryRow a w m (rows j) s :=
    congrFun (congrFun (BitString.block_blocksEquiv_symm _) j) s
  have hword (j : Fin n) : x ∘ wordPin a w j = highBits w (rows j).value := by
    funext s
    simp [wordPin, hpin, memoryRow]
  have hinit (j : Fin n) : x ∘ initPin a w j = highBits w (m (rows j).address) := by
    funext s
    simp only [Function.comp_apply, initPin, hpin, memoryRow, Fin.cons_succ, Fin.append_right]
  have haddr (j : Fin n) : x ∘ addrPin a w j = highBits a (rows j).address := by
    funext s
    simp [addrPin, hpin, memoryRow]
  have htag : x (rowPin a w i 0) = (rows i).isWrite := by simp [hpin, memoryRow]
  change (rowCheck a w i).eval interpretation x = true ↔ _
  by_cases hi : 0 < i.val
  · let j : Fin n := ⟨i.val - 1, by omega⟩
    have he := Formula.eval_equalBits_iff (addrPin a w j) (addrPin a w i) x
    rw [haddr, haddr, highBits_eq_iff (ha _) (ha _)] at he
    simp only [rowCheck, incoming, dite_eq_left hi, Formula.eval_or, Formula.eval_and,
      Formula.eval_not, Formula.eval_input, htag]
    by_cases hij : (rows j).address = (rows i).address
    · have hh := he.mpr hij
      dsimp [j] at hh hij
      simp [hh, hij, hword, highBits_eq_iff (hv _) (hv _)]
    · have hh := Bool.eq_false_iff.mpr (fun ht => hij (he.mp ht))
      dsimp [j] at hh hij
      simp [hh, hij, hword, hinit, highBits_eq_iff (hv _) (hm _)]
  · simp [rowCheck, hi, incoming, htag, hword, hinit, highBits_eq_iff (hv _) (hm _)]

/-- On the output of address/time sorting the formula accepts exactly the transcripts
whose reads are consistent with chronological execution from the given memory. -/
theorem eval_adjacentCheck_bitonic (d a w : ℕ) (rows : Fin (2 ^ d) → Probe) (m : ℕ → ℕ)
    (ha : ∀ i, (rows i).address < 2 ^ a) (hv : ∀ i, (rows i).value < 2 ^ w)
    (hm : ∀ i, m (rows i).address < 2 ^ w) :
    (adjacentCheck (2 ^ d) a w).eval interpretation
      (BitString.blocksEquiv.symm (memoryRow a w m ∘ rows ∘ bitonicOrder d rows)) = true ↔
      (replayMemory (List.ofFn rows) m).isSome := by
  let sorted := rows ∘ bitonicOrder d rows
  change (adjacentCheck _ _ _).eval interpretation
    (BitString.blocksEquiv.symm (memoryRow a w m ∘ sorted)) = true ↔ _
  simp only [adjacentCheck, Formula.eval_andList, List.all_eq_true, List.forall_mem_ofFn_iff,
    eval_rowCheck a w sorted m (fun i => ha _) (fun i => hv _) (fun i => hm _)]
  rw [← replay_sorted_iff_adjacent sorted m (monotone_bitonic_address d rows)]
  simp only [Option.isSome_iff_exists, replayMemory_iff_blocks, sorted, addressBlock_bitonic]

private theorem size_rowCheck {n : ℕ} (a w : ℕ) (i : Fin n) :
    (rowCheck a w i).size ≤ 12 * (a + w) + 9 := by
  unfold rowCheck
  split_ifs <;> simp <;> omega

/-- The adjacency tester has linear size in the number of rows and the bit widths. -/
theorem size_adjacentCheck (n a w : ℕ) :
    (adjacentCheck n a w).size ≤ n * (12 * (a + w) + 10) + 1 := by
  cases n with
  | zero => simp [adjacentCheck]
  | succ n =>
    have h := Formula.size_andList_add_one (l := List.ofFn (rowCheck (n := n + 1) a w))
      (by simp [List.ofFn_succ])
    have hsum := Finset.sum_le_sum (s := Finset.univ)
      (fun (i : Fin (n + 1)) _ => size_rowCheck a w i)
    simp only [List.map_ofFn, List.sum_ofFn, List.length_ofFn, Function.comp_apply] at h
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
    change (Formula.andList _).size ≤ _
    have heq : (n + 1) * (12 * (a + w) + 10) = (n + 1) * (12 * (a + w) + 9) + (n + 1) :=
      Nat.mul_succ ..
    rw [heq]
    omega

open BitonicSort

/-- Input rows for checking the entire memory transcript, with the address/time sorting
key and the write tag, address, observed value and initial cell word as its payload. -/
@[expose] def traceInput (d a w : ℕ) (rows : Fin (2 ^ d) → Probe) (m : ℕ → ℕ) :
    BitString (arity d * ((a + d) + ((a + (w + w)) + 1))) :=
  packRows (keyedRow a rows (memoryRow a w m ∘ rows))

/-- Drop the routing keys after sorting and expose the memory payloads to the checker. -/
def payloadPin (d k r : ℕ) (j : Fin (2 ^ d * r)) : Fin (arity d * (k + r)) :=
  let u := finProdFinEquiv.symm j
  finProdFinEquiv ((finArityEquiv d).symm u.1, Fin.natAdd k u.2)

/-- `payloadPin d k r` sends bit `b` of record `t` to wire `k + b` of record `t`. -/
theorem payloadPin_val (d k r : ℕ) (i : Fin (2 ^ d * r)) :
    (payloadPin d k r i).val = k + i.val % r + (k + r) * (i.val / r) := by
  unfold payloadPin
  rfl

/-- A single-output circuit which sorts chronological memory probes and performs all
adjacent read tests in the resulting address/time order. -/
@[expose] def traceCheck (d a w : ℕ) :
    Circuit signature (arity d * ((a + d) + ((a + (w + w)) + 1))) 1 :=
  let k := a + d
  let r := (a + (w + w)) + 1
  (adjacentCheck (2 ^ d) a w).toCircuit.comp
    ((Circuit.wiring signature (payloadPin d k r)).comp
      (bitonicSortCircuit (Fin.castAdd r : Fin k → _) d true))

/-- On an encoded chronological trace the Boolean circuit accepts exactly successful
memory replay from the supplied initial state. Every rejecting trace gives a zero bit. -/
theorem eval_traceCheck (d a w : ℕ) (rows : Fin (2 ^ d) → Probe) (m : ℕ → ℕ)
    (ha : ∀ i, (rows i).address < 2 ^ a) (hv : ∀ i, (rows i).value < 2 ^ w)
    (hm : ∀ i, m (rows i).address < 2 ^ w) :
    (traceCheck d a w).eval interpretation (traceInput d a w rows m) 0 = true ↔
      (replayMemory (List.ofFn rows) m).isSome := by
  simp only [traceCheck, traceInput, Circuit.eval_comp, Circuit.eval_wiring, Formula.eval_toCircuit]
  rw [eval_sort_keyedRows a rows _ ha]
  apply Iff.trans _ (eval_adjacentCheck_bitonic d a w rows m ha hv hm)
  apply Eq.congr_left
  congr 1
  ext j
  obtain ⟨⟨i, b⟩, rfl⟩ := finProdFinEquiv.surjective j
  have hbit {n r : ℕ} (v : Fin n → BitString r) (i : Fin n) (j : Fin r) :
      BitString.blocksEquiv.symm v (finProdFinEquiv (i, j)) = v i j :=
    congrFun (congrFun (BitString.block_blocksEquiv_symm _) i) j
  simp only [payloadPin, packRows, keyedRow, Function.comp_apply, Equiv.symm_apply_apply, hbit,
    Equiv.apply_symm_apply, Fin.append_right]

/-- Width bounds for the probes of the trace and for the initial word at address zero bound
every reserved row. -/
theorem reservedRows_fits {a w d : ℕ} {ts : List Probe} {m : ℕ → ℕ}
    (hs : ∀ q ∈ ts, Fits a q.address ∧ Fits w q.value) (hm : Fits w (m 0)) (i : Fin (2 ^ d)) :
    Fits a (reservedRows d ts m i).address ∧ Fits w (reservedRows d ts m i).value := by
  rcases reservedRows_eq_or_mem d ts m i with h | h
  · rw [h]
    exact ⟨Nat.two_pow_pos _, hm⟩
  · exact hs _ h

/-- Padding an arbitrary finite trace to the least power-of-two length preserves the
circuit verdict. Only the addresses and words actually encoded require width bounds. -/
theorem eval_traceCheck_padded (a w : ℕ) (ts : List Probe) (m : ℕ → ℕ)
    (ha : ∀ p ∈ ts, p.address < 2 ^ a) (hv : ∀ p ∈ ts, p.value < 2 ^ w)
    (hm : ∀ p ∈ ts, m p.address < 2 ^ w) (hzero : m 0 < 2 ^ w) :
    let d := Nat.clog 2 ts.length
    (traceCheck d a w).eval interpretation (traceInput d a w (paddedRows ts m) m) 0 = true ↔
      (replayMemory ts m).isSome := by
  let rows := paddedRows ts m
  have hrow (i) : rows i = read 0 (m 0) ∨ rows i ∈ ts := reservedRows_eq_or_mem _ ts m i
  have hsize (i) : (rows i).address < 2 ^ a ∧ (rows i).value < 2 ^ w ∧
      m (rows i).address < 2 ^ w := by
    rcases hrow i with h | h
    · rw [h]
      exact ⟨Nat.two_pow_pos _, hzero, hzero⟩
    · exact ⟨ha _ h, hv _ h, hm _ h⟩
  simpa only [rows, ofFn_paddedRows, replayMemory_padded] using
    eval_traceCheck _ a w rows m (fun i => (hsize i).1)
      (fun i => (hsize i).2.1) (fun i => (hsize i).2.2)

/-- The sorting and adjacent checks together obey the bitonic gate bound plus the linear
cost of checking all the claimed reads. The factor eight is the network compiler's gate charge. -/
theorem eight_mul_size_traceCheck_le (d a w : ℕ) :
    let k := a + d
    let r := (a + (w + w)) + 1
    8 * (traceCheck d a w).size ≤
      2 * (d * (d + 1) * 2 ^ d * (6 * k + 6 * (k + r) + 2)) +
      8 * (2 ^ d * (12 * (a + w) + 10)) + 8 := by
  let k := a + d
  let r := width a w
  let key : Fin k → Fin (k + r) := Fin.castAdd r
  have hsort : 4 * (bitonicSortCircuit key d true).size ≤
      d * (d + 1) * 2 ^ d * (6 * k + 6 * (k + r) + 2) :=
    (four_mul_size_bitonicSortCircuit key d true).le.trans
      (Nat.mul_le_mul_left _ (by split_ifs <;> omega))
  have hadj := size_adjacentCheck (2 ^ d) a w
  have hc : (traceCheck d a w).size =
      (adjacentCheck (2 ^ d) a w).size + (bitonicSortCircuit key d true).size := by
    simp [traceCheck, key, k, r, Nat.add_comm]
  rw [hc]
  change _ ≤ 2 * (d * (d + 1) * 2 ^ d * (6 * k + 6 * (k + r) + 2)) +
    8 * (2 ^ d * (12 * (a + w) + 10)) + 8
  omega

end Cslib.WordRAM.Probe
