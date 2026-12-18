/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Signed
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Counting
import CslibFrontier.Computability.Machines.Turing.MultiTape.Counting.Deterministic
public import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Foundations.Data.List.Boole
import CslibFrontier.Foundations.Data.List.Counting
import CslibFrontier.Foundations.Data.List.RowMajor
public import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Data.List.SplitLengths
import Mathlib.Tactic.FinCases

/-!
# A signed universal processor for packed trivalent predicates

Each check stores an eight-entry truth table and its three incidence bits. A fixed finite
controller reads consecutive checks and verifies the padding. It uses no work tapes and
fits the physical clock of an `n`-bit processor.

## Main results

* `exists_vertexWord_count`: the fixed signed program computes one batch's conjunction.
* `exists_packedVertex_count`: taking consecutive groups of capacity `n / 24` recovers the
  full conjunction as the product of the fixed processor counts.
* `packedIncidenceSlot_eval`: the physical processor and slot selected for each incidence
  contain the intended bit.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, Section 14,
  packing the trivalent vertices][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Jobs

open Turing MultiTapeTM MultiTapeTM.Universal

/-- Eight table entries followed by the values on its three incidences. -/
abbrev VertexCheck := BitString 11

/-- A trivalent Boolean table and the three input bits for this particular check. -/
@[expose] def VertexCheck.ofTable (table : BitString 8) (bits : BitString 3) : VertexCheck :=
  Fin.append table bits

/-- Consult the local truth table on the three recorded incidence bits. -/
def VertexCheck.accepts (v : VertexCheck) : Bool :=
  v ((BitString.equivFin 3 (fun i => v (Fin.natAdd 8 i))).castAdd 3)

/-- Store a Boolean predicate as the eight entries of its trivalent truth table. -/
@[expose] def vertexTable (pred : BitString 3 → Bool) : BitString 8 :=
  pred ∘ (BitString.equivFin 3).symm

/-- Looking up the packed truth table evaluates the original local predicate. -/
theorem VertexCheck.accepts_of_predicate (pred : BitString 3 → Bool) (bits : BitString 3) :
    (VertexCheck.ofTable (vertexTable pred) bits).accepts = pred bits := by
  simp [VertexCheck.ofTable, VertexCheck.accepts, vertexTable, Fin.append_left,
    Fin.append_right, Function.comp_def]

/-- The fixed-size checker record has one live tag and eleven payload bits. -/
@[expose] def VertexCheck.word (v : VertexCheck) : List Bool := true :: List.ofFn v

private inductive Scan where
  | frameTag
  | frameBit
  | start
  | read (seen : Fin 11) (word : VertexCheck)
  | padding
  | reject
  deriving Fintype

private def scanStep : Scan → Bool → Scan
  | .frameTag, b => if b then .frameBit else .start
  | .frameBit, _ => .frameTag
  | .start, b => if b then .read 0 (fun _ => false) else .padding
  | .read seen word, b =>
    let next := Function.update word seen b
    if h : seen.val + 1 < 11 then .read ⟨seen.val + 1, h⟩ next
    else if VertexCheck.accepts next then .start else .reject
  | .padding, b => if b then .reject else .padding
  | .reject, _ => .reject

private def checker : Transducer Bool Scan where
  q₀ := .frameTag
  step q b := (scanStep q b, [])
  final
    | .padding => [true]
    | _ => []
  length_step_le := fun _ _ => by simp
  length_final_le := fun q => by cases q <;> simp

private theorem checker_tick (q : Scan) (b : Bool) (bs : List Bool) :
    checker.run q (b :: bs) = checker.run (scanStep q b) bs := rfl

private theorem checker_frame (header body : List Bool) :
    checker.run .frameTag (delimit header ++ body) = checker.run .start body := by
  induction header with
  | nil =>
    rw [delimit_nil, List.cons_append, List.nil_append, checker_tick, scanStep]
    rfl
  | cons b header ih =>
    rw [delimit_cons, List.cons_append, List.cons_append, checker_tick, checker_tick]
    exact ih

private theorem checker_reject (bs : List Bool) : checker.run .reject bs = [] := by
  induction bs with
  | nil => rfl
  | cons _ _ ih => rwa [checker_tick, scanStep]

private theorem checker_padding (n : ℕ) : checker.run .padding (List.replicate n false) =
    [true] := by
  induction n with
  | zero => rfl
  | succ _ ih => simpa only [List.replicate_succ, checker_tick, scanStep, Bool.false_eq_true,
      ite_false] using ih

private theorem checker_record (v : VertexCheck) (rest : List Bool) :
    checker.run .start (VertexCheck.word v ++ rest) =
      checker.run (if VertexCheck.accepts v then .start else .reject) rest := by
  simp only [VertexCheck.word, List.ofFn_succ, List.ofFn_zero, List.cons_append, List.nil_append,
    checker_tick]
  simp only [scanStep, ite_true, Fin.val_zero, Nat.reduceAdd,
    Nat.reduceLT, dite_true, dite_false]
  congr 4
  funext i
  fin_cases i <;> rfl

private theorem checker_records (vs : List VertexCheck) (pad : ℕ) :
    checker.run .start (vs.flatMap VertexCheck.word ++ false :: List.replicate pad false) =
      if vs.all VertexCheck.accepts then [true] else [] := by
  induction vs with
  | nil =>
    exact checker_padding pad
  | cons v vs ih =>
    simp only [List.flatMap_cons, List.all_cons, List.append_assoc, checker_record]
    by_cases h : VertexCheck.accepts v <;> simp_all [checker_reject]

private theorem records_length (vs : List VertexCheck) :
    (vs.flatMap VertexCheck.word).length = 12 * vs.length := by
  rw [Nat.mul_comm]
  exact List.length_flatMap_of_forall_length_eq fun _ _ => by simp [VertexCheck.word]

/-- A fixed signed description followed by fixed-width local checks and zero padding. -/
@[expose] def vertexWord (program : Desc) (n : ℕ) (vs : List VertexCheck) : List Bool :=
  let header := delimit (eDesc program) ++ vs.flatMap VertexCheck.word
  header ++ false :: List.replicate (n - (header.length + 1)) false

/-- With one reserved final tag, a fitting batch of local checks occupies `n` slots. -/
theorem vertexWord_length (program : Desc) (n : ℕ) (vs : List VertexCheck)
    (hfit : (delimit (eDesc program)).length + 12 * vs.length + 1 ≤ n) :
    (vertexWord program n vs).length = n := by
  simp only [vertexWord, List.length_append, List.length_cons, List.length_replicate,
    records_length, length_delimit] at *
  omega

private theorem checker_word (program : Desc) (n : ℕ) (vs : List VertexCheck) :
    checker.run checker.q₀ (vertexWord program n vs) =
      if vs.all VertexCheck.accepts then [true] else [] := by
  simpa only [checker, vertexWord, List.append_assoc] using
    (checker_frame (eDesc program) _).trans (checker_records vs _)

/-- The native checker scans its whole input once and has zero work tapes. One fixed signed
program returns one precisely when every packed local check succeeds. -/
theorem exists_vertexWord_count :
    ∃ program : Desc, Signed.valid program ∧ ∀ (n : ℕ) (vs : List VertexCheck),
      (delimit (eDesc program)).length + 12 * vs.length + 1 ≤ n →
      (vertexWord program n vs).length = n ∧
        Signed.universalCount (vertexWord program n vs) =
          if vs.all VertexCheck.accepts then 1 else 0 := by
  let tm := checker.toTM
  let M := MultiTapeCTM.ofDeterministic tm
  let Q := Scan × Option Bool × Bool
  let e : Q ↪ ℕ := (Fintype.equivFin Q).toEmbedding.trans Fin.valEmbedding
  let program := Signed.descCounting e M
  have hbin : M.Binary := MultiTapeCTM.Binary.ofDeterministic tm
  refine ⟨program, Signed.valid_descCounting e M hbin, fun n vs hfit => ?_⟩
  have hn : 3 ≤ n := by
    simp only [length_delimit, eDesc_apply, length_encProd] at hfit
    omega
  let x := vertexWord program n vs
  have hlen : x.length = n := vertexWord_length program n vs hfit
  have hsmall : 2 * x.length + 3 ≤ n ^ 100 := by
    have hn₂ := (Nat.mul_le_mul_left n hn).trans_eq (pow_two n).symm
    rw [hlen]
    exact (show 2 * n + 3 ≤ n ^ 2 by omega).trans
      (Nat.pow_le_pow_right (by omega) (by decide))
  obtain ⟨p, hhead, hhalt, hout, htime, _⟩ :=
    computesInTimeAndSpace_iff_exists_runPath.mp (checker.computesInTimeAndSpace_toTM x)
  have hlast : tm.runFrom (tm.initCfg x) p.length = p.last := by
    rw [← hhead, runPath_last_eq_runFrom]
  have hrun : tm.runFrom (tm.initCfg x) (n ^ 100) = p.last := by
    rw [runFrom_eq_of_halt _ _ (htime.trans hsmall) (hlast.symm ▸ hhalt), hlast]
  have hin : (M.initialConfig x).tapes = tm.initCfg x := rfl
  have hpositive := MultiTapeCTM.branchCount_ofDeterministic tm (· == [true])
    (n ^ 100) (tm.initCfg x) (hrun.symm ▸ hhalt)
  have hnegative := MultiTapeCTM.branchCount_ofDeterministic tm (· == [false])
    (n ^ 100) (tm.initCfg x) (hrun.symm ▸ hhalt)
  have hcheck : checker.run checker.q₀ x = _ := checker_word program n vs
  rw [hrun, hout, hcheck] at hpositive hnegative
  let header := delimit (eDesc program) ++ vs.flatMap VertexCheck.word
  let suffix := vs.flatMap VertexCheck.word ++
    false :: List.replicate (n - (header.length + 1)) false
  have hframe : delimit (eDesc program) ++ suffix = x := by
    simp only [x, vertexWord, header, suffix, List.append_assoc]
  have hsigned := Signed.run_descCounting e M hbin (n ^ 100) suffix
  change Signed.run (n ^ 100) (delimit (eDesc program) ++ suffix) = _ at hsigned
  rw [hframe, MultiTapeCTM.acceptCount, hin, hpositive, hnegative] at hsigned
  refine ⟨hlen, ?_⟩
  change Signed.universalCount x = _
  rw [Signed.universalCount, hlen, hsigned]
  cases vs.all VertexCheck.accepts <;> rfl

open scoped Nat in
/-- Group vertex checks in order, allowing `n / 24` checks per processor. -/
def vertexBatches {α : Type*} (n : ℕ) (vs : List α) : List (List α) :=
  (List.replicate (vs.length ⌈/⌉ (n / 24)) (n / 24)).splitLengths vs

open scoped Nat in
/-- The number of processors used by ordered groups of `n / 24` vertex checks. -/
theorem vertexBatches_length {α : Type*} (n : ℕ) (vs : List α) :
    (vertexBatches n vs).length = vs.length ⌈/⌉ (n / 24) := by
  simp only [vertexBatches, List.length_splitLengths, List.length_replicate]

open scoped Nat in
/-- At capacity `width / 24`, the final batch may be partial. Each occupied
word provides at least one slot per 47 bits. -/
theorem packed_allocation_le (vertices width : ℕ) (h : 24 ≤ width) :
    (vertices ⌈/⌉ (width / 24)) * width ≤ 47 * (vertices + width) := by
  let cap := width / 24
  have hw : width ≤ 47 * cap := by dsimp [cap]; omega
  calc
    (vertices ⌈/⌉ cap) * width ≤ (vertices ⌈/⌉ cap) * (47 * cap) :=
      Nat.mul_le_mul_left _ hw
    _ = 47 * ((vertices ⌈/⌉ cap) * cap) := by ac_rfl
    _ ≤ 47 * (vertices + width) := by
      apply Nat.mul_le_mul_left
      rw [Nat.ceilDiv_eq_add_pred_div]
      exact (Nat.div_mul_le_self _ _).trans (by dsimp [cap]; omega)

open scoped Nat in
/-- Every vertex appears once in the batch partition when the capacity is positive. -/
theorem vertexBatches_flatten {α : Type*} (n : ℕ) (hn : 24 ≤ n) (vs : List α) :
    (vertexBatches n vs).flatten = vs := by
  apply List.flatten_splitLengths
  have hc : 0 < n / 24 := by omega
  simpa only [List.sum_replicate, Nat.nsmul_eq_mul, Nat.mul_comm] using (le_smul_ceilDiv hc
    (b := vs.length))

/-- Each batch contains at most the capacity of a processor. -/
theorem vertexBatches_size {α : Type*} (n : ℕ) (vs : List α) {batch : List α}
    (hb : batch ∈ vertexBatches n vs) : batch.length ≤ n / 24 :=
  List.length_mem_splitLengths _ _ _ (fun _ hk => (List.eq_of_mem_replicate hk).le) batch hb

/-- The product of the batch indicators equals the indicator for the entire list. -/
private theorem prod_counts_eq_of_flatten {α : Type*} (batches : List (List α)) (count : List α → ℤ)
    (test : α → Bool) {xs : List α}
    (h : ∀ batch ∈ batches, count batch = if batch.all test then 1 else 0)
    (hflat : batches.flatten = xs) :
    (batches.map count).prod = if xs.all test then 1 else 0 := by
  subst xs
  rw [List.map_congr_left h]
  rw [List.prod_map_boole batches (fun batch => batch.all test = true)]
  simp [List.all_eq_true]

private theorem batch_fits {n header len : ℕ} (hh : 2 * (header + 1) ≤ n)
    (hl : len ≤ n / 24) : header + 12 * len + 1 ≤ n := by omega

/-- For a fixed-width encoder using 12 bits per record, group at most `n / 24` records
per batch. Multiplying the signed batch counts checks the entire list. -/
theorem count_vertexBatches {α β : Type*} (test : α → Bool) {n header : ℕ} (h24 : 24 ≤ n)
    (hh : 2 * (header + 1) ≤ n)
    (word : List α → List β) (count : List β → ℤ)
    (hcount : ∀ batch : List α, header + 12 * batch.length + 1 ≤ n →
      (word batch).length = n ∧ count (word batch) = if batch.all test then 1 else 0)
    (vs : List α) :
    (∀ batch ∈ vertexBatches n vs, (word batch).length = n) ∧
    ((vertexBatches n vs).map (count ∘ word)).prod =
      if vs.all test then 1 else 0 := by
  have hb (batch : List α) (hm : batch ∈ vertexBatches n vs) :
      (word batch).length = n ∧
      count (word batch) =
        if batch.all test then 1 else 0 := by
    exact hcount batch (batch_fits (header := header) hh (vertexBatches_size n vs hm))
  refine ⟨fun batch hm => (hb batch hm).1, ?_⟩
  exact prod_counts_eq_of_flatten (vertexBatches n vs)
    (count ∘ word) test
    (fun batch hm => (hb batch hm).2) (vertexBatches_flatten n h24 vs)

open scoped Nat in
/-- A linear number of vertex checks fit on each processor. The product of their native
signed counts accepts exactly the conjunction of the original local checks. -/
theorem exists_packedVertex_count :
    ∃ (program : Desc) (N : ℕ), Signed.valid program ∧ ∀ n, N ≤ n → ∀ vs : List VertexCheck,
      (vertexBatches n vs).length = vs.length ⌈/⌉ (n / 24) ∧
      (∀ batch ∈ vertexBatches n vs, (vertexWord program n batch).length = n) ∧
      ((vertexBatches n vs).map (Signed.universalCount ∘ vertexWord program n)).prod =
        if vs.all VertexCheck.accepts then 1 else 0 := by
  obtain ⟨program, hp, hcount⟩ := exists_vertexWord_count
  let overhead := (delimit (eDesc program)).length + 1
  refine ⟨program, max 24 (2 * overhead), hp, fun n hn vs => ?_⟩
  have h24 : 24 ≤ n := le_trans (le_max_left ..) hn
  have hh : 2 * overhead ≤ n := le_trans (le_max_right ..) hn
  exact ⟨vertexBatches_length n vs, count_vertexBatches VertexCheck.accepts
    (header := (delimit (eDesc program)).length)
    h24 hh (vertexWord program n) Signed.universalCount (hcount n) vs⟩

private theorem word_incidence (r : VertexCheck) (k : Fin 3) :
    r.word[9 + k.val]? = some (r (Fin.natAdd 8 k)) := by
  rw [show 9 + k.val = (8 + k.val) + 1 by omega, VertexCheck.word, List.getElem?_cons_succ,
    List.getElem?_ofFn, dite_eq_left (show 8 + k.val < 11 by omega)]
  rfl

private theorem flatMap_word_incidence (vs : List VertexCheck) (j : ℕ) (hj : j < vs.length)
    (k : Fin 3) : (vs.flatMap VertexCheck.word)[12 * j + 9 + k.val]? =
      some (vs[j] (Fin.natAdd 8 k)) := by
  rw [Nat.mul_comm 12 j, Nat.add_assoc, List.getElem?_flatMap_mul_add vs VertexCheck.word 12
    (fun _ _ => by simp [VertexCheck.word]) hj (show 9 + k.val < 12 by omega)]
  exact word_incidence vs[j] k

/-- The `k`-th incidence of record `j` has a fixed input position after the program, live
tag and truth-table pins. -/
theorem vertexWord_incidence (program : Desc) (n : ℕ) (vs : List VertexCheck)
    (j : ℕ) (hj : j < vs.length) (k : Fin 3) :
    (vertexWord program n vs)[(delimit (eDesc program)).length + 12 * j + 9 + k.val]? =
      some (vs[j] (Fin.natAdd 8 k)) := by
  unfold vertexWord
  rw [List.getElem?_append_left (by
    rw [List.length_append, records_length]; omega)]
  rw [List.getElem?_append_right (by omega), show
    (delimit (eDesc program)).length + 12 * j + 9 + k.val - (delimit (eDesc program)).length =
      12 * j + 9 + k.val by omega]
  exact flatMap_word_incidence vs j hj k

open scoped Nat in
/-- Map the incidence positions of ordered records to distinct physical processor slots. -/
@[expose] def packedIncidenceSlot (program : Desc) (n count : ℕ) (hn : 24 ≤ n)
    (hfit : 2 * ((delimit (eDesc program)).length + 1) ≤ n) :
    (Fin count × Fin 3) ↪ Fin (count ⌈/⌉ (n / 24)) × Fin n where
  toFun q :=
    have hp : 0 < n / 24 := by omega
    ⟨⟨q.1.val / (n / 24), (Nat.div_lt_iff_lt_mul hp).mpr (by
      have h := le_smul_ceilDiv hp (b := count)
      exact q.1.isLt.trans_le (by simpa [Nat.nsmul_eq_mul, Nat.mul_comm] using h))⟩,
      ⟨(delimit (eDesc program)).length + 12 * (q.1.val % (n / 24)) + 9 + q.2.val, by
        have hm := Nat.mod_lt q.1.val hp
        omega⟩⟩
  inj' x y h := by
    have hdiv : x.1.val / (n / 24) = y.1.val / (n / 24) := congrArg (fun q => q.1.val) h
    have hpos : (delimit (eDesc program)).length + 12 * (x.1.val % (n / 24)) + 9 + x.2.val =
        (delimit (eDesc program)).length + 12 * (y.1.val % (n / 24)) + 9 + y.2.val :=
      congrArg (fun q => q.2.val) h
    have hmod : x.1.val % (n / 24) = y.1.val % (n / 24) := by omega
    have hrec := Nat.mod_add_div x.1.val (n / 24)
    rw [hmod, hdiv, Nat.mod_add_div] at hrec
    exact Prod.ext (Fin.ext hrec.symm) (Fin.ext (by omega))

private theorem splitReplicate_get {α : Type*} (cap len j : ℕ) (hj : j < len) (vs : List α) :
    ((List.replicate len cap).splitLengths vs)[j]'(by simpa using hj) =
      (vs.drop (cap * j)).take cap := by
  induction j generalizing len vs with
  | zero =>
    cases len with
    | zero => simp at hj
    | succ len => simp [List.replicate_succ]
  | succ j ih =>
    cases len with
    | zero => simp at hj
    | succ len =>
      simp only [List.replicate_succ, List.splitLengths_cons, List.getElem_cons_succ]
      rw [ih len (Nat.lt_of_succ_lt_succ hj), List.drop_drop, Nat.mul_succ]
      rw [Nat.add_comm]

/-- The batch at index `j` is the corresponding consecutive slice of the input list. -/
theorem vertexBatches_getElem {α : Type*} (n : ℕ) (vs : List α)
    (j : ℕ) (hj : j < (vertexBatches n vs).length) :
    (vertexBatches n vs)[j] = (vs.drop (n / 24 * j)).take (n / 24) :=
  splitReplicate_get (n / 24) _ j (by simpa only [vertexBatches_length] using hj) vs

open scoped Nat in
/-- Looking up the assigned physical processor word and slot yields the intended incidence bit. -/
theorem packedIncidenceSlot_eval (program : Desc) (n : ℕ) (hn : 24 ≤ n)
    (hfit : 2 * ((delimit (eDesc program)).length + 1) ≤ n)
    (vs : List VertexCheck) (p : Fin vs.length) (k : Fin 3) :
    let slot := packedIncidenceSlot program n vs.length hn hfit (p, k)
    (((vertexBatches n vs).map (vertexWord program n))[slot.1.val]?).bind
      (fun word => word[slot.2.val]?) = some (vs[p.val] (Fin.natAdd 8 k)) := by
  let cap := n / 24
  let b := p.val / cap
  let j := p.val % cap
  have hcap : 0 < cap := by omega
  have hp : cap * b + j = p.val := Nat.div_add_mod _ _
  have hb : b < (vertexBatches n vs).length := by
    rw [vertexBatches_length]
    exact (packedIncidenceSlot program n vs.length hn hfit (p, k)).1.isLt
  have hjcap : j < cap := Nat.mod_lt _ hcap
  have hj : j < ((vs.drop (cap * b)).take cap).length := by
    simp only [List.length_take, List.length_drop, Nat.lt_min]
    have ht := p.isLt
    exact ⟨hjcap, by omega⟩
  have hbatch := vertexBatches_getElem n vs b hb
  change (((vertexBatches n vs).map (vertexWord program n))[b]?).bind
    (fun word => word[(delimit (eDesc program)).length + 12 * j + 9 + k.val]?) = _
  rw [List.getElem?_map, List.getElem?_eq_getElem hb, hbatch]
  simp only [Option.map_some, Option.bind_some]
  rw [vertexWord_incidence program n _ j hj, List.getElem_take, List.getElem_drop]
  rw [getElem_congr_idx hp]

end Cslib.WordRAM.RegisterTrace.Jobs
