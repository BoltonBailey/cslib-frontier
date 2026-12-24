/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.ExternalMemory.Defs
public import CslibFrontier.Foundations.Data.PFunctor.Free.Eval
import CslibFrontier.Foundations.Data.List.SumBounds
import Mathlib.Algebra.Order.Group.Nat

/-!
# Page-read query-trace miss-count bounds for `PFunctor.FreeM` oracles

This file maps the page-read query transcript of a stateless `PFunctor.FreeM` oracle computation
(such as `Cslib.DataStructure.BTree.NodeAccess` and `Cslib.DataStructure.BPlusTree.NodeAccess`)
into the two-level `(M, B)` demand-paging miss-count model of
`CslibFrontier.Computability.ExternalMemory.Defs`, establishing **page-read query-trace miss-count
upper bounds** rather than full bounded-internal-memory I/O realizations:

* **Model scope (uncharged continuation memory and output writes):** `oracleBlockTrace` and
  `wordLayoutBlockTrace` charge only the oracle page reads emitted in `queryTrace s prog`. State
  held inside `PFunctor.FreeM` continuations or recursion frames (such as partially scanned pages
  or intermediate list accumulators) is **not** charged against internal memory `P.memSize`, and
  output writes are **not** charged. For executions that account for bounded registers and every
  read/write memory probe, see `CslibFrontier.Computability.ExternalMemory.WordRAM`.
* **Query transcripts (`queryTrace`):** every `PFunctor.FreeM` computation `prog` evaluated against
  a stateless oracle `s` emits an exact sequence `queryTrace s prog` of queried handles whose
  length equals `PFunctor.FreeM.countQueries s prog`.
* **Abstract caller-supplied block-layout and word-layout traces (`oracleBlockTrace`,
  `wordLayoutBlockTrace`):**
  * Given any caller-supplied block layout `layout : H → List ℕ` where each handle is assigned at
    most `c` blocks (`∀ h, (layout h).length ≤ c`), `lruIOCost` (and hence `idealIOCost` via
    `idealIOCost_le_lruIOCost`) on `oracleBlockTrace` is at most `c * countQueries s prog` for
    every `(M, B)` configuration and initial cache `s₀`.
  * Given any caller-supplied contiguous word placement `addr words : H → ℕ` reading
    `[addr h, addr h + words h)` per queried handle with abstract per-handle word-size bound
    `words h ≤ c * B`, empty-cache `lruIOCost` (and hence `idealIOCost`) on `wordLayoutBlockTrace`
    for any `M ≥ B` is at most `c * countQueries s prog` when nodes are block-aligned
    (`B ∣ addr h`), and at most `(c + 1) * countQueries s prog` in general. Note that `layout`,
    `addr`, and `words` are abstract caller-supplied parameters rather than derived from a concrete
    Word-RAM page serialization (in particular, the parametric theorems admit degenerate choices
    such as `layout := fun _ => []` or `words := fun _ => 0`).

## Main definitions

* `Cslib.ExternalMemory.queryTrace`: exact sequence of handles queried by a `PFunctor.FreeM`
  computation against an oracle.
* `Cslib.ExternalMemory.oracleBlockTrace`: page-read query-trace block sequence induced by a
  caller-supplied per-handle block list layout `layout : H → List ℕ` (excluding continuation memory
  and output writes).
* `Cslib.ExternalMemory.wordLayoutBlockTrace`: page-read query-trace block sequence induced by a
  caller-supplied contiguous word-address node placement `addr words : H → ℕ` (excluding
  continuation memory and output writes).

## Main results

* `Cslib.ExternalMemory.length_queryTrace`: `(queryTrace oracle p).length = countQueries oracle p`.
* `Cslib.ExternalMemory.lruIOCost_oracleBlockTrace_le`: `≤ c * countQueries` LRU query-trace
  miss-count bound for caller-supplied `c`-block layouts.
* `Cslib.ExternalMemory.lruIOCost_wordLayoutBlockTrace_empty_le_of_dvd`,
  `Cslib.ExternalMemory.lruIOCost_wordLayoutBlockTrace_empty_le`: empty-cache word-layout
  query-trace miss-count bounds (aligned `c * countQueries`, unaligned `(c + 1) * countQueries`).

## References

* [A. Aggarwal and J. S. Vitter, *The Input/Output Complexity of Sorting and Related
  Problems*][AggarwalVitter1988], Sections 1–2, pp. 1116–1117.
-/

public section

universe uA uB u

namespace Cslib.ExternalMemory

open PFunctor.FreeM Cslib.DataStructure.Paging

/-! ### Query transcripts for `PFunctor.FreeM` -/

/-- Exact list of oracle queries issued by a `PFunctor.FreeM` computation along the path determined
by `oracle`. -/
@[expose] def queryTrace {Q : PFunctor.{uA, uB}} {γ : Type u}
    (oracle : (a : Q.A) → Q.B a) : Q.FreeM γ → List Q.A
  | .pure _ => []
  | .liftBind q cont => q :: queryTrace oracle (cont (oracle q))

@[simp] theorem queryTrace_pure {Q : PFunctor.{uA, uB}} {γ : Type u}
    (oracle : (a : Q.A) → Q.B a) (x : γ) :
    queryTrace oracle (pure x : Q.FreeM γ) = [] := rfl

@[simp] theorem queryTrace_lift {Q : PFunctor.{uA, uB}}
    (oracle : (a : Q.A) → Q.B a) (q : Q.A) :
    queryTrace oracle (PFunctor.FreeM.lift (P := Q) q) = [q] := rfl

@[simp] theorem queryTrace_bind {Q : PFunctor.{uA, uB}} {α γ : Type u}
    (oracle : (a : Q.A) → Q.B a) (p : Q.FreeM α) (f : α → Q.FreeM γ) :
    queryTrace oracle (p >>= f) =
      queryTrace oracle p ++ queryTrace oracle (f (PFunctor.FreeM.eval oracle p)) := by
  induction p using PFunctor.FreeM.recOn with
  | pure x =>
    simp only [← PFunctor.FreeM.bind_eq_bind, PFunctor.FreeM.bind, queryTrace,
      PFunctor.FreeM.eval, List.nil_append]
  | liftBind q cont ih =>
    change q :: queryTrace oracle (cont (oracle q) >>= f) =
      (q :: queryTrace oracle (cont (oracle q))) ++
        queryTrace oracle (f (PFunctor.FreeM.eval oracle (cont (oracle q))))
    rw [ih (oracle q), List.cons_append]

@[simp] theorem queryTrace_map {Q : PFunctor.{uA, uB}} {α γ : Type u}
    (oracle : (a : Q.A) → Q.B a) (f : α → γ) (p : Q.FreeM α) :
    queryTrace oracle (f <$> p) = queryTrace oracle p := by
  induction p using PFunctor.FreeM.recOn with
  | pure _ => rfl
  | liftBind q cont ih =>
    change q :: queryTrace oracle (f <$> cont (oracle q)) =
      q :: queryTrace oracle (cont (oracle q))
    rw [ih (oracle q)]

/-- The number of queried handles in `queryTrace` equals `PFunctor.FreeM.countQueries`. -/
@[simp] theorem length_queryTrace {Q : PFunctor.{uA, uB}} {γ : Type u}
    (oracle : (a : Q.A) → Q.B a) (p : Q.FreeM γ) :
    (queryTrace oracle p).length = countQueries oracle p := by
  induction p using PFunctor.FreeM.recOn with
  | pure _ => rfl
  | liftBind q cont ih =>
    simp only [queryTrace, countQueries, List.length_cons, ih (oracle q), Nat.add_comm]

/-! ### Block-layout and word-layout external-memory bridges -/

/-- Page-read query-trace block-request sequence induced by running a node-access oracle program
`prog` against `s`, when reading handle `h : H` accesses the blocks in the caller-supplied list
`layout h`. Only oracle page reads in `queryTrace s prog` are recorded (`PFunctor.FreeM`
continuation/stack memory is not charged against `P.memSize` and output writes are not charged). -/
@[expose] def oracleBlockTrace {H V γ : Type} (s : H → V) (layout : H → List ℕ)
    (prog : (PFunctor.mk H fun _ => V).FreeM γ) : List ℕ :=
  (queryTrace s prog).flatMap layout

/-- Page-read query-trace block-request sequence induced by a caller-supplied contiguous word-level
placement of nodes: reading handle `h : H` scans the `words h` consecutive words starting at word
address `addr h`. Note that `addr` and `words` are abstract caller-supplied functions rather than
derived from a concrete Word-RAM page serialization, and `PFunctor.FreeM` continuation/stack memory
and output writes are not charged. -/
@[expose] def wordLayoutBlockTrace {H V γ : Type} (blockSize : ℕ) (s : H → V)
    (addr words : H → ℕ) (prog : (PFunctor.mk H fun _ => V).FreeM γ) : List ℕ :=
  oracleBlockTrace s (fun h => contiguousBlocks blockSize (addr h) (words h)) prog

private theorem length_flatMap_le_mul {α β : Type*} (xs : List α) (f : α → List β) {c : ℕ}
    (hf : ∀ x ∈ xs, (f x).length ≤ c) :
    (xs.flatMap f).length ≤ c * xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.mul_succ]
    have h1 := hf x List.mem_cons_self
    have h2 := ih fun y hy => hf y (List.mem_cons_of_mem x hy)
    omega

/-- Page-read query-trace miss-count bound: if every node handle is assigned at most `c` blocks
(`(layout h).length ≤ c`), then `lruIOCost` on `oracleBlockTrace` is at most
`c * countQueries s prog` from any initial cache `s₀` (`PFunctor.FreeM` continuation memory and
output writes are not charged). -/
theorem lruIOCost_oracleBlockTrace_le {H V γ : Type} (P : Params) (s₀ : LRUState P) (s : H → V)
    (layout : H → List ℕ) {c : ℕ} (hc : ∀ h, (layout h).length ≤ c)
    (prog : (PFunctor.mk H fun _ => V).FreeM γ) :
    lruIOCost P s₀ (oracleBlockTrace s layout prog) ≤ c * countQueries s prog := by
  refine (lruIOCost_le_length P s₀ _).trans ?_
  rw [← length_queryTrace s prog]
  exact length_flatMap_le_mul _ layout fun h _ => hc h

private theorem ceilDiv_mul_le {B c w : ℕ} (hB : 0 < B) (hw : w ≤ c * B) :
    (w + B - 1) / B ≤ c := by
  refine (Nat.div_le_iff_le_mul_add_pred hB).mpr ?_
  rw [Nat.mul_comm] at hw
  omega

private theorem lruIOCost_wordLayoutBlockTrace_empty_le_of_bound {H V γ : Type} (P : Params)
    (s : H → V) (addr words : H → ℕ) {k : ℕ}
    (hk : ∀ h, lruFaults 1 [] (contiguousBlocks P.blockSize (addr h) (words h)) ≤ k)
    (prog : (PFunctor.mk H fun _ => V).FreeM γ) :
    lruIOCost P ∅ (wordLayoutBlockTrace P.blockSize s addr words prog) ≤
      k * countQueries s prog := by
  rw [lruIOCost_empty, wordLayoutBlockTrace, oracleBlockTrace]
  refine (lruFaults_empty_mono_cap P.cacheBlocks_pos _).trans ?_
  refine (lruFaults_one_flatMap_le _ _).trans ?_
  rw [← length_queryTrace s prog, Nat.mul_comm]
  exact List.sum_map_le_length_mul fun h _ => hk h

/-- Word-layout block-aligned query-trace miss-count bound: if every handle starts at a `B`-aligned
word address (`P.blockSize ∣ addr h`) and has abstract caller-supplied word size `words h ≤ c * B`,
then for any `M ≥ B`, LRU from an empty initial cache `∅` (and hence the ideal cache) incurs at
most `c * countQueries s prog` misses on `wordLayoutBlockTrace` (`PFunctor.FreeM` continuation
memory is not charged against `P.memSize`, and output writes are not charged). -/
theorem lruIOCost_wordLayoutBlockTrace_empty_le_of_dvd {H V γ : Type} (P : Params) (s : H → V)
    (addr words : H → ℕ) {c : ℕ} (hdvd : ∀ h, P.blockSize ∣ addr h)
    (hwords : ∀ h, words h ≤ c * P.blockSize) (prog : (PFunctor.mk H fun _ => V).FreeM γ) :
    lruIOCost P ∅ (wordLayoutBlockTrace P.blockSize s addr words prog) ≤
      c * countQueries s prog := by
  refine lruIOCost_wordLayoutBlockTrace_empty_le_of_bound P s addr words (fun h => ?_) prog
  let P1 : Params := ⟨P.blockSize, P.blockSize, P.blockSize_pos, le_rfl⟩
  have h1 := lruIOCost_empty_contiguousBlocks_of_dvd P1 (hdvd h) (words h)
  rw [lruIOCost_empty, show P1.cacheBlocks = 1 from Nat.div_self P.blockSize_pos] at h1
  exact h1.le.trans (ceilDiv_mul_le P.blockSize_pos (hwords h))

/-- Word-layout unaligned query-trace miss-count bound: if every handle has abstract caller-supplied
word size `words h ≤ c * B` without requiring block alignment, LRU from an empty initial cache `∅`
(and hence the ideal cache) incurs at most `(c + 1) * countQueries s prog` misses on
`wordLayoutBlockTrace` (`PFunctor.FreeM` continuation memory is not charged against `P.memSize`,
and output writes are not charged). -/
theorem lruIOCost_wordLayoutBlockTrace_empty_le {H V γ : Type} (P : Params) (s : H → V)
    (addr words : H → ℕ) {c : ℕ} (hwords : ∀ h, words h ≤ c * P.blockSize)
    (prog : (PFunctor.mk H fun _ => V).FreeM γ) :
    lruIOCost P ∅ (wordLayoutBlockTrace P.blockSize s addr words prog) ≤
      (c + 1) * countQueries s prog := by
  refine lruIOCost_wordLayoutBlockTrace_empty_le_of_bound P s addr words (fun h => ?_) prog
  let P1 : Params := ⟨P.blockSize, P.blockSize, P.blockSize_pos, le_rfl⟩
  have h1 := lruIOCost_empty_contiguousBlocks_le P1 (addr h) (words h)
  rw [lruIOCost_empty, show P1.cacheBlocks = 1 from Nat.div_self P.blockSize_pos] at h1
  exact h1.trans (Nat.add_le_add_right (ceilDiv_mul_le P.blockSize_pos (hwords h)) 1)

end Cslib.ExternalMemory
