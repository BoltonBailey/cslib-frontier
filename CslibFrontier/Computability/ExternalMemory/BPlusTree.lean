/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.ExternalMemory.Oracle
public import CslibFrontier.DataStructure.BPlusTree.NodeAccess.Query
public import CslibFrontier.DataStructure.BPlusTree.NodeAccess.Range

/-!
# B+-tree page-read query-trace miss-count bounds

This file instantiates the `PFunctor.FreeM` page-read query-trace bridge of
`CslibFrontier.Computability.ExternalMemory.Oracle` with the linked-leaf B+-tree point, extremal,
neighbor, and range queries of `Cslib.DataStructure.BPlusTree.NodeAccess` on any well-formed
`BPlusTree.IsWF t tr` (`2 ≤ t`), yielding **page-read query-trace miss-count upper bounds** rather
than full bounded-internal-memory I/O realizations:

* `O(log_t N)` query-trace misses (`≤ c * (Nat.log t tr.size + 1)`) for `lookupR`, `minR`, and
  `maxR`;
* `O(log_t N)` query-trace misses (`≤ c * (Nat.log t tr.size + 2)`) for linked-leaf successor
  `succR` (at most one extra leaf page beyond the root-to-leaf search, after [Comer][Comer1979],
  Section 3, p. 130);
* `O(log_t N)` query-trace misses (`≤ c * (2 * Nat.log t tr.size + 1)`) for predecessor `predR`,
  allowing one extra descent from a saved left sibling when the target leaf has no smaller key;
* Single-descent `O(log_t N + K / t)` query-trace misses
  (`≤ c * (Nat.log t tr.size + (BPlusTree.range lo hi tr).length / (t - 1) + 2)`) for linked-leaf
  closed-interval range queries `rangeR`, matching the linked-leaf sequential-scan traversal of
  [Comer][Comer1979], Section 3, p. 130.

**Model scope:** As documented in `CslibFrontier.Computability.ExternalMemory.Oracle`, `layout`,
`addr`, and `words` are abstract caller-supplied node placement parameters (not derived from a
concrete Word-RAM serialization of `NodeView`), `PFunctor.FreeM` continuation/stack memory is not
charged against `P.memSize`, and output writes are not charged (see
`CslibFrontier.Computability.ExternalMemory.WordRAM` for bounded-register memory transcripts).
While `BPlusTree.NodeAccess.rangeR` avoids ancestor re-reads after its single root-to-leaf descent
by following horizontal leaf links, accumulated output lists in the continuation and output writes
remain uncharged.

## Main results

* `Cslib.ExternalMemory.BPlusTree.lookupR_lruIOCost_le_log`,
  `Cslib.ExternalMemory.BPlusTree.minR_lruIOCost_le_log`,
  `Cslib.ExternalMemory.BPlusTree.maxR_lruIOCost_le_log`,
  `Cslib.ExternalMemory.BPlusTree.predR_lruIOCost_le_log`,
  `Cslib.ExternalMemory.BPlusTree.succR_lruIOCost_le_log`: `O(log_t N)` B+-tree point, extremal,
  and neighbor page-read query-trace miss-count bounds.
* `Cslib.ExternalMemory.BPlusTree.rangeR_lruIOCost_le_log`,
  `Cslib.ExternalMemory.BPlusTree.rangeR_wordLayout_lruIOCost_empty_le_log`: single-descent
  `O(log_t N + K / t)` B+-tree linked-leaf range-query page-read query-trace miss-count bounds.

## References

* [A. Aggarwal and J. S. Vitter, *The Input/Output Complexity of Sorting and Related
  Problems*][AggarwalVitter1988], Sections 1–2, pp. 1116–1117.
* [D. Comer, *The Ubiquitous B-Tree*][Comer1979], Section 3 ("B-Tree Variants", "B+-Trees",
  Figure 13), pp. 129–130.
* [T. H. Cormen, C. E. Leiserson, R. L. Rivest, and C. Stein, *Introduction to Algorithms*,
  Chapter 18][CLRS2009]

The formal query-trace miss-count statements here are original to this repository, combining the
two-level demand-paging model of `CslibFrontier.Computability.ExternalMemory.Defs` with the
linked-leaf B+-tree oracle of `CslibFrontier.DataStructure.BPlusTree.NodeAccess`.
-/

public section

namespace Cslib.ExternalMemory.BPlusTree

open Cslib.DataStructure Cslib.DataStructure.BPlusTree
open Cslib.DataStructure.BPlusTree.NodeAccess

variable {α β H : Type} [LinearOrder α]

/-- **B+-tree lookup query-trace miss bound (`O(log_t N)`):** on a well-formed B+-tree of minimum
degree `t` with a caller-supplied layout of at most `c` blocks per node, the page-read query trace
of `lookupR` incurs at most `c * (Nat.log t tr.size + 1)` misses under LRU (and hence also under
the ideal cache via `idealIOCost_le_lruIOCost`), with `PFunctor.FreeM` continuation memory
uncharged against `P.memSize`; see `BPlusTree.NodeAccess.eval_lookupR` for evaluation
correctness. -/
theorem lookupR_lruIOCost_le_log (P : Params) (s₀ : LRUState P) {t fuel c : ℕ}
    {s : Store α β H} {layout : H → List ℕ} {root : H} {tr : BPlusTree α β}
    (hwf : BPlusTree.IsWF t tr) (hd : Denotes s root tr) (hf : tr.height ≤ fuel)
    (hc : ∀ h, (layout h).length ≤ c) (k : α) :
    lruIOCost P s₀ (oracleBlockTrace s layout (lookupR fuel k root)) ≤
      c * (Nat.log t tr.size + 1) :=
  (lruIOCost_oracleBlockTrace_le P s₀ s layout hc _).trans
    (Nat.mul_le_mul_left c (countQueries_lookupR_le_log hwf hd hf k))

/-- **B+-tree minimum query-trace miss bound (`O(log_t N)`):** see
`BPlusTree.NodeAccess.eval_minR` for evaluation correctness. -/
theorem minR_lruIOCost_le_log (P : Params) (s₀ : LRUState P) {t fuel c : ℕ}
    {s : Store α β H} {layout : H → List ℕ} {root : H} {tr : BPlusTree α β}
    (hwf : BPlusTree.IsWF t tr) (hd : Denotes s root tr) (hf : tr.height ≤ fuel)
    (hc : ∀ h, (layout h).length ≤ c) :
    lruIOCost P s₀ (oracleBlockTrace s layout (minR fuel root)) ≤
      c * (Nat.log t tr.size + 1) :=
  (lruIOCost_oracleBlockTrace_le P s₀ s layout hc _).trans
    (Nat.mul_le_mul_left c (countQueries_minR_le_log hwf hd hf))

/-- **B+-tree maximum query-trace miss bound (`O(log_t N)`):** see
`BPlusTree.NodeAccess.eval_maxR` for evaluation correctness. -/
theorem maxR_lruIOCost_le_log (P : Params) (s₀ : LRUState P) {t fuel c : ℕ}
    {s : Store α β H} {layout : H → List ℕ} {root : H} {tr : BPlusTree α β}
    (hwf : BPlusTree.IsWF t tr) (hd : Denotes s root tr) (hf : tr.height ≤ fuel)
    (hc : ∀ h, (layout h).length ≤ c) :
    lruIOCost P s₀ (oracleBlockTrace s layout (maxR fuel root)) ≤
      c * (Nat.log t tr.size + 1) :=
  (lruIOCost_oracleBlockTrace_le P s₀ s layout hc _).trans
    (Nat.mul_le_mul_left c (countQueries_maxR_le_log hwf hd hf))

/-- **B+-tree strict predecessor query-trace miss bound (`O(log_t N)`):** reads at most two paths
sharing the root, incurring at most `c` misses per queried page under the supplied layout
(`PFunctor.FreeM` continuation memory uncharged against `P.memSize`). -/
theorem predR_lruIOCost_le_log (P : Params) (s₀ : LRUState P) {t fuel c : ℕ}
    {s : Store α β H} {layout : H → List ℕ} {root : H} {tr : BPlusTree α β}
    (hwf : BPlusTree.IsWF t tr) (hd : Denotes s root tr)
    (hc : ∀ h, (layout h).length ≤ c) (k : α) :
    lruIOCost P s₀ (oracleBlockTrace s layout (predR fuel k root)) ≤
      c * (2 * Nat.log t tr.size + 1) :=
  (lruIOCost_oracleBlockTrace_le P s₀ s layout hc _).trans
    (Nat.mul_le_mul_left c (countQueries_predR_le_log hwf hd fuel k))

/-- **Linked-leaf B+-tree successor query-trace miss bound (`O(log_t N)`):** incurs at most
`c * (Nat.log t tr.size + 2)` misses on `oracleBlockTrace` (a single root-to-leaf descent plus at
most one linked sibling leaf, with continuation memory uncharged against `P.memSize`); see
`BPlusTree.NodeAccess.eval_succR` for evaluation correctness. -/
theorem succR_lruIOCost_le_log (P : Params) (s₀ : LRUState P) {t fuel c : ℕ}
    {s : Store α β H} {layout : H → List ℕ} {root : H} {tr : BPlusTree α β}
    (hwf : BPlusTree.IsWF t tr) (hd : Denotes s root tr) (hf : tr.height + 1 ≤ fuel)
    (hc : ∀ h, (layout h).length ≤ c) (k : α) :
    lruIOCost P s₀ (oracleBlockTrace s layout (succR fuel k root)) ≤
      c * (Nat.log t tr.size + 2) :=
  (lruIOCost_oracleBlockTrace_le P s₀ s layout hc _).trans
    (Nat.mul_le_mul_left c (countQueries_succR_le_log hwf hd hf k))

/-- **Linked-leaf B+-tree range query-trace miss bound (`O(log_t N + K / t)`):** on a well-formed
B+-tree of minimum degree `t ≥ 2` with a caller-supplied layout of at most `c` blocks per node, the
page-read query trace of `rangeR` incurs at most
`c * (Nat.log t tr.size + (BPlusTree.range lo hi tr).length / (t - 1) + 2)` misses under LRU (and
hence also under the ideal cache). Note that `PFunctor.FreeM` continuation memory is not charged
against `P.memSize` and output writes are not charged; see `BPlusTree.NodeAccess.eval_rangeR` for
evaluation correctness. -/
theorem rangeR_lruIOCost_le_log (P : Params) (s₀ : LRUState P) {t heightFuel leafFuel c : ℕ}
    {s : Store α β H} {layout : H → List ℕ} {root : H} {tr : BPlusTree α β}
    (hwf : BPlusTree.IsWF t tr) (hd : Denotes s root tr)
    (hh : tr.height ≤ heightFuel) (hl : tr.leaves.length - 1 ≤ leafFuel)
    (hc : ∀ h, (layout h).length ≤ c) (lo hi : α) :
    lruIOCost P s₀ (oracleBlockTrace s layout (rangeR heightFuel leafFuel lo hi root)) ≤
      c * (Nat.log t tr.size + (BPlusTree.range lo hi tr).length / (t - 1) + 2) :=
  (lruIOCost_oracleBlockTrace_le P s₀ s layout hc _).trans
    (Nat.mul_le_mul_left c (countQueries_rangeR_le_log hwf hd hh hl lo hi))

/-- **Word-layout aligned linked-leaf B+-tree range query-trace miss bound
(`O(log_t N + K / t)`):** given caller-supplied `B`-aligned node addresses (`P.blockSize ∣ addr h`)
and abstract per-node word-size bounds `words h ≤ c * B` (not derived from a concrete Word-RAM
serialization of `NodeView`), scanning `[addr h, addr h + words h)` per queried page in
`wordLayoutBlockTrace` incurs at most
`c * (Nat.log t tr.size + (BPlusTree.range lo hi tr).length / (t - 1) + 2)` misses under LRU (and
hence under the ideal cache) from an empty initial cache (`∅`) for every `M ≥ B` (including
`M = B`). Note that `PFunctor.FreeM` continuation memory is not charged against `P.memSize` and
output writes are not charged. -/
theorem rangeR_wordLayout_lruIOCost_empty_le_log (P : Params) {t heightFuel leafFuel c : ℕ}
    {s : Store α β H} {addr words : H → ℕ} {root : H} {tr : BPlusTree α β}
    (hwf : BPlusTree.IsWF t tr) (hd : Denotes s root tr)
    (hh : tr.height ≤ heightFuel) (hl : tr.leaves.length - 1 ≤ leafFuel)
    (hdvd : ∀ h, P.blockSize ∣ addr h) (hwords : ∀ h, words h ≤ c * P.blockSize) (lo hi : α) :
    lruIOCost P ∅
        (wordLayoutBlockTrace P.blockSize s addr words (rangeR heightFuel leafFuel lo hi root)) ≤
      c * (Nat.log t tr.size + (BPlusTree.range lo hi tr).length / (t - 1) + 2) :=
  (lruIOCost_wordLayoutBlockTrace_empty_le_of_dvd P s addr words hdvd hwords _).trans
    (Nat.mul_le_mul_left c (countQueries_rangeR_le_log hwf hd hh hl lo hi))

end Cslib.ExternalMemory.BPlusTree
