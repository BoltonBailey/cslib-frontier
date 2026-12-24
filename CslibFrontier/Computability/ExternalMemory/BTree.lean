/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.ExternalMemory.Oracle
public import CslibFrontier.DataStructure.BTree.NodeAccess.Query
public import CslibFrontier.DataStructure.BTree.NodeAccess.Range

/-!
# B-tree page-read query-trace miss-count bounds

This file instantiates the `PFunctor.FreeM` page-read query-trace bridge of
`CslibFrontier.Computability.ExternalMemory.Oracle` with the classic B-tree point and range queries
of `Cslib.DataStructure.BTree.NodeAccess` on any well-formed `BTree.IsWF t tr` (`2 ≤ t`), yielding
**page-read query-trace miss-count upper bounds** rather than full bounded-internal-memory I/O
realizations:

* `O(log_t N)` query-trace misses (`≤ c * (Nat.log t ((tr.size + 1) / 2) + 1)`) for `lookupR`,
  `minR`, `maxR`, and order-statistic `rankR`;
* `O(log_t N + K / t)` query-trace misses
  (`≤ c * (2 * (Nat.log t ((tr.size + 1) / 2) + 1) + (BTree.range lo hi tr).length / (t - 1))`)
  for closed-interval range queries `rangeR`.

**Model scope:** As documented in `CslibFrontier.Computability.ExternalMemory.Oracle`, `layout`,
`addr`, and `words` are abstract caller-supplied node placement parameters (not derived from a
concrete Word-RAM serialization of `NodeView`), `PFunctor.FreeM` continuation/stack memory is not
charged against `P.memSize`, and output writes are not charged. In particular,
`BTree.NodeAccess.rangeR` (`rangeScan`) reads each visited node once and retains `O(tr.height)`
partially scanned ancestor pages plus accumulated output lists inside the uncharged
`PFunctor.FreeM` continuation, so its leading constant `1` on
`(BTree.range lo hi tr).length / (t - 1)` holds without ancestor re-reads only because those
ancestor pages live in the uncharged continuation rather than in a true `M = B` cache with `O(1)`
registers (see `CslibFrontier.Computability.ExternalMemory.WordRAM` for bounded-register memory
transcripts).

## Main results

* `Cslib.ExternalMemory.lookupR_lruIOCost_le_log`,
  `Cslib.ExternalMemory.minR_lruIOCost_le_log`, `Cslib.ExternalMemory.maxR_lruIOCost_le_log`,
  `Cslib.ExternalMemory.rankR_lruIOCost_le_log`: `O(log_t N)` B-tree point-query page-read
  query-trace miss-count bounds.
* `Cslib.ExternalMemory.rangeR_lruIOCost_le_log`,
  `Cslib.ExternalMemory.rangeR_wordLayout_lruIOCost_empty_le_log`: `O(log_t N + K / t)` B-tree
  range-query page-read query-trace miss-count bounds.

## References

* [A. Aggarwal and J. S. Vitter, *The Input/Output Complexity of Sorting and Related
  Problems*][AggarwalVitter1988], Sections 1–2, pp. 1116–1117.
* [R. Bayer and E. McCreight, *Organization and Maintenance of Large Ordered
  Indexes*][BayerMcCreight1972]
* [T. H. Cormen, C. E. Leiserson, R. L. Rivest, and C. Stein, *Introduction to Algorithms*,
  Chapter 18][CLRS2009]
-/

public section

namespace Cslib.ExternalMemory

open Cslib.DataStructure Cslib.DataStructure.BTree Cslib.DataStructure.BTree.NodeAccess

section BTreeClients

variable {α β H : Type} [LinearOrder α]

/-- **B-tree lookup query-trace miss bound (`O(log_t N)`):** on a well-formed B-tree of minimum
degree `t` with a caller-supplied layout of at most `c` blocks per node, the page-read query trace
of `lookupR` incurs at most `c * (Nat.log t ((tr.size + 1) / 2) + 1)` misses under LRU (and hence
also under the ideal cache via `idealIOCost_le_lruIOCost`), with `PFunctor.FreeM` continuation
memory uncharged against `P.memSize`; see `BTree.NodeAccess.eval_lookupR` for evaluation
correctness. -/
theorem lookupR_lruIOCost_le_log (P : Params) (s₀ : LRUState P) {t fuel c : ℕ}
    {s : Store α β H} {layout : H → List ℕ} {root : Option H} {tr : BTree α β}
    (hwf : BTree.IsWF t tr) (hd : Denotes s root tr) (hf : tr.height ≤ fuel)
    (hc : ∀ h, (layout h).length ≤ c) (k : α) :
    lruIOCost P s₀ (oracleBlockTrace s layout (lookupR fuel k root)) ≤
      c * (Nat.log t ((tr.size + 1) / 2) + 1) :=
  (lruIOCost_oracleBlockTrace_le P s₀ s layout hc _).trans
    (Nat.mul_le_mul_left c (countQueries_lookupR_le_log hwf hd hf k))

/-- **B-tree minimum query-trace miss bound (`O(log_t N)`):** see
`BTree.NodeAccess.eval_minR` for evaluation correctness. -/
theorem minR_lruIOCost_le_log (P : Params) (s₀ : LRUState P) {t fuel c : ℕ}
    {s : Store α β H} {layout : H → List ℕ} {root : Option H} {tr : BTree α β}
    (hwf : BTree.IsWF t tr) (hd : Denotes s root tr) (hf : tr.height ≤ fuel)
    (hc : ∀ h, (layout h).length ≤ c) :
    lruIOCost P s₀ (oracleBlockTrace s layout (minR fuel root)) ≤
      c * (Nat.log t ((tr.size + 1) / 2) + 1) :=
  (lruIOCost_oracleBlockTrace_le P s₀ s layout hc _).trans
    (Nat.mul_le_mul_left c (countQueries_minR_le_log hwf hd hf))

/-- **B-tree maximum query-trace miss bound (`O(log_t N)`):** see
`BTree.NodeAccess.eval_maxR` for evaluation correctness. -/
theorem maxR_lruIOCost_le_log (P : Params) (s₀ : LRUState P) {t fuel c : ℕ}
    {s : Store α β H} {layout : H → List ℕ} {root : Option H} {tr : BTree α β}
    (hwf : BTree.IsWF t tr) (hd : Denotes s root tr) (hf : tr.height ≤ fuel)
    (hc : ∀ h, (layout h).length ≤ c) :
    lruIOCost P s₀ (oracleBlockTrace s layout (maxR fuel root)) ≤
      c * (Nat.log t ((tr.size + 1) / 2) + 1) :=
  (lruIOCost_oracleBlockTrace_le P s₀ s layout hc _).trans
    (Nat.mul_le_mul_left c (countQueries_maxR_le_log hwf hd hf))

/-- **Order-statistic B-tree rank query-trace miss bound (`O(log_t N)`):** see
`BTree.NodeAccess.eval_rankR` for evaluation correctness. -/
theorem rankR_lruIOCost_le_log (P : Params) (s₀ : LRUState P) {t fuel c : ℕ}
    {s : RankedStore α β H} {layout : H → List ℕ} {root : Option H} {tr : BTree α β}
    (hwf : BTree.IsWF t tr) (hd : DenotesRanked s root tr) (hf : tr.height ≤ fuel)
    (hc : ∀ h, (layout h).length ≤ c) (k : α) :
    lruIOCost P s₀ (oracleBlockTrace s layout (rankR fuel k root)) ≤
      c * (Nat.log t ((tr.size + 1) / 2) + 1) :=
  (lruIOCost_oracleBlockTrace_le P s₀ s layout hc _).trans
    (Nat.mul_le_mul_left c (countQueries_rankR_le_log hwf hd hf k))

/-- **B-tree range query-trace miss bound (`O(log_t N + K / t)`):** on a well-formed B-tree of
minimum degree `t ≥ 2` with a caller-supplied layout of at most `c` blocks per node, the page-read
query trace of `rangeR` incurs at most
`c * (2 * (Nat.log t ((tr.size + 1) / 2) + 1) + (BTree.range lo hi tr).length / (t - 1))` misses
under LRU (and hence also under the ideal cache). Note that `rangeR` retains `O(tr.height)`
partially scanned ancestor pages and accumulated output lists in the uncharged `PFunctor.FreeM`
continuation (uncharged against `P.memSize`, avoiding ancestor re-reads), and output writes are not
charged; see `BTree.NodeAccess.eval_rangeR` for evaluation correctness. -/
theorem rangeR_lruIOCost_le_log (P : Params) (s₀ : LRUState P) {t fuel c : ℕ}
    {s : Store α β H} {layout : H → List ℕ} {root : Option H} {tr : BTree α β}
    (hwf : BTree.IsWF t tr) (hd : Denotes s root tr) (hf : tr.height ≤ fuel)
    (hc : ∀ h, (layout h).length ≤ c) (lo hi : α) :
    lruIOCost P s₀ (oracleBlockTrace s layout (rangeR fuel lo hi root)) ≤
      c * (2 * (Nat.log t ((tr.size + 1) / 2) + 1) + (BTree.range lo hi tr).length / (t - 1)) :=
  (lruIOCost_oracleBlockTrace_le P s₀ s layout hc _).trans
    (Nat.mul_le_mul_left c (countQueries_rangeR_div_le_log hwf hd hf lo hi))

/-- **Word-layout aligned B-tree range query-trace miss bound (`O(log_t N + K / t)`):**
given caller-supplied `B`-aligned node addresses (`P.blockSize ∣ addr h`) and abstract per-node
word-size bounds `words h ≤ c * B` (not derived from a concrete Word-RAM serialization of
`NodeView`), scanning `[addr h, addr h + words h)` per queried node in `wordLayoutBlockTrace`
incurs at most
`c * (2 * (Nat.log t ((tr.size + 1) / 2) + 1) + (BTree.range lo hi tr).length / (t - 1))` misses
under LRU (and hence under the ideal cache) from an empty initial cache (`∅`) for every `M ≥ B`.
As in `rangeR_lruIOCost_le_log`, `O(tr.height)` ancestor pages reside in the uncharged
`PFunctor.FreeM` continuation rather than in `P.memSize`, and output writes are not charged. -/
theorem rangeR_wordLayout_lruIOCost_empty_le_log (P : Params) {t fuel c : ℕ}
    {s : Store α β H} {addr words : H → ℕ} {root : Option H} {tr : BTree α β}
    (hwf : BTree.IsWF t tr) (hd : Denotes s root tr) (hf : tr.height ≤ fuel)
    (hdvd : ∀ h, P.blockSize ∣ addr h) (hwords : ∀ h, words h ≤ c * P.blockSize) (lo hi : α) :
    lruIOCost P ∅ (wordLayoutBlockTrace P.blockSize s addr words (rangeR fuel lo hi root)) ≤
      c * (2 * (Nat.log t ((tr.size + 1) / 2) + 1) + (BTree.range lo hi tr).length / (t - 1)) :=
  (lruIOCost_wordLayoutBlockTrace_empty_le_of_dvd P s addr words hdvd hwords _).trans
    (Nat.mul_le_mul_left c (countQueries_rangeR_div_le_log hwf hd hf lo hi))

end BTreeClients

end Cslib.ExternalMemory
