/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Paging.ResourceAugmentation
public import Mathlib.Data.ENat.Basic
import Mathlib.Data.ENat.Lattice
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Two-level external-memory and ideal-cache demand-paging models

This file defines two-level `(M, B)` external-memory parameters (after
[Aggarwal and Vitter][AggarwalVitter1988], Sections 1–2, pp. 1116–1117, specialized to single-block
transfers `P = 1`) and ideal-cache / LRU block-miss costs (after
[Frigo, Leiserson, Prokop, and Ramachandran][FrigoLeisersonProkopRamachandran1999], Section 1,
Figure 1, using `(M, B)` in place of `(Z, L)`) by reusing
`Cslib.DataStructure.Paging.problem ℕ (M / B)` directly:

* A memory hierarchy configuration `P : Params` specifies internal memory capacity `M = P.memSize`
  words and transfer block (cache line) size `B = P.blockSize` words with `0 < B ≤ M`, so fast
  memory holds `P.cacheBlocks = M / B ≥ 1` blocks.
* Each word address `addr : ℕ` maps to its fixed aligned block index `blockOf B addr = addr / B`.
* Serving a block-request sequence `reqs : List ℕ` from an initial cached block set `s₀ : Finset ℕ`
  corresponds to a `ValidSchedule` of `P.pagingProblem := Paging.problem ℕ P.cacheBlocks`, charging
  `1` I/O (block transfer of `B` words) per cache miss and `0` per hit.
* `idealIOCost P s₀ reqs : ℕ∞` is the optimal offline I/O cost over all valid schedules of
  `P.pagingProblem` from a valid initial cache `s₀` (and `⊤` when `¬ ValidCache P.cacheBlocks s₀`),
  while `lruIOCost` evaluates the online policy from an explicit `LRUState P` carrying the
  resident blocks in most-recently-used first order.

### Model boundaries

This model captures two-level fixed-block demand-paging miss counts (`P = 1`, `1` per miss, `0`
per hit): it does **not** charge separate dirty write-backs on evictions, does **not** model
explicit-DAM block repacking or arbitrary non-aligned disk transfers, and makes no regularity,
associativity-hashing, or multilevel-hierarchy claims.

## Main definitions

* `Cslib.ExternalMemory.Params`: `(M, B)` external-memory parameters with `0 < B ≤ M`, derived
  block capacity `Params.cacheBlocks`, doubled-memory parameters `Params.doubleMem`, and paging
  instance `Params.pagingProblem`.
* `Cslib.ExternalMemory.blockOf`, `Cslib.ExternalMemory.contiguousBlocks`: word-to-block mapping
  and the block sequence of a contiguous word range `[base, base + len)`.
* `Cslib.ExternalMemory.idealIOCost`, `Cslib.ExternalMemory.lruIOCost`: ideal-cache (optimal
  offline) and LRU block I/O counts.

## Main results

* `exists_validSchedule_idealIOCost`, `idealIOCost_le_of_validSchedule`, `idealIOCost_le_strategy`,
  `idealIOCost_eq_top_iff`: attainment, universal optimality, and feasibility characterization of
  `idealIOCost`.
* `idealIOCost_le_length`, `card_sdiff_le_idealIOCost`, `card_toFinset_le_idealIOCost_empty`:
  upper length bound and cold-miss lower bound.
* `idealIOCost_anti_init`, `idealIOCost_mono_cacheBlocks`, `idealIOCost_append_le`: monotonicity in
  initial cache and cache capacity, and concatenation subadditivity.
* `lruIOCost_empty_le_length_destutter`: run-compressed I/O upper bound valid for every `M ≥ B`.
* `lruIOCost_empty_of_pairwise_le`, `idealIOCost_empty_of_pairwise_le`: exact optimality of LRU
  (and exact equality with distinct-block count) on monotone non-decreasing block sequences.
* `card_toFinset_contiguousBlocks_eq_of_pos`, `lruIOCost_empty_contiguousBlocks_le`,
  `lruIOCost_empty_contiguousBlocks_of_dvd`: at most `⌈len / B⌉ + 1` transfers for a contiguous
  scan and exactly `⌈len / B⌉` for a block-aligned scan.

## References

* [A. Aggarwal and J. S. Vitter, *The Input/Output Complexity of Sorting and Related
  Problems*][AggarwalVitter1988], Sections 1–2, pp. 1116–1117.
* [M. Frigo, C. E. Leiserson, H. Prokop, and S. Ramachandran, *Cache-Oblivious
  Algorithms*][FrigoLeisersonProkopRamachandran1999], Section 1 ("Introduction"), Figure 1.
* [D. D. Sleator and R. E. Tarjan, *Amortized Efficiency of List Update and Paging
  Rules*][SleatorTarjan1985], Section 4 ("Paging"), Theorem 6, pp. 207–208.
-/

public section

namespace Cslib.ExternalMemory

open Cslib.DataStructure.Online Cslib.DataStructure.Paging

/-! ### Machine parameters and block addressing -/

/-- Parameters of a two-level external-memory (Aggarwal–Vitter DAM) or ideal-cache machine:
internal memory holds `memSize` words (`M`), partitioned into blocks of `blockSize` words (`B`),
with `0 < B ≤ M` so fast memory holds at least one full block (`M / B ≥ 1`). -/
structure Params where
  /-- Capacity of internal (fast) memory in words (`M`). -/
  memSize : ℕ
  /-- Size of each transfer block (cache line) in words (`B`). -/
  blockSize : ℕ
  /-- Each block holds at least one word (`0 < B`). -/
  blockSize_pos : 0 < blockSize
  /-- Fast memory holds at least one full block (`B ≤ M`). -/
  blockSize_le_memSize : blockSize ≤ memSize
  deriving DecidableEq

namespace Params

/-- Number of full blocks fitting simultaneously in fast memory (`M / B`). -/
@[expose] def cacheBlocks (P : Params) : ℕ :=
  P.memSize / P.blockSize

/-- Fast memory always holds at least one block (`0 < M / B`). -/
theorem cacheBlocks_pos (P : Params) : 0 < P.cacheBlocks :=
  Nat.div_pos P.blockSize_le_memSize P.blockSize_pos

/-- Machine parameters with doubled fast-memory capacity `(2 * M, B)` and unchanged block size,
used in the `2×` LRU-vs-ideal-cache replacement competitiveness lemma (after
[FrigoLeisersonProkopRamachandran1999], Section 6, Lemma 12). -/
@[expose] def doubleMem (P : Params) : Params where
  memSize := 2 * P.memSize
  blockSize := P.blockSize
  blockSize_pos := P.blockSize_pos
  blockSize_le_memSize := P.blockSize_le_memSize.trans (by omega)

/-- Doubling word capacity at fixed block size at least doubles the block capacity:
`2 * (M / B) ≤ (2 * M) / B`. -/
theorem two_mul_cacheBlocks_le_doubleMem (P : Params) :
    2 * P.cacheBlocks ≤ P.doubleMem.cacheBlocks := by
  unfold cacheBlocks doubleMem
  dsimp only
  refine (Nat.le_div_iff_mul_le P.blockSize_pos).mpr ?_
  have hdiv : P.memSize / P.blockSize * P.blockSize ≤ P.memSize :=
    Nat.div_mul_le_self P.memSize P.blockSize
  calc 2 * (P.memSize / P.blockSize) * P.blockSize
      = 2 * (P.memSize / P.blockSize * P.blockSize) := by rw [Nat.mul_assoc]
    _ ≤ 2 * P.memSize := Nat.mul_le_mul_left 2 hdiv

/-- Underlying demand-paging problem over block indices `ℕ` with cache capacity `P.cacheBlocks`. -/
abbrev pagingProblem (P : Params) : Problem :=
  problem ℕ P.cacheBlocks

end Params

/-- Block index containing word address `addr` for block size `blockSize` (`addr / blockSize`). -/
@[expose] def blockOf (blockSize addr : ℕ) : ℕ :=
  addr / blockSize

/-- Sequence of block indices visited by scanning the `len` consecutive word addresses
`base, base + 1, …, base + len - 1` under block size `blockSize`. -/
@[expose] def contiguousBlocks (blockSize base len : ℕ) : List ℕ :=
  (List.range len).map fun i => blockOf blockSize (base + i)

/-! ### Ideal-cache and LRU block I/O costs -/

/-- Ideal-cache (optimal offline) block I/O count for parameters `P`, initial cached block set
`s₀`, and block-request sequence `reqs`: the minimum `scheduleCost` over all valid demand-paging
schedules of `P.pagingProblem` from a valid initial cache `s₀`, or `⊤` when
`¬ ValidCache P.cacheBlocks s₀`. -/
noncomputable def idealIOCost (P : Params) (s₀ : Finset ℕ) (reqs : List ℕ) : ℕ∞ :=
  ⨅ (_ : ValidCache P.cacheBlocks s₀) (states : List (Finset ℕ))
    (_ : P.pagingProblem.ValidSchedule s₀ reqs states),
    (P.pagingProblem.scheduleCost s₀ reqs states : ℕ∞)

/-- LRU cache with explicit most-recently-used first order. A set of resident blocks alone
does not specify the victim on the next miss. Use `∅` for a cold start. -/
structure LRUState (P : Params) where
  /-- Resident block identifiers, most recently used first. -/
  recency : List ℕ
  /-- A block occupies at most one slot. -/
  nodup : recency.Nodup
  /-- The initial cache fits within the advertised memory budget. -/
  fits : recency.length ≤ P.cacheBlocks

instance (P : Params) : EmptyCollection (LRUState P) :=
  ⟨⟨[], List.nodup_nil, Nat.zero_le _⟩⟩

/-- Block transfers incurred by LRU from the supplied recency order. -/
@[expose] def lruIOCost (P : Params) (s₀ : LRUState P) (reqs : List ℕ) : ℕ :=
  lruFaults P.cacheBlocks s₀.recency reqs

/-- Cold-start transfer count. -/
theorem lruIOCost_empty (P : Params) (reqs : List ℕ) :
    lruIOCost P ∅ reqs = lruFaults P.cacheBlocks [] reqs :=
  rfl

/-! ### Attainment, optimality, and basic properties of `idealIOCost` -/

/-- Every valid initial cache admits an offline schedule attaining `idealIOCost`. -/
theorem exists_validSchedule_idealIOCost (P : Params) {s₀ : Finset ℕ}
    (hs₀ : ValidCache P.cacheBlocks s₀) (reqs : List ℕ) :
    ∃ states, P.pagingProblem.ValidSchedule s₀ reqs states ∧
      (P.pagingProblem.scheduleCost s₀ reqs states : ℕ∞) = idealIOCost P s₀ reqs := by
  have : Nonempty {states : List (Finset ℕ) // P.pagingProblem.ValidSchedule s₀ reqs states} :=
    ⟨⟨(lruStrategy P.cacheBlocks P.cacheBlocks_pos).states s₀ reqs,
      (lruStrategy P.cacheBlocks P.cacheBlocks_pos).validSchedule_states hs₀ reqs⟩⟩
  obtain ⟨⟨states, hv⟩, hmin⟩ := ENat.exists_eq_iInf
    fun st : {states : List (Finset ℕ) // P.pagingProblem.ValidSchedule s₀ reqs states} =>
      (P.pagingProblem.scheduleCost s₀ reqs st.val : ℕ∞)
  refine ⟨states, hv, hmin.trans ?_⟩
  simp only [idealIOCost, iInf_pos hs₀, iInf_subtype]

/-- `idealIOCost` is at most the cost of any valid offline schedule from a valid initial cache. -/
theorem idealIOCost_le_of_validSchedule {P : Params} {s₀ : Finset ℕ} {reqs : List ℕ}
    {states : List (Finset ℕ)} (hs₀ : ValidCache P.cacheBlocks s₀)
    (hv : P.pagingProblem.ValidSchedule s₀ reqs states) :
    idealIOCost P s₀ reqs ≤ P.pagingProblem.scheduleCost s₀ reqs states :=
  iInf_le_of_le hs₀ (iInf_le_of_le states (iInf_le _ hv))

/-- `idealIOCost` is at most the cost of any deterministic online paging strategy. -/
theorem idealIOCost_le_strategy (P : Params) (A : DetStrategy P.pagingProblem) {s₀ : Finset ℕ}
    (hs₀ : ValidCache P.cacheBlocks s₀) (reqs : List ℕ) :
    idealIOCost P s₀ reqs ≤ A.cost s₀ reqs :=
  idealIOCost_le_of_validSchedule hs₀ (A.validSchedule_states hs₀ reqs)

/-- Optimal offline replacement costs no more than LRU for every initial recency order
on the same resident blocks. -/
theorem idealIOCost_le_lruIOCost (P : Params) (s₀ : LRUState P) (reqs : List ℕ) :
    idealIOCost P s₀.recency.toFinset reqs ≤ lruIOCost P s₀ reqs := by
  rw [lruIOCost, ← lruStrategy_costFrom_eq _ P.cacheBlocks_pos]
  exact idealIOCost_le_of_validSchedule ((List.toFinset_card_le _).trans s₀.fits)
    ((lruStrategy (α := ℕ) P.cacheBlocks P.cacheBlocks_pos).validSchedule_statesFrom
      (m := s₀.recency) ⟨s₀.nodup, s₀.fits⟩ reqs)

/-- `idealIOCost` is `⊤` precisely when the initial cache `s₀` exceeds capacity `P.cacheBlocks`. -/
theorem idealIOCost_eq_top_iff (P : Params) (s₀ : Finset ℕ) (reqs : List ℕ) :
    idealIOCost P s₀ reqs = ⊤ ↔ ¬ ValidCache P.cacheBlocks s₀ := by
  constructor
  · intro htop hs₀
    have hle := idealIOCost_le_strategy P (lruStrategy P.cacheBlocks P.cacheBlocks_pos) hs₀ reqs
    rw [htop, top_le_iff] at hle
    exact ENat.natCast_ne_top _ hle
  · intro hnot
    simp only [idealIOCost, iInf_neg hnot]

@[simp]
theorem idealIOCost_nil (P : Params) {s₀ : Finset ℕ} (hs₀ : ValidCache P.cacheBlocks s₀) :
    idealIOCost P s₀ [] = 0 := by
  have h : idealIOCost P s₀ [] ≤ 0 :=
    idealIOCost_le_of_validSchedule (reqs := []) (states := []) hs₀ trivial
  exact le_antisymm h zero_le

/-- Ideal-cache I/O cost never exceeds the number of block requests. -/
theorem idealIOCost_le_length (P : Params) {s₀ : Finset ℕ}
    (hs₀ : ValidCache P.cacheBlocks s₀) (reqs : List ℕ) :
    idealIOCost P s₀ reqs ≤ reqs.length := by
  obtain ⟨states, _, hcost⟩ := exists_validSchedule_idealIOCost P hs₀ reqs
  rw [← hcost]
  exact ENat.natCast_le_natCast.mpr (scheduleCost_le_length P.cacheBlocks s₀ reqs states)

/-- LRU I/O cost never exceeds the number of block requests. -/
theorem lruIOCost_le_length (P : Params) (s₀ : LRUState P) (reqs : List ℕ) :
    lruIOCost P s₀ reqs ≤ reqs.length := by
  rw [lruIOCost, ← lruStrategy_costFrom_eq _ P.cacheBlocks_pos]
  exact scheduleCost_le_length P.cacheBlocks s₀.recency.toFinset reqs
    ((lruStrategy (α := ℕ) P.cacheBlocks P.cacheBlocks_pos).statesFrom s₀.recency reqs)

/-- Cold-miss lower bound: `idealIOCost P s₀ reqs` is at least `(reqs.toFinset \ s₀).card`. -/
theorem card_sdiff_le_idealIOCost (P : Params) (s₀ : Finset ℕ) (reqs : List ℕ) :
    ((reqs.toFinset \ s₀).card : ℕ∞) ≤ idealIOCost P s₀ reqs := by
  simp only [idealIOCost, le_iInf_iff]
  intro _ states hv
  exact ENat.natCast_le_natCast.mpr (card_sdiff_le_scheduleCost hv)

/-- From an empty cache `∅`, `idealIOCost` is at least the number of distinct requested blocks. -/
theorem card_toFinset_le_idealIOCost_empty (P : Params) (reqs : List ℕ) :
    (reqs.toFinset.card : ℕ∞) ≤ idealIOCost P ∅ reqs := by
  simpa only [Finset.sdiff_empty] using card_sdiff_le_idealIOCost P ∅ reqs

/-! ### Monotonicity and concatenation subadditivity -/

private theorem exists_validSchedule_of_subset {k : ℕ} {s₁ s₂ : Finset ℕ} {reqs : List ℕ}
    {states₁ : List (Finset ℕ)} (hsub : s₁ ⊆ s₂) (hs₂ : ValidCache k s₂)
    (hv₁ : (problem ℕ k).ValidSchedule s₁ reqs states₁) :
    ∃ states₂, (problem ℕ k).ValidSchedule s₂ reqs states₂ ∧
      (problem ℕ k).scheduleCost s₂ reqs states₂ ≤
        (problem ℕ k).scheduleCost s₁ reqs states₁ := by
  induction hv₁ using Problem.ValidSchedule.induction (P := problem ℕ k) generalizing s₂ with
  | nil => exact ⟨[], trivial, le_rfl⟩
  | cons s₁ p rs s₁' ss₁ hstep _ ih =>
    by_cases hp₁ : p ∈ s₁
    · obtain rfl := validStep_hit_eq hstep hp₁
      obtain ⟨ss₂, hv₂, hcost⟩ := ih hsub hs₂
      refine ⟨s₂ :: ss₂, ⟨validStep_hit hs₂ (hsub hp₁), hv₂⟩, ?_⟩
      change stepCost s₂ p s₂ + _ ≤ stepCost s₁' p s₁' + _
      rw [stepCost_of_mem (hsub hp₁), stepCost_of_mem hp₁, Nat.zero_add, Nat.zero_add]
      exact hcost
    · by_cases hp₂ : p ∈ s₂
      · have hsub' : s₁' ⊆ s₂ :=
          (validStep_miss_subset hstep hp₁).trans (Finset.insert_subset hp₂ hsub)
        obtain ⟨ss₂, hv₂, hcost⟩ := ih hsub' hs₂
        refine ⟨s₂ :: ss₂, ⟨validStep_hit hs₂ hp₂, hv₂⟩, ?_⟩
        change stepCost s₂ p s₂ + _ ≤ stepCost s₁ p s₁' + _
        rw [stepCost_of_mem hp₂, stepCost_of_notMem hp₁]
        omega
      · have hstep₂ : ValidStep k s₂ p s₁' :=
          ⟨hs₂, hstep.2.1, hstep.2.2.1, by
            simp only [hp₂, ↓reduceIte]
            exact (validStep_miss_subset hstep hp₁).trans (Finset.insert_subset_insert p hsub)⟩
        obtain ⟨ss₂, hv₂, hcost⟩ := ih (Finset.Subset.refl s₁') hstep.2.1
        refine ⟨s₁' :: ss₂, ⟨hstep₂, hv₂⟩, ?_⟩
        change stepCost s₂ p s₁' + _ ≤ stepCost s₁ p s₁' + _
        rw [stepCost_of_notMem hp₂, stepCost_of_notMem hp₁]
        exact Nat.add_le_add_left hcost 1

/-- Starting with a superset of cached blocks never increases `idealIOCost`. -/
theorem idealIOCost_anti_init (P : Params) {s₁ s₂ : Finset ℕ} (hsub : s₁ ⊆ s₂)
    (hs₂ : ValidCache P.cacheBlocks s₂) (reqs : List ℕ) :
    idealIOCost P s₂ reqs ≤ idealIOCost P s₁ reqs := by
  have hs₁ : ValidCache P.cacheBlocks s₁ := (Finset.card_le_card hsub).trans hs₂
  obtain ⟨states₁, hv₁, hcost₁⟩ := exists_validSchedule_idealIOCost P hs₁ reqs
  obtain ⟨states₂, hv₂, hle⟩ := exists_validSchedule_of_subset hsub hs₂ hv₁
  exact (idealIOCost_le_of_validSchedule hs₂ hv₂).trans
    ((ENat.natCast_le_natCast.mpr hle).trans hcost₁.le)

private theorem scheduleCost_problem_eq (k₁ k₂ : ℕ) (s₀ : Finset ℕ) (reqs : List ℕ)
    (states : List (Finset ℕ)) :
    (problem ℕ k₁).scheduleCost s₀ reqs states = (problem ℕ k₂).scheduleCost s₀ reqs states := by
  induction reqs generalizing s₀ states with
  | nil => cases states <;> rfl
  | cons p rs ih =>
    cases states with
    | nil => rfl
    | cons s' ss =>
      change stepCost s₀ p s' + (problem ℕ k₁).scheduleCost s' rs ss =
        stepCost s₀ p s' + (problem ℕ k₂).scheduleCost s' rs ss
      rw [ih s' ss]

/-- Increasing block cache capacity (`P₁.cacheBlocks ≤ P₂.cacheBlocks`) never increases
`idealIOCost`. -/
theorem idealIOCost_mono_cacheBlocks {P₁ P₂ : Params} (hcap : P₁.cacheBlocks ≤ P₂.cacheBlocks)
    (s₀ : Finset ℕ) (reqs : List ℕ) :
    idealIOCost P₂ s₀ reqs ≤ idealIOCost P₁ s₀ reqs := by
  simp only [idealIOCost, le_iInf_iff]
  intro hs₀ states hv
  refine iInf_le_of_le (hs₀.trans hcap) (iInf_le_of_le states
    (iInf_le_of_le (validSchedule_mono hcap hv) ?_))
  rw [scheduleCost_problem_eq P₂.cacheBlocks P₁.cacheBlocks]

/-- Subadditivity of `idealIOCost` under request concatenation (warm-start on the suffix is at most
cold-start from `∅`). -/
theorem idealIOCost_append_le (P : Params) (s₀ : Finset ℕ) (reqs₁ reqs₂ : List ℕ) :
    idealIOCost P s₀ (reqs₁ ++ reqs₂) ≤ idealIOCost P s₀ reqs₁ + idealIOCost P ∅ reqs₂ := by
  by_cases hs₀ : ValidCache P.cacheBlocks s₀
  · obtain ⟨ss₁, hv₁, hcost₁⟩ := exists_validSchedule_idealIOCost P hs₀ reqs₁
    set s₁ := P.pagingProblem.finalState s₀ ss₁
    have hs₁ : ValidCache P.cacheBlocks s₁ := validCache_finalState hs₀ hv₁
    obtain ⟨ss₂, hv₂, hcost₂⟩ := exists_validSchedule_idealIOCost P hs₁ reqs₂
    have hv := P.pagingProblem.validSchedule_append hv₁ hv₂
    have hle : idealIOCost P s₀ (reqs₁ ++ reqs₂) ≤
        ((P.pagingProblem.scheduleCost s₀ reqs₁ ss₁ +
          P.pagingProblem.scheduleCost s₁ reqs₂ ss₂ : ℕ) : ℕ∞) := by
      rw [← P.pagingProblem.scheduleCost_append hv₁.length_eq]
      exact idealIOCost_le_of_validSchedule hs₀ hv
    have hanti : idealIOCost P s₁ reqs₂ ≤ idealIOCost P ∅ reqs₂ :=
      idealIOCost_anti_init P (Finset.empty_subset s₁) hs₁ reqs₂
    calc idealIOCost P s₀ (reqs₁ ++ reqs₂)
        ≤ (P.pagingProblem.scheduleCost s₀ reqs₁ ss₁ : ℕ∞) +
            (P.pagingProblem.scheduleCost s₁ reqs₂ ss₂ : ℕ∞) := by
          simpa only [Nat.cast_add] using hle
      _ = idealIOCost P s₀ reqs₁ + idealIOCost P s₁ reqs₂ := by rw [hcost₁, hcost₂]
      _ ≤ idealIOCost P s₀ reqs₁ + idealIOCost P ∅ reqs₂ := add_le_add le_rfl hanti
  · rw [(idealIOCost_eq_top_iff P s₀ reqs₁).mpr hs₀, top_add]
    exact le_top

/-! ### Run-compression, monotone sequences, and contiguous scans -/

/-- Even with arbitrary `M ≥ B` (as small as a single block), empty-cache LRU incurs at most
`(reqs.destutter (· ≠ ·)).length` I/Os by collapsing consecutive identical block accesses. -/
theorem lruIOCost_empty_le_length_destutter (P : Params) (reqs : List ℕ) :
    lruIOCost P ∅ reqs ≤ (reqs.destutter (· ≠ ·)).length := by
  rw [lruIOCost_empty, ← lruFaults_one_eq_length_destutter]
  exact lruFaults_empty_mono_cap P.cacheBlocks_pos reqs

private theorem pairwise_lt_of_pairwise_le_of_isChain_ne :
    ∀ {m : List ℕ}, m.Pairwise (· ≤ ·) → m.IsChain (· ≠ ·) → m.Pairwise (· < ·)
  | [], _, _ => List.Pairwise.nil
  | [_], _, _ => List.pairwise_singleton _ _
  | a :: b :: bs, hle, hchain => by
    have hab_ne : a ≠ b := (List.isChain_cons_cons.mp hchain).1
    have hchain' : (b :: bs).IsChain (· ≠ ·) := (List.isChain_cons_cons.mp hchain).2
    have ⟨hall, hle'⟩ := List.pairwise_cons.mp hle
    have hab_lt : a < b := Nat.lt_of_le_of_ne (hall b List.mem_cons_self) hab_ne
    have hpair_lt : (b :: bs).Pairwise (· < ·) :=
      pairwise_lt_of_pairwise_le_of_isChain_ne hle' hchain'
    refine List.pairwise_cons.mpr ⟨fun x hx => ?_, hpair_lt⟩
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact hab_lt
    · exact hab_lt.trans ((List.pairwise_cons.mp hpair_lt).1 x hx')

private theorem nodup_destutter_ne_of_pairwise_le {l : List ℕ} (h : l.Pairwise (· ≤ ·)) :
    (l.destutter (· ≠ ·)).Nodup :=
  (pairwise_lt_of_pairwise_le_of_isChain_ne
    (h.sublist (List.destutter_sublist (R := (· ≠ ·)) l))
    (List.isChain_destutter l (R := (· ≠ ·)))).imp Nat.ne_of_lt

/-- On any monotone non-decreasing block sequence `reqs`, empty-cache LRU is exact and optimal:
`lruIOCost P ∅ reqs = reqs.toFinset.card`. -/
theorem lruIOCost_empty_of_pairwise_le (P : Params) {reqs : List ℕ}
    (h : reqs.Pairwise (· ≤ ·)) :
    lruIOCost P ∅ reqs = reqs.toFinset.card := by
  have hle : lruIOCost P ∅ reqs ≤ reqs.toFinset.card := by
    refine (lruIOCost_empty_le_length_destutter P reqs).trans ?_
    rw [← List.toFinset_card_of_nodup (nodup_destutter_ne_of_pairwise_le h)]
    exact Finset.card_le_card fun x hx =>
      List.mem_toFinset.mpr
        ((List.destutter_sublist (R := (· ≠ ·)) reqs).subset (List.mem_toFinset.mp hx))
  have hge : (reqs.toFinset.card : ℕ∞) ≤ lruIOCost P ∅ reqs :=
    (card_toFinset_le_idealIOCost_empty P reqs).trans
      (idealIOCost_le_lruIOCost P ∅ reqs)
  exact le_antisymm hle (ENat.natCast_le_natCast.mp hge)

/-- On any monotone non-decreasing block sequence `reqs`, `idealIOCost P ∅ reqs` equals
`reqs.toFinset.card` (matching `lruIOCost P ∅ reqs`). -/
theorem idealIOCost_empty_of_pairwise_le (P : Params) {reqs : List ℕ}
    (h : reqs.Pairwise (· ≤ ·)) :
    idealIOCost P ∅ reqs = reqs.toFinset.card :=
  le_antisymm
    ((idealIOCost_le_lruIOCost P ∅ reqs).trans_eq
      (congrArg Nat.cast (lruIOCost_empty_of_pairwise_le P h)))
    (card_toFinset_le_idealIOCost_empty P reqs)

/-- Contiguous word scans visit blocks in non-decreasing order. -/
theorem pairwise_le_contiguousBlocks (blockSize base len : ℕ) :
    (contiguousBlocks blockSize base len).Pairwise (· ≤ ·) := by
  unfold contiguousBlocks blockOf
  exact List.pairwise_map.mpr (List.pairwise_lt_range.imp fun {a b} hab =>
    Nat.div_le_div_right (by omega))

@[simp]
theorem contiguousBlocks_zero (blockSize base : ℕ) :
    contiguousBlocks blockSize base 0 = [] := rfl

/-- Exact distinct-block count for a non-empty contiguous scan `[base, base + len)`:
`(base + len - 1) / B - base / B + 1`. -/
theorem card_toFinset_contiguousBlocks_eq_of_pos {blockSize base len : ℕ}
    (hB : 0 < blockSize) (hlen : 0 < len) :
    (contiguousBlocks blockSize base len).toFinset.card =
      (base + len - 1) / blockSize - base / blockSize + 1 := by
  have heq : (contiguousBlocks blockSize base len).toFinset =
      Finset.Icc (base / blockSize) ((base + len - 1) / blockSize) := by
    ext q
    simp only [contiguousBlocks, blockOf, List.mem_toFinset, List.mem_map, List.mem_range,
      Finset.mem_Icc]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨Nat.div_le_div_right (by omega), Nat.div_le_div_right (by omega)⟩
    · rintro ⟨hlo, hhi⟩
      by_cases hq : q = base / blockSize
      · exact ⟨0, hlen, by rw [Nat.add_zero, hq]⟩
      · have hqgt : base / blockSize + 1 ≤ q := by omega
        have hbase_le : base ≤ q * blockSize := by
          have hlt : base < blockSize * (base / blockSize + 1) := by
            rw [Nat.mul_add, Nat.mul_one]
            have := Nat.div_add_mod base blockSize
            have := Nat.mod_lt base hB
            omega
          exact (Nat.le_of_lt hlt).trans
            (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right blockSize hqgt)
        have hq_le : q * blockSize ≤ base + len - 1 :=
          (Nat.mul_le_mul_right blockSize hhi).trans (Nat.div_mul_le_self _ _)
        refine ⟨q * blockSize - base, by omega, ?_⟩
        rw [Nat.add_sub_cancel' hbase_le, Nat.mul_div_cancel q hB]
  rw [heq, Nat.card_Icc]
  have hmono : base / blockSize ≤ (base + len - 1) / blockSize :=
    Nat.div_le_div_right (by omega)
  omega

/-- Any contiguous scan of `len` words touches at most `⌈len / B⌉ + 1` blocks. -/
theorem card_toFinset_contiguousBlocks_le {blockSize base len : ℕ} (hB : 0 < blockSize) :
    (contiguousBlocks blockSize base len).toFinset.card ≤
      (len + blockSize - 1) / blockSize + 1 := by
  cases len with
  | zero => simp [contiguousBlocks]
  | succ m =>
    rw [card_toFinset_contiguousBlocks_eq_of_pos hB (Nat.succ_pos m)]
    have hmod : base % blockSize < blockSize := Nat.mod_lt base hB
    have hsplit : base + (m + 1) - 1 = blockSize * (base / blockSize) + (base % blockSize + m) := by
      have := Nat.div_add_mod base blockSize
      omega
    rw [hsplit, Nat.mul_add_div hB, Nat.add_sub_cancel_left]
    have hdiv : (base % blockSize + m) / blockSize ≤ (m + 1 + blockSize - 1) / blockSize :=
      Nat.div_le_div_right (by omega)
    omega

/-- A block-aligned contiguous scan (`blockSize ∣ base`) of `len` words touches exactly
`⌈len / blockSize⌉` blocks. -/
theorem card_toFinset_contiguousBlocks_of_dvd {blockSize base len : ℕ} (hB : 0 < blockSize)
    (hdvd : blockSize ∣ base) :
    (contiguousBlocks blockSize base len).toFinset.card =
      (len + blockSize - 1) / blockSize := by
  cases len with
  | zero =>
    simp only [contiguousBlocks_zero, List.toFinset_nil, Finset.card_empty, Nat.zero_add]
    exact (Nat.div_eq_of_lt (by omega)).symm
  | succ m =>
    rw [card_toFinset_contiguousBlocks_eq_of_pos hB (Nat.succ_pos m)]
    obtain ⟨q, rfl⟩ := hdvd
    rw [Nat.mul_div_cancel_left q hB]
    have h1 : blockSize * q + (m + 1) - 1 = blockSize * q + m := by omega
    rw [h1, Nat.mul_add_div hB, Nat.add_sub_cancel_left]
    have h2 : m + 1 + blockSize - 1 = m + blockSize := by omega
    rw [h2, Nat.add_div_right m hB]

/-- Empty-cache LRU I/O count for a contiguous scan of `len` words is at most `⌈len / B⌉ + 1`
(for any `P : Params`, even a single-block cache). -/
theorem lruIOCost_empty_contiguousBlocks_le (P : Params) (base len : ℕ) :
    lruIOCost P ∅ (contiguousBlocks P.blockSize base len) ≤
      (len + P.blockSize - 1) / P.blockSize + 1 := by
  rw [lruIOCost_empty_of_pairwise_le P (pairwise_le_contiguousBlocks P.blockSize base len)]
  exact card_toFinset_contiguousBlocks_le P.blockSize_pos

/-- Empty-cache LRU I/O count for a block-aligned contiguous scan (`P.blockSize ∣ base`) equals
exactly `⌈len / B⌉`. -/
theorem lruIOCost_empty_contiguousBlocks_of_dvd (P : Params) {base : ℕ}
    (hdvd : P.blockSize ∣ base) (len : ℕ) :
    lruIOCost P ∅ (contiguousBlocks P.blockSize base len) =
      (len + P.blockSize - 1) / P.blockSize := by
  rw [lruIOCost_empty_of_pairwise_le P (pairwise_le_contiguousBlocks P.blockSize base len)]
  exact card_toFinset_contiguousBlocks_of_dvd P.blockSize_pos hdvd

end Cslib.ExternalMemory
