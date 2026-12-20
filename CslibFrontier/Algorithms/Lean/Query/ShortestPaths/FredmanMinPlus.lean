/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.Query.ShortestPaths.SubcubicEquivalences
public import Cslib.Algorithms.Lean.Query.Sort.LEQuery
public import Cslib.Algorithms.Lean.Sort.Merge
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Algorithms.Lean.Query.FreeM.CostHom
import CslibFrontier.Algorithms.Lean.Query.Sort.Merge.CountBound
import CslibFrontier.Foundations.Data.Nat.CeilDiv
import CslibFrontier.Tactic.LinarithCast

/-!
# Mergesort-based `O(n^{2.5} √log n)` comparison `(min, +)` product and APSP (after Fredman 1976)

This module formalizes a mergesort-based `O(n^{2.5} √log n)` comparison-only variant—after
Fredman (1976) [Fredman1976]—for the `(min, +)` matrix product and all-pairs shortest paths (APSP)
over `MinTropical (WithTop ℤ)`.

Unlike [Fredman1976], which uses a non-uniform decision-tree sorting theorem to obtain
`O(n^{5/2})` comparisons and additions in the linear decision tree model, the program here sorts
each block's difference list explicitly using `List.mergeSortM` in CSLib's comparison-query model
`FreeM (LEQuery (WithTop ℤ))`, incurring an extra `√(log₂ n)` factor and charging only scalar `≤`
comparisons (arithmetic differences `ar - as_`, `bs - br`, sums `A i k * B k j`, and rank-list
indexing are pure code and uncharged).

* **Comparison query model (`Cslib.Query.LEQuery (WithTop ℤ)`):** every comparison of matrix
  weights—finiteness (`⊤`) checks, `List.mergeSortM` comparisons on Fredman differences
  `A i k - A i k'` and `B k' j - B k j`, merging block winners, and the Kleene entrywise `min`
  matrix additions `D + CAB` and `As + ABA`—is executed explicitly through `LEQuery.ask` and
  counted by `FreeM.countQueries`.
* **Block-partitioned `(min, +)` product (`Cslib.Query.fredmanMinPlus`):** partitions `Fin n` into
  `q = ⌈n / d⌉` blocks of size `d = max 1 ⌊√(n / (⌈log₂ (2 n)⌉ + 1))⌋`. Within each block and for
  each pair `r < s`, sorts the `≤ 2 n` differences `{A i k_r - A i k_s, B k_s j - B k_r j}` using
  `List.mergeSortM` (`mergeSortM_countQueries_le`, cost `≤ m ⌈log₂ m⌉`), determines each block's
  exact winner via a zero-comparison rank tournament (handling ties and `⊤` entries faithfully),
  and merges the `q` block winners with `q` comparisons per `(i, j)`.
* **Exact bounds:**
  - `Cslib.Query.eval_fredmanMinPlus`: `(fredmanMinPlus n A B).eval oracle = A * B` for every
    honest `≤` oracle on `WithTop ℤ`.
  - `Cslib.Query.countQueries_fredmanMinPlus_le`: at most `12 * n ^ (5 / 2) * √(⌈log₂ (2 n)⌉ + 1)`
    comparisons for every `n` and every oracle.
  - `Cslib.Query.isShortestDistances_fredmanAPSP` and `Cslib.Query.countQueries_fredmanAPSP_le`:
    combining `fredmanMinPlus` and comparison-counted matrix addition with log-free Kleene
    block-APSP (`apspViaMinPlus`) solves APSP in at most `208 * n ^ (5 / 2) * √(⌈log₂ (4 n)⌉ + 1)`
    comparisons for every `n` with no extra `log n` factor and zero uncharged comparisons.

## Main definitions

* `Cslib.Query.fredmanMinPlus`: mergesort-based block-partitioned `(min, +)` matrix product in
  `FreeM (LEQuery (WithTop ℤ))`.
* `Cslib.Query.fredmanAPSP`: APSP via Kleene block recursion with `fredmanMinPlus` and
  comparison-counted matrix addition.

## Main results

* `Cslib.Query.eval_fredmanMinPlus`, `Cslib.Query.countQueries_fredmanMinPlus_le`
* `Cslib.Query.isShortestDistances_fredmanAPSP`, `Cslib.Query.countQueries_fredmanAPSP_le`

## References

* [M. L. Fredman, *New Bounds on the Complexity of the Shortest Path Problem*,
  SIAM J. Comput. 5(1), 83–89][Fredman1976]
-/

public section

open MinTropical Cslib.Algorithms.ShortestPaths

namespace Cslib.Query

/-! ### Section 1: Keyed mergesort via `List.mergeSortM` and `CountBound.lean` -/

/-- Compare two `(key, value)` pairs by their `WithTop ℤ` value via one `LEQuery` query. -/
@[expose]
def comparePairLe {α : Type} (x y : α × WithTop ℤ) : FreeM (LEQuery (WithTop ℤ)) Bool :=
  LEQuery.ask x.2 y.2

private lemma eval_mergeSortM_perm {α : Type}
    (oracle : {ι : Type} → LEQuery (WithTop ℤ) ι → ι) (xs : List (α × WithTop ℤ)) :
    ((List.mergeSortM xs comparePairLe).eval oracle).Perm xs :=
  eval_mergeSortM oracle xs comparePairLe ▸ List.mergeSort_perm xs _

private lemma eval_mergeSortM_pairwise {α : Type}
    (oracle : {ι : Type} → LEQuery (WithTop ℤ) ι → ι)
    (horacle : ∀ a b, oracle (.le a b) = decide (a ≤ b))
    (xs : List (α × WithTop ℤ)) :
    ((List.mergeSortM xs comparePairLe).eval oracle).Pairwise (fun a b => a.2 ≤ b.2) := by
  rw [eval_mergeSortM]
  have hcmp (a b : α × WithTop ℤ) : (comparePairLe a b).eval oracle = decide (a.2 ≤ b.2) := by
    simp [comparePairLe, horacle]
  refine (List.pairwise_mergeSort ?_ ?_ xs).imp fun h => by
    simpa only [hcmp, decide_eq_true_eq] using h
  · intro a b c hab hbc
    simpa only [hcmp, decide_eq_true_eq] using
      (by simpa only [hcmp, decide_eq_true_eq] using hab : a.2 ≤ b.2).trans
        (by simpa only [hcmp, decide_eq_true_eq] using hbc)
  · intro a b
    simpa only [hcmp, Bool.or_eq_true, decide_eq_true_eq] using le_total a.2 b.2

private lemma countQueries_mergeSortM_pair_le {α : Type}
    (oracle : {ι : Type} → LEQuery (WithTop ℤ) ι → ι) (xs : List (α × WithTop ℤ)) :
    (List.mergeSortM xs comparePairLe).countQueries oracle ≤ xs.length * Nat.clog 2 xs.length :=
  mergeSortM_countQueries_le oracle xs comparePairLe fun _ _ => le_rfl

/-! ### Section 2: Zero-comparison rank lookup & Fredman's block tournament -/

private lemma val_le_of_findIdx_le {α : Type} [DecidableEq α]
    {xs : List (α × WithTop ℤ)} {a b : α} {va vb : WithTop ℤ}
    (hnd : (xs.map Prod.fst).Nodup) (hpw : xs.Pairwise (fun p q => p.2 ≤ q.2))
    (ha : (a, va) ∈ xs) (hb : (b, vb) ∈ xs)
    (hle : xs.findIdx (fun p => decide (p.1 = a)) ≤ xs.findIdx (fun p => decide (p.1 = b))) :
    va ≤ vb := by
  have hval {k : α} {v : WithTop ℤ} (hk : (k, v) ∈ xs) :
      ∃ hlt : xs.findIdx (fun p => decide (p.1 = k)) < xs.length,
        (xs[xs.findIdx (fun p => decide (p.1 = k))]'hlt).2 = v := by
    have hlt := List.findIdx_lt_length_of_exists (p := fun p => decide (p.1 = k)) ⟨_, hk, by simp⟩
    obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.1 hk
    have hfst := List.findIdx_getElem (xs := xs) (p := fun p => decide (p.1 = k)) (w := hlt)
    have heq := (hnd.getElem_inj_iff (i := xs.findIdx (fun p => decide (p.1 = k))) (j := j)
      (hi := by rwa [List.length_map]) (hj := by rwa [List.length_map])).1
      (by simpa [hget] using hfst)
    exact ⟨hlt, by simp [heq, hget]⟩
  obtain ⟨hlta, rfl⟩ := hval ha
  obtain ⟨hltb, rfl⟩ := hval hb
  exact hle.eq_or_lt.elim (fun h => by simp [h]) (List.pairwise_iff_getElem.1 hpw _ _ hlta hltb)

/-- Block size `d = max 1 ⌊√(n / (⌈log₂ (2 n)⌉ + 1))⌋` for the mergesort-based block `(min, +)`
product. -/
@[expose]
def fredmanBlockSize (n : ℕ) : ℕ :=
  max 1 (Nat.sqrt (n / (Nat.clog 2 (2 * n) + 1)))

/-- Number of blocks `q = (n + d - 1) / d` covering `Fin n`. -/
@[expose]
def fredmanNumBlocks (n : ℕ) : ℕ :=
  (n + fredmanBlockSize n - 1) / fredmanBlockSize n

private lemma fredmanBlockSize_pos (n : ℕ) : 1 ≤ fredmanBlockSize n :=
  le_max_left 1 _

/-- Optional finite difference `u - v` gated by finiteness flags `fu, fv`. -/
@[expose]
def optDiff (fu fv : Bool) (u v : MinTropical (WithTop ℤ)) : Option (WithTop ℤ) :=
  if !fu && !fv then
    match untrop u, untrop v with
    | (a : ℤ), (b : ℤ) => some ((a - b : ℤ) : WithTop ℤ)
    | _, _ => none
  else none

/-- Construct the tagged difference list `{A i k_r - A i k_s, B k_s j - B k_r j}` of length
`≤ 2 * n` with pairwise-distinct tags in `Fin n ⊕ Fin n`. -/
@[expose]
def diffList {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) (MinTropical (WithTop ℤ)))
    (finA finB : Matrix (Fin n) (Fin n) Bool)
    (kr ks : Fin n) : List ((Fin n ⊕ Fin n) × WithTop ℤ) :=
  let lefts := (List.finRange n).filterMap fun i =>
    (optDiff (finA i kr) (finA i ks) (A i kr) (A i ks)).map (Sum.inl i, ·)
  let rights := (List.finRange n).filterMap fun j =>
    (optDiff (finB kr j) (finB ks j) (B ks j) (B kr j)).map (Sum.inr j, ·)
  lefts ++ rights

private lemma length_diffList_le {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) (MinTropical (WithTop ℤ)))
    (finA finB : Matrix (Fin n) (Fin n) Bool) (kr ks : Fin n) :
    (diffList A B finA finB kr ks).length ≤ 2 * n := by
  rw [diffList, List.length_append, two_mul]
  exact Nat.add_le_add ((List.length_filterMap_le _ _).trans_eq List.length_finRange)
    ((List.length_filterMap_le _ _).trans_eq List.length_finRange)

private lemma map_fst_filterMap_tag {α β γ : Type*} (tag : α → β) (l : List α)
    (f : α → Option γ) :
    (l.filterMap fun i => (f i).map (tag i, ·)).map Prod.fst =
      (l.filter fun i => (f i).isSome).map tag := by
  induction l with
  | nil => rfl
  | cons a tl ih => cases h : f a <;> simp [h, ih]

private lemma nodup_fst_diffList {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) (MinTropical (WithTop ℤ)))
    (finA finB : Matrix (Fin n) (Fin n) Bool) (kr ks : Fin n) :
    ((diffList A B finA finB kr ks).map Prod.fst).Nodup := by
  simp only [diffList, List.map_append, map_fst_filterMap_tag, List.nodup_append]
  refine ⟨((List.nodup_finRange n).filter _).map Sum.inl_injective,
    ((List.nodup_finRange n).filter _).map Sum.inr_injective, fun _ hx _ hy => ?_⟩
  rcases List.mem_map.1 hx with ⟨_, _, rfl⟩
  rcases List.mem_map.1 hy with ⟨_, _, rfl⟩
  exact Sum.inl_ne_inr

private lemma ite_decide_untrop_le (a b : MinTropical (WithTop ℤ)) :
    (if decide (untrop a ≤ untrop b) then a else b) = a + b := by
  by_cases h : untrop a ≤ untrop b
  · simpa [h] using (add_eq_left (untrop_le_iff.1 h)).symm
  · simpa [h] using (add_eq_right (untrop_le_iff.1 (le_of_not_ge h))).symm

/-- Minimum of a `Fin q → MinTropical (WithTop ℤ)` vector computed via `q` explicit `LEQuery.ask`
comparisons. -/
@[expose]
def minVecQ :
    {q : ℕ} → (Fin q → MinTropical (WithTop ℤ)) →
      FreeM (LEQuery (WithTop ℤ)) (MinTropical (WithTop ℤ))
  | 0, _ => pure 0
  | q + 1, v => do
    let rest ← minVecQ (fun i : Fin q => v i.succ)
    let b ← LEQuery.ask (untrop (v 0)) (untrop rest)
    return if b then v 0 else rest

private lemma eval_minVecQ (oracle : {ι : Type} → LEQuery (WithTop ℤ) ι → ι)
    (horacle : ∀ a b, oracle (.le a b) = decide (a ≤ b)) :
    ∀ {q : ℕ} (v : Fin q → MinTropical (WithTop ℤ)),
      (minVecQ v).eval oracle = ∑ i : Fin q, v i
  | 0, _ => by simp [minVecQ]
  | q + 1, v => by
    rw [minVecQ, FreeM.eval_bind, eval_minVecQ oracle horacle, FreeM.eval_bind, FreeM.eval_pure,
      Fin.sum_univ_succ, LEQuery.eval_ask, horacle, ite_decide_untrop_le]

private lemma countQueries_minVecQ_le (oracle : {ι : Type} → LEQuery (WithTop ℤ) ι → ι) :
    ∀ {q : ℕ} (v : Fin q → MinTropical (WithTop ℤ)),
      (minVecQ v).countQueries oracle ≤ q
  | 0, _ => by simp [minVecQ]
  | q + 1, v => by
    simpa [minVecQ, LEQuery.ask, add_comm] using
      Nat.add_le_add_right (countQueries_minVecQ_le oracle fun i : Fin q => v i.succ) 1

/-- Pure zero-comparison rank tournament on block `b` (using the pre-sorted difference lists
`sorted r s` for `r < s` and finiteness flags `finA, finB`). -/
@[expose]
def blockBestIdx {n d : ℕ} (b : ℕ)
    (finA finB : Matrix (Fin n) (Fin n) Bool)
    (sorted : Fin d → Fin d → List ((Fin n ⊕ Fin n) × WithTop ℤ))
    (i j : Fin n) : Option (Fin d) :=
  Fin.foldl d (fun cur r =>
    if hr : b * d + r.val < n then
      let kr : Fin n := ⟨b * d + r.val, hr⟩
      if !finA i kr && !finB kr j then
        match cur with
        | none => some r
        | some best =>
          if (sorted best r).findIdx (fun p => decide (p.1 = Sum.inl i)) ≤
              (sorted best r).findIdx (fun p => decide (p.1 = Sum.inr j)) then
            some best
          else
            some r
      else cur
    else cur) none

/-- **Mergesort-based block-partitioned `(min, +)` matrix product** in
`FreeM (LEQuery (WithTop ℤ))` (after [Fredman1976]): computes `A * B` using at most
`12 * n ^ (5 / 2) * √(⌈log₂ (2 n)⌉ + 1)` scalar comparisons, with difference lists sorted via
`List.mergeSortM`. -/
@[expose]
def fredmanMinPlus (n : ℕ)
    (A B : Matrix (Fin n) (Fin n) (MinTropical (WithTop ℤ))) :
    FreeM (LEQuery (WithTop ℤ)) (Matrix (Fin n) (Fin n) (MinTropical (WithTop ℤ))) := do
  let d := fredmanBlockSize n
  let q := fredmanNumBlocks n
  let finA ← FreeM.tabulateMatrix n n fun i k => LEQuery.ask ⊤ (untrop (A i k))
  let finB ← FreeM.tabulateMatrix n n fun k j => LEQuery.ask ⊤ (untrop (B k j))
  let blockSorted ← FreeM.tabulate q fun b =>
    FreeM.tabulateMatrix d d fun r s =>
      if r.val < s.val then
        if hr : b.val * d + r.val < n then
          if hs : b.val * d + s.val < n then
            List.mergeSortM
              (diffList A B finA finB ⟨b.val * d + r.val, hr⟩ ⟨b.val * d + s.val, hs⟩)
              comparePairLe
          else pure []
        else pure []
      else pure []
  FreeM.tabulateMatrix n n fun i j =>
    minVecQ fun b : Fin q =>
      match blockBestIdx b.val finA finB (blockSorted b) i j with
      | none => 0
      | some r =>
        if hr : b.val * d + r.val < n then
          A i ⟨b.val * d + r.val, hr⟩ * B ⟨b.val * d + r.val, hr⟩ j
        else 0

/-- Comparing the sorted positions of `inl i` and `inr j` in the sorted Fredman difference list
decides whether `A i k₁ * B k₁ j ≤ A i k₂ * B k₂ j` or the reverse. -/
private lemma diffList_rank_cmp {n : ℕ}
    (oracle : {ι : Type} → LEQuery (WithTop ℤ) ι → ι)
    (horacle : ∀ a b, oracle (.le a b) = decide (a ≤ b))
    (A B : Matrix (Fin n) (Fin n) (MinTropical (WithTop ℤ)))
    (finA finB : Matrix (Fin n) (Fin n) Bool)
    (hfinA : ∀ i k, (!finA i k) = true ↔ ∃ a : ℤ, untrop (A i k) = a)
    (hfinB : ∀ k j, (!finB k j) = true ↔ ∃ b : ℤ, untrop (B k j) = b)
    {i j k₁ k₂ : Fin n}
    (h₁ : (!finA i k₁ && !finB k₁ j) = true) (h₂ : (!finA i k₂ && !finB k₂ j) = true) :
    let sorted := (List.mergeSortM (diffList A B finA finB k₁ k₂) comparePairLe).eval oracle
    (sorted.findIdx (fun p => decide (p.1 = Sum.inl i)) ≤
        sorted.findIdx (fun p => decide (p.1 = Sum.inr j)) →
      A i k₁ * B k₁ j ≤ A i k₂ * B k₂ j) ∧
    (¬ sorted.findIdx (fun p => decide (p.1 = Sum.inl i)) ≤
        sorted.findIdx (fun p => decide (p.1 = Sum.inr j)) →
      A i k₂ * B k₂ j ≤ A i k₁ * B k₁ j) := by
  intro sorted
  obtain ⟨hA₁, hB₁⟩ := Bool.and_eq_true_iff.1 h₁
  obtain ⟨hA₂, hB₂⟩ := Bool.and_eq_true_iff.1 h₂
  obtain ⟨a₁, ha₁⟩ := (hfinA i k₁).1 hA₁
  obtain ⟨b₁, hb₁⟩ := (hfinB k₁ j).1 hB₁
  obtain ⟨a₂, ha₂⟩ := (hfinA i k₂).1 hA₂
  obtain ⟨b₂, hb₂⟩ := (hfinB k₂ j).1 hB₂
  have hperm := eval_mergeSortM_perm oracle (diffList A B finA finB k₁ k₂)
  have hpw := eval_mergeSortM_pairwise oracle horacle (diffList A B finA finB k₁ k₂)
  have hnd := (hperm.map Prod.fst).nodup_iff.2 (nodup_fst_diffList A B finA finB k₁ k₂)
  have hmemL : (Sum.inl i, ((a₁ - a₂ : ℤ) : WithTop ℤ)) ∈ sorted :=
    hperm.mem_iff.2 (List.mem_append_left _ (List.mem_filterMap.2
      ⟨i, List.mem_finRange i, by simp [optDiff, hA₁, hA₂, ha₁, ha₂]⟩))
  have hmemR : (Sum.inr j, ((b₂ - b₁ : ℤ) : WithTop ℤ)) ∈ sorted :=
    hperm.mem_iff.2 (List.mem_append_right _ (List.mem_filterMap.2
      ⟨j, List.mem_finRange j, by simp [optDiff, hB₁, hB₂, hb₁, hb₂]⟩))
  refine ⟨fun hcmp => ?_, fun hcmp => ?_⟩ <;>
    simp only [← untrop_le_iff, untrop_mul, ha₁, hb₁, ha₂, hb₂, ← WithTop.coe_add,
      WithTop.coe_le_coe]
  · have := WithTop.coe_le_coe.1 (val_le_of_findIdx_le hnd hpw hmemL hmemR hcmp)
    omega
  · have := WithTop.coe_le_coe.1 (val_le_of_findIdx_le hnd hpw hmemR hmemL (Nat.le_of_not_le hcmp))
    omega

/-- Exact specification of `blockBestIdx`: it attains the tropical sum (minimum) over block `b`. -/
private lemma blockBestIdx_spec {n d : ℕ}
    (oracle : {ι : Type} → LEQuery (WithTop ℤ) ι → ι)
    (horacle : ∀ a b, oracle (.le a b) = decide (a ≤ b))
    (A B : Matrix (Fin n) (Fin n) (MinTropical (WithTop ℤ)))
    (finA finB : Matrix (Fin n) (Fin n) Bool)
    (hfinA : ∀ i k, (!finA i k) = true ↔ ∃ a : ℤ, untrop (A i k) = a)
    (hfinB : ∀ k j, (!finB k j) = true ↔ ∃ b : ℤ, untrop (B k j) = b)
    (b : ℕ) (sorted : Fin d → Fin d → List ((Fin n ⊕ Fin n) × WithTop ℤ))
    (hsorted : ∀ r s : Fin d, r.val < s.val → ∀ (hr : b * d + r.val < n) (hs : b * d + s.val < n),
      sorted r s = (List.mergeSortM
        (diffList A B finA finB ⟨b * d + r.val, hr⟩ ⟨b * d + s.val, hs⟩) comparePairLe).eval oracle)
    (i j : Fin n) :
    (match blockBestIdx b finA finB sorted i j with
      | none => 0
      | some r => if hr : b * d + r.val < n then
          A i ⟨b * d + r.val, hr⟩ * B ⟨b * d + r.val, hr⟩ j else 0) =
      ∑ r : Fin d, if hr : b * d + r.val < n then
        A i ⟨b * d + r.val, hr⟩ * B ⟨b * d + r.val, hr⟩ j else 0 := by
  let term (k : ℕ) : MinTropical (WithTop ℤ) :=
    if hr : b * d + k < n then A i ⟨b * d + k, hr⟩ * B ⟨b * d + k, hr⟩ j else 0
  let val : Option (Fin d) → MinTropical (WithTop ℤ)
    | none => 0
    | some r => term r.val
  let step (cur : Option (Fin d)) (r : Fin d) : Option (Fin d) :=
    if hr : b * d + r.val < n then
      if !finA i ⟨b * d + r.val, hr⟩ && !finB ⟨b * d + r.val, hr⟩ j then
        match cur with
        | none => some r
        | some best =>
          if (sorted best r).findIdx (fun p => decide (p.1 = Sum.inl i)) ≤
              (sorted best r).findIdx (fun p => decide (p.1 = Sum.inr j)) then
            some best else some r
      else cur
    else cur
  have hfold : ∀ (m : ℕ) (hm : m ≤ d),
      let cur := Fin.foldl m (fun c (r : Fin m) => step c ⟨r.val, by omega⟩) none
      (match cur with
        | none => True
        | some r => r.val < m ∧ ∃ hr : b * d + r.val < n,
            (!finA i ⟨b * d + r.val, hr⟩ && !finB ⟨b * d + r.val, hr⟩ j) = true) ∧
      val cur = ∑ r : Fin m, term r.val := by
    intro m
    induction m with
    | zero => exact fun _ => ⟨trivial, by simp [val]⟩
    | succ m ih =>
      intro hm
      obtain ⟨hcur_lt, hcur_val⟩ := ih (by omega)
      rw [Fin.foldl_succ_last, Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      set cur := Fin.foldl m (fun c (r : Fin m) => step c ⟨r.val, by omega⟩) none
      by_cases hvalid : ∃ hr : b * d + m < n,
          (!finA i ⟨b * d + m, hr⟩ && !finB ⟨b * d + m, hr⟩ j) = true
      · obtain ⟨hrm, hfinm⟩ := hvalid
        simp only [step, hrm, hfinm, ↓reduceDIte, ↓reduceIte]
        rcases hcur : cur with _ | best
        · exact ⟨⟨Nat.lt_succ_self m, hrm, hfinm⟩, by simp [val, hcur, ← hcur_val]⟩
        · rw [hcur] at hcur_lt hcur_val
          obtain ⟨hbest_lt, hbest_hr, hbest_fin⟩ := hcur_lt
          have hcmp := hsorted best ⟨m, hm⟩ hbest_lt hbest_hr hrm ▸
            diffList_rank_cmp oracle horacle A B finA finB hfinA hfinB hbest_fin hfinm
          dsimp only
          split_ifs with hle
          · exact ⟨⟨by omega, hbest_hr, hbest_fin⟩, by
              rw [← hcur_val]
              simpa [val, term, hbest_hr, hrm] using (add_eq_left (hcmp.1 hle)).symm⟩
          · exact ⟨⟨Nat.lt_succ_self m, hrm, hfinm⟩, by
              rw [← hcur_val]
              simpa [val, term, hbest_hr, hrm] using (add_eq_right (hcmp.2 hle)).symm⟩
      · have hstep_term : step cur ⟨m, hm⟩ = cur ∧ term m = 0 := by
          by_cases hrm : b * d + m < n
          · have hfinm : (!finA i ⟨b * d + m, hrm⟩ && !finB ⟨b * d + m, hrm⟩ j) = false :=
              Bool.eq_false_iff.2 fun h => hvalid ⟨hrm, h⟩
            refine ⟨by simp only [step, hrm, hfinm, Bool.false_eq_true, ↓reduceDIte,
              ↓reduceIte], ?_⟩
            simp only [term, hrm, ↓reduceDIte]
            cases ha : untrop (A i ⟨b * d + m, hrm⟩)
            · exact untrop_injective (by simp [ha])
            cases hb : untrop (B ⟨b * d + m, hrm⟩ j)
            · exact untrop_injective (by simp [hb])
            exact absurd ⟨hrm, Bool.and_eq_true_iff.2 ⟨(hfinA _ _).2 ⟨_, ha⟩,
              (hfinB _ _).2 ⟨_, hb⟩⟩⟩ hvalid
          · simp [step, term, hrm]
        rw [hstep_term.1, hstep_term.2, add_zero]
        refine ⟨?_, hcur_val⟩
        rcases hcur : cur with _ | r
        · trivial
        · rw [hcur] at hcur_lt
          exact ⟨Nat.lt_succ_of_lt hcur_lt.1, hcur_lt.2⟩
  exact (hfold d le_rfl).2

/-- Reindex a padded `q × d` block sum (`n ≤ q * d`) back to `∑ k : Fin n, f k`. -/
private lemma sum_blocks_eq_sum_fin {M : Type*} [AddCommMonoid M] {n q d : ℕ} (hcover : n ≤ q * d)
    (f : Fin n → M) :
    (∑ b : Fin q, ∑ r : Fin d,
      if hr : b.val * d + r.val < n then f ⟨b.val * d + r.val, hr⟩ else 0) =
      ∑ k : Fin n, f k := by
  let e : Fin q × Fin d ≃ Fin n ⊕ Fin (q * d - n) :=
    finProdFinEquiv.trans ((finCongr (Nat.add_sub_cancel' hcover).symm).trans finSumFinEquiv.symm)
  rw [← Fintype.sum_prod_type']
  refine (Fintype.sum_equiv e _ (fun s => match s with | .inl k => f k | .inr _ => 0)
    fun p => ?_).trans (by simp [Fintype.sum_sum_type])
  have hval : (finProdFinEquiv p).val = p.1.val * d + p.2.val := by
    simp [finProdFinEquiv, add_comm, mul_comm]
  rcases he : e p with k | k
  · have hk : p.1.val * d + p.2.val = k.val := by
      have := congrArg (fun x => (finSumFinEquiv x).val) he
      simpa [e, hval] using this
    simp [hk, k.isLt]
  · have hk : p.1.val * d + p.2.val = n + k.val := by
      have := congrArg (fun x => (finSumFinEquiv x).val) he
      simpa [e, hval] using this
    rw [dite_eq_right (by omega)]

/-- Exact correctness of `fredmanMinPlus` under any honest `≤` oracle on `WithTop ℤ`, for all `n`
and all `MinTropical (WithTop ℤ)` matrices (including `⊤` entries and ties). -/
theorem eval_fredmanMinPlus (oracle : {ι : Type} → LEQuery (WithTop ℤ) ι → ι)
    (horacle : ∀ a b, oracle (.le a b) = decide (a ≤ b)) (n : ℕ)
    (A B : Matrix (Fin n) (Fin n) (MinTropical (WithTop ℤ))) :
    (fredmanMinPlus n A B).eval oracle = A * B := by
  set d := fredmanBlockSize n
  set q := fredmanNumBlocks n
  have hfin (M : Matrix (Fin n) (Fin n) (MinTropical (WithTop ℤ))) (i j : Fin n) :
      (!((FreeM.tabulateMatrix n n fun u v => LEQuery.ask ⊤ (untrop (M u v))).eval oracle i j)) =
        true ↔ ∃ a : ℤ, untrop (M i j) = a := by
    rw [FreeM.eval_tabulateMatrix]
    simp only [Matrix.of_apply, LEQuery.eval_ask, horacle, Bool.not_eq_true',
      decide_eq_false_iff_not, top_le_iff]
    cases untrop (M i j) <;> simp
  have hcover : n ≤ q * d := by
    simpa only [q, fredmanNumBlocks, Nat.ceilDiv_eq_add_pred_div] using
      Nat.le_ceilDiv_mul (a := n) (fredmanBlockSize_pos n)
  rw [fredmanMinPlus, FreeM.eval_bind, FreeM.eval_bind, FreeM.eval_bind, FreeM.eval_tabulateMatrix]
  ext i j
  rw [Matrix.of_apply, eval_minVecQ oracle horacle, Matrix.mul_apply]
  refine (Finset.sum_congr rfl fun b _ =>
    blockBestIdx_spec oracle horacle A B _ _ (hfin A) (hfin B) b.val _
      (fun r s hlt hr hs => by
        simp only [FreeM.eval_tabulate, FreeM.eval_tabulateMatrix, Matrix.of_apply, hlt, hr, hs,
          ↓reduceIte, ↓reduceDIte]) i j).trans (sum_blocks_eq_sum_fin hcover fun k => A i k * B k j)

/-- Exact discrete comparison-query bound for `fredmanMinPlus`. -/
private lemma countQueries_fredmanMinPlus_nat_le
    (oracle : {ι : Type} → LEQuery (WithTop ℤ) ι → ι) (n : ℕ)
    (A B : Matrix (Fin n) (Fin n) (MinTropical (WithTop ℤ))) :
    let d := fredmanBlockSize n
    let q := fredmanNumBlocks n
    (fredmanMinPlus n A B).countQueries oracle ≤
      2 * n ^ 2 + q * d ^ 2 * (2 * n * Nat.clog 2 (2 * n)) + n ^ 2 * q := by
  dsimp only
  rw [fredmanMinPlus, FreeM.countQueries_bind, FreeM.countQueries_bind, FreeM.countQueries_bind]
  have hfin (M : Matrix (Fin n) (Fin n) (MinTropical (WithTop ℤ))) :
      (FreeM.tabulateMatrix n n fun i k => LEQuery.ask ⊤ (untrop (M i k))).countQueries oracle =
        n ^ 2 := by
    simp [FreeM.countQueries_eq_cost_one, FreeM.cost_tabulateMatrix, LEQuery.ask, sq]
  rw [hfin A, hfin B, ← add_assoc, ← add_assoc, ← two_mul]
  set d := fredmanBlockSize n
  set q := fredmanNumBlocks n
  refine Nat.add_le_add (Nat.add_le_add_left ?_ _) ?_
  · rw [FreeM.countQueries_eq_cost_one, FreeM.cost_tabulate]
    refine (Finset.sum_le_card_nsmul _ _ (d ^ 2 * (2 * n * Nat.clog 2 (2 * n)))
      fun b _ => ?_).trans_eq (by simp [mul_assoc])
    rw [FreeM.cost_tabulateMatrix]
    refine (Finset.sum_le_card_nsmul _ _ (d * (2 * n * Nat.clog 2 (2 * n)))
      fun r _ => ?_).trans_eq (by simp [sq, mul_assoc])
    refine (Finset.sum_le_card_nsmul _ _ (2 * n * Nat.clog 2 (2 * n)) fun s _ => ?_).trans_eq
      (by simp)
    rw [← FreeM.countQueries_eq_cost_one]
    split_ifs with _ hr hs
    · exact (countQueries_mergeSortM_pair_le oracle _).trans
        (Nat.mul_le_mul (length_diffList_le ..) (Nat.clog_mono_right 2 (length_diffList_le ..)))
    all_goals simp
  · rw [FreeM.countQueries_eq_cost_one, FreeM.cost_tabulateMatrix]
    refine (Finset.sum_le_card_nsmul _ _ (n * q) fun i _ => ?_).trans_eq (by simp [sq, mul_assoc])
    refine (Finset.sum_le_card_nsmul _ _ q fun j _ => ?_).trans_eq (by simp)
    rw [← FreeM.countQueries_eq_cost_one]
    exact countQueries_minVecQ_le oracle _

private lemma rpow_five_div_two_eq {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) ^ ((5 : ℝ) / 2) = (n : ℝ) ^ 2 * √(n : ℝ) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_ofNat (n : ℝ) 2, ← Real.rpow_add (by exact_mod_cast hn)]
  congr 1
  norm_num

private lemma sq_le_rpow_five_div_two_mul_sqrt {n L : ℕ} (hn : 1 ≤ n) (hL : 1 ≤ L) :
    (n : ℝ) ^ 2 ≤ (n : ℝ) ^ ((5 : ℝ) / 2) * √(L : ℝ) := by
  rw [rpow_five_div_two_eq hn]
  calc (n : ℝ) ^ 2 = (n : ℝ) ^ 2 * √(1 : ℝ) * √(1 : ℝ) := by simp
    _ ≤ (n : ℝ) ^ 2 * √(n : ℝ) * √(L : ℝ) := by gcongr <;> exact_mod_cast ‹_›

/-- Real-valued block-balance bound for `n ≥ 1` turning `countQueries_fredmanMinPlus_nat_le` into
`12 * n ^ (5 / 2) * √(⌈log₂ (2 n)⌉ + 1)`. -/
private lemma fredmanMinPlus_real_balance {n : ℕ} (hn : 1 ≤ n) :
    let d := fredmanBlockSize n
    let q := fredmanNumBlocks n
    let L := Nat.clog 2 (2 * n) + 1
    2 * (n : ℝ) ^ 2 + (q : ℝ) * (d : ℝ) ^ 2 * (2 * (n : ℝ) * (L : ℝ)) + (n : ℝ) ^ 2 * (q : ℝ) ≤
      12 * (n : ℝ) ^ ((5 : ℝ) / 2) * √(L : ℝ) := by
  dsimp only
  set d := fredmanBlockSize n
  set q := fredmanNumBlocks n
  set L := Nat.clog 2 (2 * n) + 1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hterm1 : (n : ℝ) ^ 2 ≤ ((n : ℝ) ^ 2 * √(n : ℝ)) * √(L : ℝ) :=
    rpow_five_div_two_eq hn ▸ sq_le_rpow_five_div_two_mul_sqrt hn (by omega)
  rw [rpow_five_div_two_eq hn]
  by_cases hnL : n < L
  · have hd1 : d = 1 := by simp [d, fredmanBlockSize, L, Nat.div_eq_of_lt hnL]
    have hq1 : q = n := by simp [q, fredmanNumBlocks, show fredmanBlockSize n = 1 from hd1]
    have hL_le : L ≤ 4 * n := by
      have : Nat.clog 2 (2 * n) ≤ 2 * n :=
        (Nat.clog_le_iff_le_pow one_lt_two).2 (Nat.lt_two_pow_self (n := 2 * n)).le
      omega
    have hn_le_prod : (n : ℝ) ≤ √(n : ℝ) * √(L : ℝ) := by
      nlinarith [Real.sqrt_le_sqrt (by exact_mod_cast hnL.le : (n : ℝ) ≤ L),
        Real.mul_self_sqrt hn_pos.le, Real.sqrt_nonneg (n : ℝ)]
    have hL_le_prod : (L : ℝ) ≤ 4 * (√(n : ℝ) * √(L : ℝ)) := by cast_linarith [hL_le, hn_le_prod]
    rw [hd1, hq1]
    cast_nlinarith [hterm1, hn_le_prod, hL_le_prod]
  · have hd_eq : d = Nat.sqrt (n / L) :=
      max_eq_right (Nat.sqrt_pos.2 (Nat.div_pos (by omega) (by omega)))
    have hd_sq_le : d ^ 2 ≤ n / L := by simpa [sq, hd_eq] using Nat.sqrt_le (n / L)
    have hn_le_4d2L : n ≤ 4 * d ^ 2 * L := by
      have h1 := Nat.lt_div_mul_add (a := n) (by omega : 0 < L)
      have h2 : n / L < (d + 1) ^ 2 := by simpa [sq, hd_eq] using Nat.lt_succ_sqrt (n / L)
      have hd1 : 1 ≤ d := fredmanBlockSize_pos n
      nlinarith [Nat.mul_le_mul_right L (show n / L + 1 ≤ 4 * d ^ 2 by nlinarith)]
    have hqd_nat : q * d ≤ 2 * n := by
      have h1 : q * d ≤ n + d - 1 := by
        simpa [q, fredmanNumBlocks] using Nat.div_mul_le_self (n + d - 1) d
      have hdn : d ≤ n :=
        (Nat.le_self_pow (by decide) d).trans (hd_sq_le.trans (Nat.div_le_self n L))
      omega
    have hqd : (q : ℝ) * (d : ℝ) ≤ 2 * (n : ℝ) := by cast_linarith [hqd_nat]
    have hd_le_sqrt : (d : ℝ) * √(L : ℝ) ≤ √(n : ℝ) := Real.le_sqrt_of_sq_le (by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      exact_mod_cast (Nat.mul_le_mul_right L hd_sq_le).trans (Nat.div_mul_le_self n L))
    have hsqrt_lb : √(n : ℝ) ≤ 2 * (d : ℝ) * √(L : ℝ) := by
      rw [Real.sqrt_le_left (by positivity), mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      cast_nlinarith [hn_le_4d2L]
    have hq_le : (q : ℝ) ≤ 4 * √(n : ℝ) * √(L : ℝ) := by
      have hmul : (q : ℝ) * √(n : ℝ) ≤ 4 * (n : ℝ) * √(L : ℝ) := by
        linarith [mul_le_mul_of_nonneg_left hsqrt_lb (Nat.cast_nonneg q),
          mul_le_mul_of_nonneg_right hqd (Real.sqrt_nonneg (L : ℝ))]
      nlinarith [Real.sqrt_pos.2 hn_pos, Real.mul_self_sqrt hn_pos.le]
    have hterm2 : (q : ℝ) * (d : ℝ) ^ 2 * (2 * (n : ℝ) * (L : ℝ)) ≤
        4 * ((n : ℝ) ^ 2 * √(n : ℝ)) * √(L : ℝ) := by
      have h1 := mul_le_mul hqd hd_le_sqrt (by positivity) (by positivity)
      have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 2 * n * √(L : ℝ))
      conv_lhs => rw [← Real.mul_self_sqrt (Nat.cast_nonneg L)]
      linarith
    nlinarith [mul_le_mul_of_nonneg_left hq_le (sq_nonneg (n : ℝ))]

/-- **Comparison-complexity upper bound for the mergesort-based `(min, +)` product**
(after [Fredman1976]; comparison-only variant using `List.mergeSortM`, as opposed to the
`O(n^{5/2})` non-uniform decision-tree bound with additions in [Fredman1976]): for every
`n`, every oracle, and all `A, B : Matrix (Fin n) (Fin n) (MinTropical (WithTop ℤ))`,
`fredmanMinPlus n A B` makes at most `12 * n ^ (5 / 2) * √(⌈log₂ (2 n)⌉ + 1)` scalar comparisons. -/
theorem countQueries_fredmanMinPlus_le (oracle : {ι : Type} → LEQuery (WithTop ℤ) ι → ι)
    (n : ℕ) (A B : Matrix (Fin n) (Fin n) (MinTropical (WithTop ℤ))) :
    (((fredmanMinPlus n A B).countQueries oracle : ℕ) : ℝ) ≤
      12 * (n : ℝ) ^ ((5 : ℝ) / 2) * √((Nat.clog 2 (2 * n) + 1 : ℕ) : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : (fredmanMinPlus 0 A B).countQueries oracle = 0 := by
      simp [FreeM.countQueries_eq_cost_one, fredmanMinPlus, fredmanNumBlocks,
        FreeM.cost_tabulateMatrix, FreeM.cost_tabulate]
    simp [h0]
  · refine le_trans ?_ (fredmanMinPlus_real_balance hn)
    have hnat : (fredmanMinPlus n A B).countQueries oracle ≤
        2 * n ^ 2 + fredmanNumBlocks n * fredmanBlockSize n ^ 2 *
          (2 * n * (Nat.clog 2 (2 * n) + 1)) + n ^ 2 * fredmanNumBlocks n :=
      (countQueries_fredmanMinPlus_nat_le oracle n A B).trans (by
        gcongr
        exact Nat.le_succ _)
    exact_mod_cast hnat

/-! ### Section 3: Comparison-counted APSP via log-free Kleene block recursion -/

/-- Entrywise tropical matrix addition (`min`) charging `m ^ 2` explicit `LEQuery.ask` comparisons,
so Kleene block-APSP (`D + CAB` and `As + ABA`) performs zero uncharged comparisons. -/
@[expose]
def minMatQ (m : ℕ)
    (A B : Matrix (Fin m) (Fin m) (MinTropical (WithTop ℤ))) :
    FreeM (LEQuery (WithTop ℤ)) (Matrix (Fin m) (Fin m) (MinTropical (WithTop ℤ))) :=
  FreeM.tabulateMatrix m m fun i j => do
    let b ← LEQuery.ask (untrop (A i j)) (untrop (B i j))
    return if b then A i j else B i j

private lemma eval_minMatQ (oracle : {ι : Type} → LEQuery (WithTop ℤ) ι → ι)
    (horacle : ∀ a b, oracle (.le a b) = decide (a ≤ b)) (m : ℕ)
    (A B : Matrix (Fin m) (Fin m) (MinTropical (WithTop ℤ))) :
    (minMatQ m A B).eval oracle = A + B := by
  rw [minMatQ, FreeM.eval_tabulateMatrix]
  ext i j
  rw [Matrix.of_apply, Matrix.add_apply, FreeM.eval_bind, FreeM.eval_pure, LEQuery.eval_ask,
    horacle, ite_decide_untrop_le]

private lemma countQueries_minMatQ (oracle : {ι : Type} → LEQuery (WithTop ℤ) ι → ι) (m : ℕ)
    (A B : Matrix (Fin m) (Fin m) (MinTropical (WithTop ℤ))) :
    (minMatQ m A B).countQueries oracle = m ^ 2 := by
  rw [minMatQ, FreeM.countQueries_eq_cost_one, FreeM.cost_tabulateMatrix]
  simp [LEQuery.ask, FreeM.cost_lift, sq]

/-- Comparison-query count bound for `apspViaMinPlus mp minMatQ W` from any `(min, +)` product
subroutine `mp` whose query-count bound `τ` is nonnegative, monotone, and scales by at least `4×`
per doubling. -/
private lemma countQueries_apspViaMinPlus_minMatQ_le
    (oracle : {ι : Type} → LEQuery (WithTop ℤ) ι → ι)
    {mp : (m : ℕ) → Matrix (Fin m) (Fin m) (MinTropical (WithTop ℤ)) →
      Matrix (Fin m) (Fin m) (MinTropical (WithTop ℤ)) →
      FreeM (LEQuery (WithTop ℤ)) (Matrix (Fin m) (Fin m) (MinTropical (WithTop ℤ)))}
    {τ : ℕ → ℝ} (hτ0 : ∀ m, 0 ≤ τ m) (hmono : Monotone τ)
    (hdoubleτ : ∀ m, 1 ≤ m → 4 * τ m ≤ τ (2 * m))
    (hmp : ∀ m A B, (((mp m A B).countQueries oracle : ℕ) : ℝ) ≤ τ m)
    {n : ℕ} (hn : 1 ≤ n) (W : Matrix (Fin n) (Fin n) (MinTropical (WithTop ℤ))) :
    (((apspViaMinPlus mp minMatQ W).countQueries oracle : ℕ) : ℝ) ≤
      3 * τ (2 * n) + 4 * (n : ℝ) ^ 2 := by
  have hgen {α : Type} (p : FreeM (LEQuery (WithTop ℤ)) α) :
      ((p.countQueries oracle : ℕ) : ℝ) = p.cost oracle (fun _ => (1 : ℝ)) := by
    rw [FreeM.countQueries_eq_cost_one]
    simpa using FreeM.map_cost (Nat.castAddMonoidHom ℝ) oracle (fun _ => (1 : ℕ)) p
  rw [hgen]
  refine (cost_apspViaMinPlus_le oracle (fun _ => (1 : ℝ)) (σ := fun m => (m : ℝ) ^ 2)
    hτ0 (fun _ => by positivity) hdoubleτ (fun _ _ => by cast_linarith)
    (fun m A B => (hgen _).symm.trans_le (hmp m A B))
    (fun m A B => by
      rw [← hgen, countQueries_minMatQ]
      exact_mod_cast le_rfl) W).trans ?_
  have hk_le : 2 ^ Nat.clog 2 (max n 1) ≤ 2 * n := by
    rw [max_eq_left hn]
    rcases hn.eq_or_lt with rfl | hgt
    · norm_num
    · have hlt : 2 ^ (Nat.clog 2 n - 1) < n := Nat.pow_pred_clog_lt_self 2 hgt
      rw [← Nat.sub_add_cancel (Nat.clog_pos one_lt_two hgt), pow_succ']
      exact Nat.mul_le_mul_left 2 hlt.le
  cast_nlinarith [hk_le, hmono hk_le, pow_nonneg (zero_le_two (α := ℝ)) (Nat.clog 2 (max n 1))]

/-- **Comparison-complexity APSP algorithm** in `FreeM (LEQuery (WithTop ℤ))` (after
[Fredman1976]): combines `fredmanMinPlus` and comparison-counted matrix addition with log-free
Kleene block-APSP (`apspViaMinPlus`), charging every comparison of matrix weights. -/
@[expose]
def fredmanAPSP {n : ℕ} (W : Matrix (Fin n) (Fin n) (MinTropical (WithTop ℤ))) :
    FreeM (LEQuery (WithTop ℤ)) (Matrix (Fin n) (Fin n) (MinTropical (WithTop ℤ))) :=
  apspViaMinPlus fredmanMinPlus minMatQ W

/-- Correctness of `fredmanAPSP`: computes shortest distances for every matrix `W` with no
negative-weight cycle under any honest `≤` oracle on `WithTop ℤ`. -/
theorem isShortestDistances_fredmanAPSP (oracle : {ι : Type} → LEQuery (WithTop ℤ) ι → ι)
    (horacle : ∀ a b, oracle (.le a b) = decide (a ≤ b)) {n : ℕ}
    {W : Matrix (Fin n) (Fin n) (MinTropical (WithTop ℤ))} (hW : NoNegCycle W) :
    IsShortestDistances W ((fredmanAPSP W).eval oracle) :=
  isShortestDistances_apspViaMinPlus oracle (eval_fredmanMinPlus oracle horacle)
    (eval_minMatQ oracle horacle) hW

/-- **Comparison-complexity APSP upper bound** (after [Fredman1976]; mergesort-based
comparison-only variant with comparison-counted Kleene matrix additions): for every `n` and every
oracle, `fredmanAPSP W` makes at most `208 * n ^ (5 / 2) * √(⌈log₂ (4 n)⌉ + 1)` scalar comparisons
(no extra `log n` factor). -/
theorem countQueries_fredmanAPSP_le (oracle : {ι : Type} → LEQuery (WithTop ℤ) ι → ι)
    {n : ℕ} (W : Matrix (Fin n) (Fin n) (MinTropical (WithTop ℤ))) :
    (((fredmanAPSP W).countQueries oracle : ℕ) : ℝ) ≤
      208 * (n : ℝ) ^ ((5 : ℝ) / 2) * √((Nat.clog 2 (4 * n) + 1 : ℕ) : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : ∀ (k : ℕ) (M : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) (MinTropical (WithTop ℤ))),
        k = 0 → (apspBlockRec fredmanMinPlus minMatQ k M).countQueries oracle = 0 := by
      rintro _ M rfl
      simp [apspBlockRec]
    simp [fredmanAPSP, apspViaMinPlus, h0 _ _ (by decide : Nat.clog 2 (max 0 1) = 0)]
  let τ : ℕ → ℝ := fun m =>
    12 * (m : ℝ) ^ ((5 : ℝ) / 2) * √((Nat.clog 2 (2 * m) + 1 : ℕ) : ℝ)
  have hmono : Monotone τ := fun a b hab => by
    dsimp only [τ]
    gcongr
  have hdoubleτ (m : ℕ) (_ : 1 ≤ m) : 4 * τ m ≤ τ (2 * m) := by
    dsimp only [τ]
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by positivity) (by positivity),
      ← mul_assoc 4, ← mul_assoc 4 12, mul_comm 4 12, mul_assoc 12 4]
    have h2 : (4 : ℝ) ≤ (2 : ℝ) ^ ((5 : ℝ) / 2) := by
      simpa [show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num] using
        Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num : (2 : ℝ) ≤ 5 / 2)
    have hclog := Nat.clog_mono_right 2 (show 2 * m ≤ 2 * (2 * m) by omega)
    gcongr
  refine (countQueries_apspViaMinPlus_minMatQ_le oracle (fun _ => by dsimp only [τ]; positivity)
    hmono hdoubleτ (countQueries_fredmanMinPlus_le oracle) hn W).trans ?_
  dsimp only [τ]
  rw [show 2 * (2 * n) = 4 * n by ring, Nat.cast_mul, Nat.cast_ofNat,
    Real.mul_rpow (by positivity) (by positivity)]
  have h252 : (2 : ℝ) ^ ((5 : ℝ) / 2) ≤ 17 / 3 := by
    have : ((2 : ℝ) ^ ((5 : ℝ) / 2)) ^ 2 = 32 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
      norm_num
    nlinarith [Real.rpow_nonneg zero_le_two ((5 : ℝ) / 2)]
  have hsq := sq_le_rpow_five_div_two_mul_sqrt hn (Nat.le_add_left 1 (Nat.clog 2 (4 * n)))
  have htau := mul_le_mul_of_nonneg_right h252 (by positivity :
    (0 : ℝ) ≤ 36 * (n : ℝ) ^ ((5 : ℝ) / 2) * √((Nat.clog 2 (4 * n) + 1 : ℕ) : ℝ))
  linarith

end Cslib.Query
