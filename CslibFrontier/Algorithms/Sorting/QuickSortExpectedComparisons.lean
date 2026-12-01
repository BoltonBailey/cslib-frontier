/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Init
public import Cslib.Algorithms.Lean.Query.Sort.IsSort
public import Cslib.Probability.PMF
public import CslibFrontier.Algorithms.Lean.Query.Sort.LEQuery.KeyOracle
public import CslibFrontier.Algorithms.Lean.Query.Sort.LEQuery.QueriedPairs
public import CslibFrontier.Foundations.NumberTheory.Harmonic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Prod
import CslibFrontier.Foundations.GroupTheory.Perm.Last
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Expected Pairwise Comparisons of Randomized QuickSort

Exact comparison-count analysis of randomized QuickSort on distinct keys in the comparison-query
model `Cslib.FreeM (Cslib.Query.LEQuery α)`.

We formalize both:
1. **Priority-driven QuickSort** (`quickSortByPriority`): a deterministic comparison-query program
   in `FreeM (LEQuery α) (List α)` that selects the minimum-priority pivot in the current sublist,
   partitions the remaining elements by comparing each non-pivot element once against the pivot via
   `LEQuery.ask`, and recurses on the two sublists. It is a correct comparison sort
   (`isSort_quickSortByPriority`) for every priority function.
2. **Recursive uniform-pivot randomized QuickSort** (`randQuickSort`): at each nonempty subproblem,
   chooses a pivot uniformly at random from the current subproblem, executes the same
   comparison-query partition step against the oracle, and recurses independently on the two
   resulting subproblems.

We establish three bridges leading to the exact closed-form expectation:
* **Trace characterization** (`mem_queriedPairs_quickSortByPriority_iff`,
  `countQueries_quickSortByPriority`): on any ordering of the `n` distinct ranks `Fin n`, ranks
  `i < j` are compared during the partition trace of `quickSortByPriority` under priority
  permutation `π : Equiv.Perm (Fin n)` if and only if `i` or `j` has minimum priority in `[i, j]`
  (`quicksortCompared π i j`), and the total number of queries equals `quicksortComparisons π`.
* **Global-priority vs. recursive-pivot equivalence** (`randQuickSort_eq_map_priority`): on any
  ordering of `Fin n` and any oracle, the joint distribution of `(output, comparison trace)` under
  recursive independent uniform pivots (`randQuickSort`) equals the pushforward of a single uniform
  global priority permutation `π : Equiv.Perm (Fin n)`.
* **Exact expected comparisons** (`quicksort_pair_compared_card`, `quicksort_expected_comparisons`,
  `randQuickSort_expected_comparisons`): ranks `i < j` are compared in exactly
  `2 * n! / (j - i + 1)` permutations, and for any input list `xs` with pairwise distinct keys in a
  linear order, the expected number of pairwise key comparisons performed by `randQuickSort` is
  `2 * (xs.length + 1) * H_{xs.length} - 4 * xs.length`.

This distinct-key comparison-query count is distinct from the word-RAM instruction count for
3-way partitioning with duplicate keys in `CslibFrontier.Algorithms.WordRAM.Quicksort`.

## Main definitions

* `Cslib.Algorithms.Sorting.QuickSortRun`, `Cslib.Algorithms.Sorting.QuickSortRun.ofProgram`:
  output list and chronological comparison trace of a QuickSort run, and extraction from a
  deterministic `FreeM (LEQuery α)` program.
* `Cslib.Algorithms.Sorting.quickSortByPriority`: priority-driven comparison-query QuickSort
  program in `FreeM (LEQuery α) (List α)`.
* `Cslib.Algorithms.Sorting.randQuickSort`: recursive uniform-pivot randomized QuickSort returning
  a `PMF` over `QuickSortRun α`.
* `Cslib.Algorithms.Sorting.quicksortCompared`: interval-endpoint predicate characterizing when
  ranks `i` and `j` are compared under priority permutation `π`.
* `Cslib.Algorithms.Sorting.quicksortComparisons`: total pairwise comparisons under `π`.

## Main results

* `Cslib.Algorithms.Sorting.isSort_quickSortByPriority`: `quickSortByPriority prio` satisfies
  `Cslib.Query.IsSort`.
* `Cslib.Algorithms.Sorting.randQuickSort_correct`: every run in the support of `randQuickSort`
  outputs a permutation of the input, sorted under any total-order oracle.
* `Cslib.Algorithms.Sorting.mem_queriedPairs_quickSortByPriority_iff`: exact trace characterization
  connecting the partition queries to `quicksortCompared`.
* `Cslib.Algorithms.Sorting.countQueries_quickSortByPriority`: the query count of
  `quickSortByPriority` on any ordering of `Fin n` equals `quicksortComparisons π`.
* `Cslib.Algorithms.Sorting.randQuickSort_eq_map_priority`: exact distributional equivalence
  between recursive independent uniform pivots and a uniform global priority permutation.
* `Cslib.Algorithms.Sorting.quicksort_pair_compared_card`: for `i < j`, exactly
  `2 * n! / (j - i + 1)` permutations compare `i` and `j`.
* `Cslib.Algorithms.Sorting.quicksort_expected_comparisons`: the uniform average of
  `quicksortComparisons π` over `Equiv.Perm (Fin n)` equals `2 * (n + 1) * H_n - 4 * n`.
* `Cslib.Algorithms.Sorting.randQuickSort_expected_comparisons`: for any list `xs` with distinct
  keys in a linear order, the expected number of comparisons of `randQuickSort` is
  `2 * (xs.length + 1) * H_{xs.length} - 4 * xs.length`.

## References

The three textbooks below derive the pairwise comparison probability `2 / (j - i + 1)` and the
resulting indicator sum before bounding it asymptotically; this module evaluates that sum in exact
closed form `2 * (n + 1) * H_n - 4 * n`.

* [T. H. Cormen, C. E. Leiserson, R. L. Rivest and C. Stein, *Introduction to
  Algorithms*][CLRS2009], Section 7.4.2.
* [R. Motwani and P. Raghavan, *Randomized Algorithms*][MotwaniRaghavan95], Chapter 1
  (Introduction, Theorem 1.1, pp. 4–6).
* [M. Mitzenmacher and E. Upfal, *Probability and Computing*][MitzenmacherUpfal2017], Section 2.5.
-/

public section

namespace Cslib.Algorithms.Sorting

open Cslib Cslib.Query
open scoped BigOperators ENNReal

/-! ## Execution records and comparison-query partition -/

/-- One execution record of QuickSort: the returned list and the chronological list of `(a, b)`
comparison queries (`a ≤ b`?) performed during the run. -/
structure QuickSortRun (α : Type) where
  /-- Output list produced by QuickSort. -/
  output : List α
  /-- Chronological list of `(a, b)` comparison queries executed during the run. -/
  comparisons : List (α × α)

/-- Record the output and chronological comparison trace of a deterministic comparison-query
sorting program against `oracle`. -/
@[expose] def QuickSortRun.ofProgram {α : Type}
    (oracle : {ι : Type} → LEQuery α ι → ι) (prog : FreeM (LEQuery α) (List α)) :
    QuickSortRun α :=
  ⟨prog.eval oracle, LEQuery.queriedPairs oracle prog⟩

private theorem queriedPairs_ask {α : Type}
    (oracle : {ι : Type} → LEQuery α ι → ι) (a b : α) :
    LEQuery.queriedPairs oracle (LEQuery.ask a b) = [(a, b)] := by
  have h : LEQuery.ask a b = FreeM.lift (.le a b) >>= pure := (bind_pure _).symm
  rw [h, LEQuery.queriedPairs_liftBind, LEQuery.queriedPairs_pure]

private theorem queriedPairs_bind {α β γ : Type}
    (oracle : {ι : Type} → LEQuery α ι → ι)
    (t : FreeM (LEQuery α) β) (f : β → FreeM (LEQuery α) γ) :
    LEQuery.queriedPairs oracle (t >>= f) =
      LEQuery.queriedPairs oracle t ++ LEQuery.queriedPairs oracle (f (t.eval oracle)) := by
  induction t with
  | pure a => simp
  | lift_bind op cont ih =>
    rcases op with ⟨a, b⟩
    simp [FreeM.bind_eq_bind, ih]

private theorem queriedPairs_map {α β γ : Type}
    (oracle : {ι : Type} → LEQuery α ι → ι) (f : β → γ) (t : FreeM (LEQuery α) β) :
    LEQuery.queriedPairs oracle (f <$> t) = LEQuery.queriedPairs oracle t := by
  rw [map_eq_pure_bind, queriedPairs_bind]
  simp

/-- Leftmost index in a nonempty list minimizing `prio`. -/
private def minIndex {α : Type} (prio : α → ℕ) : (xs : List α) → xs ≠ [] → Fin xs.length
  | [_], _ => ⟨0, by simp⟩
  | x :: y :: rest, _ =>
    let i := minIndex prio (y :: rest) (List.cons_ne_nil _ _)
    if prio x ≤ prio ((y :: rest)[i]) then ⟨0, by simp⟩ else i.succ

private theorem minIndex_le {α : Type} (prio : α → ℕ) :
    ∀ (xs : List α) (hxs : xs ≠ []) (j : Fin xs.length),
      prio xs[minIndex prio xs hxs] ≤ prio xs[j]
  | [x], _, j => by
    have hj : j = ⟨0, by simp⟩ := Fin.ext (Nat.lt_one_iff.mp j.isLt)
    subst hj
    exact le_rfl
  | x :: y :: rest, _, j => by
    change prio (x :: y :: rest)[
      if prio x ≤ prio (y :: rest)[minIndex prio (y :: rest) (List.cons_ne_nil _ _)]
      then ⟨0, by simp⟩
      else (minIndex prio (y :: rest) (List.cons_ne_nil _ _)).succ] ≤ _
    split_ifs with hle
    · refine Fin.cases le_rfl (fun k => ?_) j
      exact hle.trans (minIndex_le prio (y :: rest) (List.cons_ne_nil _ _) k)
    · refine Fin.cases ?_ (fun k => ?_) j
      · exact le_of_not_ge hle
      · exact minIndex_le prio (y :: rest) (List.cons_ne_nil _ _) k

private theorem minIndex_eq_of_min {α : Type} (prio : α → ℕ) {xs : List α} (hxs : xs ≠ [])
    (hinj : ∀ i j : Fin xs.length, prio xs[i] = prio xs[j] → i = j)
    {k : Fin xs.length} (hk : ∀ j : Fin xs.length, prio xs[k] ≤ prio xs[j]) :
    minIndex prio xs hxs = k :=
  hinj _ _ (le_antisymm (minIndex_le prio xs hxs k) (hk (minIndex prio xs hxs)))

private theorem minIndex_congr {α : Type} {prio₁ prio₂ : α → ℕ} {xs : List α} (hxs : xs ≠ [])
    (hinj₁ : ∀ i j : Fin xs.length, prio₁ xs[i] = prio₁ xs[j] → i = j)
    (hord : ∀ i j : Fin xs.length, prio₁ xs[i] < prio₁ xs[j] ↔ prio₂ xs[i] < prio₂ xs[j]) :
    minIndex prio₁ xs hxs = minIndex prio₂ xs hxs := by
  have hinj₂ : ∀ i j : Fin xs.length, prio₂ xs[i] = prio₂ xs[j] → i = j := by
    intro i j heq
    by_contra hne
    rcases lt_or_gt_of_ne (fun h => hne (hinj₁ i j h)) with hlt | hlt
    · have := (hord i j).mp hlt; omega
    · have := (hord j i).mp hlt; omega
  symm
  refine minIndex_eq_of_min prio₂ hxs hinj₂ fun j => ?_
  by_contra hlt
  push Not at hlt
  have h1 := (hord j (minIndex prio₁ xs hxs)).mpr hlt
  have h2 := minIndex_le prio₁ xs hxs j
  omega

/-- Result of partitioning a list around a pivot, carrying the exact length conservation and
sublist invariants needed for well-founded recursion without fuel. -/
private structure PartitionRes (α : Type) (xs : List α) where
  lo : List α
  hi : List α
  length_add : lo.length + hi.length = xs.length
  lo_sublist : lo.Sublist xs
  hi_sublist : hi.Sublist xs

/-- Comparison-query partition around pivot `p`: compares each element `x ∈ xs` to `p` once via
`LEQuery.ask x p`, routing elements with `x ≤ p` to `lo` and the rest to `hi`. -/
private def partitionSub {α : Type} (p : α) :
    (xs : List α) → FreeM (LEQuery α) (PartitionRes α xs)
  | [] => pure ⟨[], [], rfl, .slnil, .slnil⟩
  | x :: xs => do
    let b ← LEQuery.ask x p
    let res ← partitionSub p xs
    if b then
      pure ⟨x :: res.lo, res.hi,
        by have := res.length_add; simp only [List.length_cons]; omega,
        res.lo_sublist.cons_cons x, res.hi_sublist.cons x⟩
    else
      pure ⟨res.lo, x :: res.hi,
        by have := res.length_add; simp only [List.length_cons]; omega,
        res.lo_sublist.cons x, res.hi_sublist.cons_cons x⟩

private theorem eval_partitionSub_lo {α : Type}
    (oracle : {ι : Type} → LEQuery α ι → ι) (p : α) (xs : List α) :
    ((partitionSub p xs).eval oracle).lo = xs.filter (fun x => oracle (.le x p)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [partitionSub, FreeM.eval_bind, LEQuery.eval_ask, List.filter_cons]
    by_cases h : oracle (.le x p) = true <;> simp [h, ih]

private theorem eval_partitionSub_hi {α : Type}
    (oracle : {ι : Type} → LEQuery α ι → ι) (p : α) (xs : List α) :
    ((partitionSub p xs).eval oracle).hi = xs.filter (fun x => !oracle (.le x p)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [partitionSub, FreeM.eval_bind, LEQuery.eval_ask, List.filter_cons]
    by_cases h : oracle (.le x p) = true <;> simp [h, ih]

private theorem queriedPairs_partitionSub {α : Type}
    (oracle : {ι : Type} → LEQuery α ι → ι) (p : α) (xs : List α) :
    LEQuery.queriedPairs oracle (partitionSub p xs) = xs.map (fun x => (x, p)) := by
  induction xs with
  | nil => simp [partitionSub]
  | cons x xs ih =>
    simp only [partitionSub, queriedPairs_bind, queriedPairs_ask, ih, List.map_cons,
      List.singleton_append]
    cases h : oracle (.le x p) <;> simp [h]

private theorem length_filter_eraseIdx_lt {α : Type} (f : α → Bool) {a : α} {tl : List α}
    (idx : Fin (a :: tl).length) :
    (((a :: tl).eraseIdx idx).filter f).length < (a :: tl).length := by
  have h1 : (((a :: tl).eraseIdx idx).filter f).length ≤ ((a :: tl).eraseIdx idx).length :=
    List.length_filter_le f _
  have h2 : ((a :: tl).eraseIdx idx).length = tl.length := by
    simpa using List.length_eraseIdx_of_lt idx.isLt
  simp only [List.length_cons]
  omega

private theorem not_mem_eraseIdx_of_nodup {α : Type} {xs : List α} (hnd : xs.Nodup)
    (idx : Fin xs.length) : xs[idx] ∉ xs.eraseIdx idx :=
  (List.nodup_cons.mp ((List.getElem_cons_eraseIdx_perm idx.isLt).nodup_iff.mpr hnd)).1

private theorem perm_partition_pivot {α : Type} (oracle : {ι : Type} → LEQuery α ι → ι)
    {xs slo shi : List α} {idx : Fin xs.length}
    (hlo : slo.Perm ((xs.eraseIdx idx).filter fun x => oracle (.le x xs[idx])))
    (hhi : shi.Perm ((xs.eraseIdx idx).filter fun x => !oracle (.le x xs[idx]))) :
    (slo ++ xs[idx] :: shi).Perm xs := by
  have hpart := List.filter_append_perm (fun x => oracle (.le x xs[idx])) (xs.eraseIdx idx)
  have herase : (xs[idx] :: xs.eraseIdx idx).Perm xs := List.getElem_cons_eraseIdx_perm idx.isLt
  exact ((hlo.append (hhi.cons xs[idx])).trans List.perm_middle).trans
    ((hpart.cons xs[idx]).trans herase)

private theorem pairwise_partition_pivot {α : Type} (oracle : {ι : Type} → LEQuery α ι → ι)
    (r : α → α → Prop) [DecidableRel r] [Std.Total r] [IsTrans α r]
    (horacle : ∀ a b, oracle (.le a b) = decide (r a b))
    {xs slo shi : List α} {idx : Fin xs.length}
    (hlo_perm : slo.Perm ((xs.eraseIdx idx).filter fun x => oracle (.le x xs[idx])))
    (hhi_perm : shi.Perm ((xs.eraseIdx idx).filter fun x => !oracle (.le x xs[idx])))
    (hlo_pw : slo.Pairwise r) (hhi_pw : shi.Pairwise r) :
    (slo ++ xs[idx] :: shi).Pairwise r := by
  have hlo_rel : ∀ x ∈ slo, r x xs[idx] := fun x hx => by
    have hx' := List.mem_filter.mp (hlo_perm.subset hx)
    exact of_decide_eq_true (horacle x xs[idx] ▸ hx'.2)
  have hhi_rel : ∀ y ∈ shi, r xs[idx] y := fun y hy => by
    have hy' := List.mem_filter.mp (hhi_perm.subset hy)
    have hnot : ¬ r y xs[idx] :=
      of_decide_eq_false (by rw [← horacle y xs[idx]]; simpa using hy'.2)
    exact (Std.Total.total (r := r) y xs[idx]).resolve_left hnot
  rw [List.pairwise_append]
  refine ⟨hlo_pw, List.pairwise_cons.mpr ⟨hhi_rel, hhi_pw⟩, fun x hx y hy => ?_⟩
  rcases List.mem_cons.mp hy with rfl | hy'
  · exact hlo_rel x hx
  · exact _root_.trans (hlo_rel x hx) (hhi_rel y hy')

/-! ## Priority-driven comparison-query QuickSort -/

/-- Priority-driven comparison-query QuickSort: selects the element `p` of `xs` minimizing `prio`,
partitions `xs.eraseIdx idx` by comparing each non-pivot element once to `p` via `LEQuery.ask`,
and recurses on the two sublists. -/
def quickSortByPriority {α : Type} (prio : α → ℕ) : List α → FreeM (LEQuery α) (List α)
  | [] => pure []
  | a :: tl =>
    let xs := a :: tl
    let idx := minIndex prio xs (List.cons_ne_nil a tl)
    let p := xs[idx]
    let rest := xs.eraseIdx idx
    do
      let res ← partitionSub p rest
      let slo ← quickSortByPriority prio res.lo
      let shi ← quickSortByPriority prio res.hi
      pure (slo ++ p :: shi)
termination_by xs => xs.length
decreasing_by
  all_goals
    have h1 := res.length_add
    have h2 : rest.length = tl.length := by
      simpa [rest, xs] using List.length_eraseIdx_of_lt idx.isLt
    simp only [List.length_cons]
    omega

private theorem quickSortByPriority_nil {α : Type} (prio : α → ℕ) :
    quickSortByPriority prio [] = pure [] := by
  rw [quickSortByPriority]

private theorem eval_quickSortByPriority_of_ne_nil {α : Type} (prio : α → ℕ)
    (oracle : {ι : Type} → LEQuery α ι → ι) {xs : List α} (hxs : xs ≠ []) :
    let idx := minIndex prio xs hxs
    let p := xs[idx]
    let rest := xs.eraseIdx idx
    let lo := rest.filter (fun x => oracle (.le x p))
    let hi := rest.filter (fun x => !oracle (.le x p))
    (quickSortByPriority prio xs).eval oracle =
      (quickSortByPriority prio lo).eval oracle ++
        p :: (quickSortByPriority prio hi).eval oracle := by
  cases xs with
  | nil => exact absurd rfl hxs
  | cons a tl =>
    rw [quickSortByPriority]
    simp [eval_partitionSub_lo, eval_partitionSub_hi]

private theorem queriedPairs_quickSortByPriority_of_ne_nil {α : Type} (prio : α → ℕ)
    (oracle : {ι : Type} → LEQuery α ι → ι) {xs : List α} (hxs : xs ≠ []) :
    let idx := minIndex prio xs hxs
    let p := xs[idx]
    let rest := xs.eraseIdx idx
    let lo := rest.filter (fun x => oracle (.le x p))
    let hi := rest.filter (fun x => !oracle (.le x p))
    LEQuery.queriedPairs oracle (quickSortByPriority prio xs) =
      rest.map (fun x => (x, p)) ++
        LEQuery.queriedPairs oracle (quickSortByPriority prio lo) ++
        LEQuery.queriedPairs oracle (quickSortByPriority prio hi) := by
  cases xs with
  | nil => exact absurd rfl hxs
  | cons a tl =>
    rw [quickSortByPriority]
    simp [queriedPairs_bind, queriedPairs_map, queriedPairs_partitionSub, eval_partitionSub_lo,
      eval_partitionSub_hi, List.append_assoc]

private theorem quickSortByPriority_perm_and_sorted {α : Type} (prio : α → ℕ)
    (oracle : {ι : Type} → LEQuery α ι → ι) :
    ∀ (xs : List α),
      ((quickSortByPriority prio xs).eval oracle).Perm xs ∧
        ∀ (r : α → α → Prop) [DecidableRel r] [Std.Total r] [IsTrans α r],
          (∀ a b, oracle (.le a b) = decide (r a b)) →
          ((quickSortByPriority prio xs).eval oracle).Pairwise r := by
  suffices ∀ n (xs : List α), xs.length = n →
      ((quickSortByPriority prio xs).eval oracle).Perm xs ∧
        ∀ (r : α → α → Prop) [DecidableRel r] [Std.Total r] [IsTrans α r],
          (∀ a b, oracle (.le a b) = decide (r a b)) →
          ((quickSortByPriority prio xs).eval oracle).Pairwise r from
    fun xs => this xs.length xs rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ m ih =>
    intro xs hn
    cases xs with
    | nil =>
      rw [quickSortByPriority_nil]
      exact ⟨List.Perm.refl [], fun _ _ _ _ _ => List.Pairwise.nil⟩
    | cons a tl =>
      have hne : a :: tl ≠ [] := List.cons_ne_nil _ _
      rw [eval_quickSortByPriority_of_ne_nil prio oracle hne]
      set idx := minIndex prio (a :: tl) hne
      obtain ⟨hpermLo, hsortLo⟩ :=
        ih _ ((length_filter_eraseIdx_lt (fun x => oracle (.le x (a :: tl)[idx])) idx).trans_eq hn)
          _ rfl
      obtain ⟨hpermHi, hsortHi⟩ :=
        ih _ ((length_filter_eraseIdx_lt (fun x => !oracle (.le x (a :: tl)[idx])) idx).trans_eq hn)
          _ rfl
      exact ⟨perm_partition_pivot oracle hpermLo hpermHi,
        fun r _ _ _ horacle => pairwise_partition_pivot oracle r horacle
          hpermLo hpermHi (hsortLo r horacle) (hsortHi r horacle)⟩

/-- `quickSortByPriority prio` is a correct comparison sort for every priority function `prio`:
for any oracle its output is a permutation of the input, and for any total-order oracle its output
is sorted. -/
theorem isSort_quickSortByPriority {α : Type} (prio : α → ℕ) :
    Cslib.Query.IsSort (quickSortByPriority prio) where
  perm xs oracle := (quickSortByPriority_perm_and_sorted prio oracle xs).1
  sorted xs oracle r _ _ _ horacle :=
    (quickSortByPriority_perm_and_sorted prio oracle xs).2 r horacle

private theorem quickSortByPriority_congr_order {α : Type} {prio₁ prio₂ : α → ℕ} :
    ∀ (xs : List α),
      (∀ i j : Fin xs.length, prio₁ xs[i] = prio₁ xs[j] → i = j) →
      (∀ x ∈ xs, ∀ y ∈ xs, prio₁ x < prio₁ y ↔ prio₂ x < prio₂ y) →
      quickSortByPriority prio₁ xs = quickSortByPriority prio₂ xs := by
  suffices ∀ n (xs : List α), xs.length = n →
      (∀ i j : Fin xs.length, prio₁ xs[i] = prio₁ xs[j] → i = j) →
      (∀ x ∈ xs, ∀ y ∈ xs, prio₁ x < prio₁ y ↔ prio₂ x < prio₂ y) →
      quickSortByPriority prio₁ xs = quickSortByPriority prio₂ xs from
    fun xs => this xs.length xs rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ m ih =>
    intro xs hn hinj hord
    cases xs with
    | nil => rw [quickSortByPriority_nil, quickSortByPriority_nil]
    | cons a tl =>
      have hidx : minIndex prio₁ (a :: tl) (List.cons_ne_nil a tl) =
          minIndex prio₂ (a :: tl) (List.cons_ne_nil a tl) :=
        minIndex_congr (List.cons_ne_nil a tl) hinj fun i j =>
          hord _ (List.getElem_mem i.isLt) _ (List.getElem_mem j.isLt)
      have hbody : ∀ (idx₁ idx₂ : Fin (a :: tl).length), idx₁ = idx₂ →
          (do
            let res ← partitionSub (a :: tl)[idx₁] ((a :: tl).eraseIdx idx₁)
            let slo ← quickSortByPriority prio₁ res.lo
            let shi ← quickSortByPriority prio₁ res.hi
            pure (slo ++ (a :: tl)[idx₁] :: shi)) =
          (do
            let res ← partitionSub (a :: tl)[idx₂] ((a :: tl).eraseIdx idx₂)
            let slo ← quickSortByPriority prio₂ res.lo
            let shi ← quickSortByPriority prio₂ res.hi
            pure (slo ++ (a :: tl)[idx₂] :: shi)) := by
        intro idx₁ idx₂ heq
        subst heq
        set idx := idx₁
        set rest := (a :: tl).eraseIdx idx
        have hrest_sub : rest.Sublist (a :: tl) := List.eraseIdx_sublist _ _
        congr 1
        funext res
        have hsub_inj : ∀ (ys : List α), ys.Sublist (a :: tl) →
            ∀ i j : Fin ys.length, prio₁ ys[i] = prio₁ ys[j] → i = j := by
          intro ys hsub i j heq'
          have hnd : (a :: tl).Nodup := by
            rw [List.nodup_iff_injective_getElem]
            intro u v huv
            exact hinj u v (congrArg prio₁ huv)
          have hys_nd : ys.Nodup := hsub.nodup hnd
          obtain ⟨u, hu, hgu⟩ := List.mem_iff_getElem.mp (hsub.subset (List.getElem_mem i.isLt))
          obtain ⟨v, hv, hgv⟩ := List.mem_iff_getElem.mp (hsub.subset (List.getElem_mem j.isLt))
          have huv : (⟨u, hu⟩ : Fin (a :: tl).length) = ⟨v, hv⟩ :=
            hinj ⟨u, hu⟩ ⟨v, hv⟩ (by simpa [hgu, hgv] using heq')
          have hval : ys[i] = ys[j] := by
            simp only [Fin.getElem_fin]
            rw [← hgu, ← hgv]
            exact congrArg (fun k : Fin (a :: tl).length => (a :: tl)[k]) huv
          exact (List.nodup_iff_injective_getElem.mp hys_nd) hval
        have hlo_sub : res.lo.Sublist (a :: tl) := res.lo_sublist.trans hrest_sub
        have hhi_sub : res.hi.Sublist (a :: tl) := res.hi_sublist.trans hrest_sub
        have hrest_len : rest.length = tl.length := by
          simpa [rest] using List.length_eraseIdx_of_lt idx.isLt
        have hlo_lt : res.lo.length < m := by
          have := res.length_add; simp only [List.length_cons] at hn; omega
        have hhi_lt : res.hi.length < m := by
          have := res.length_add; simp only [List.length_cons] at hn; omega
        have hlo_eq := ih res.lo.length hlo_lt res.lo rfl (hsub_inj res.lo hlo_sub)
          (fun x hx y hy => hord x (hlo_sub.subset hx) y (hlo_sub.subset hy))
        have hhi_eq := ih res.hi.length hhi_lt res.hi rfl (hsub_inj res.hi hhi_sub)
          (fun x hx y hy => hord x (hhi_sub.subset hx) y (hhi_sub.subset hy))
        rw [hlo_eq, hhi_eq]
      rw [quickSortByPriority, quickSortByPriority]
      exact hbody _ _ hidx

/-! ## Recursive uniform-pivot randomized QuickSort -/

/-- Recursive randomized QuickSort on `xs : List α` under comparison oracle `oracle`:
on each nonempty subproblem, samples a pivot index uniformly at random from `Fin xs.length`,
partitions the remaining elements by comparing each non-pivot element once to the pivot via
`partitionSub`, and recurses independently on the two resulting sublists. -/
noncomputable def randQuickSort {α : Type}
    (oracle : {ι : Type} → LEQuery α ι → ι) : List α → PMF (QuickSortRun α)
  | [] => pure ⟨[], []⟩
  | a :: tl =>
    let xs := a :: tl
    haveI : Nonempty (Fin xs.length) := ⟨⟨0, by simp [xs]⟩⟩
    do
      let idx ← Cslib.Probability.PMF.uniformOfFintype (Fin xs.length)
      let p := xs[idx]
      let rest := xs.eraseIdx idx
      let partProg := partitionSub p rest
      let res := partProg.eval oracle
      let rLo ← randQuickSort oracle res.lo
      let rHi ← randQuickSort oracle res.hi
      pure ⟨rLo.output ++ p :: rHi.output,
        LEQuery.queriedPairs oracle partProg ++ rLo.comparisons ++ rHi.comparisons⟩
termination_by xs => xs.length
decreasing_by
  all_goals
    have h1 := ((partitionSub (a :: tl)[idx] ((a :: tl).eraseIdx idx)).eval oracle).length_add
    have h2 : ((a :: tl).eraseIdx idx).length = tl.length := by
      simpa [xs] using List.length_eraseIdx_of_lt idx.isLt
    simp only [List.length_cons]
    omega

private theorem randQuickSort_nil {α : Type} (oracle : {ι : Type} → LEQuery α ι → ι) :
    randQuickSort oracle [] = PMF.pure ⟨[], []⟩ := by
  rw [randQuickSort]
  rfl

private theorem randQuickSort_cons {α : Type} (oracle : {ι : Type} → LEQuery α ι → ι)
    (a : α) (tl : List α) :
    randQuickSort oracle (a :: tl) =
      (Cslib.Probability.PMF.uniformOfFintype (Fin (a :: tl).length)).bind fun idx =>
        (randQuickSort oracle
            (((a :: tl).eraseIdx idx).filter fun x => oracle (.le x (a :: tl)[idx]))).bind
          fun rLo =>
          (randQuickSort oracle
              (((a :: tl).eraseIdx idx).filter fun x => !oracle (.le x (a :: tl)[idx]))).bind
            fun rHi =>
              PMF.pure ⟨rLo.output ++ (a :: tl)[idx] :: rHi.output,
                ((a :: tl).eraseIdx idx).map (fun x => (x, (a :: tl)[idx])) ++
                  rLo.comparisons ++ rHi.comparisons⟩ := by
  rw [randQuickSort]
  simp only [eval_partitionSub_lo, eval_partitionSub_hi, queriedPairs_partitionSub]
  rfl

/-- Every run in the support of `randQuickSort oracle xs` outputs a permutation of `xs`, and
whenever `oracle` implements a total transitive relation `r`, that output is sorted by `r`. -/
theorem randQuickSort_correct {α : Type} (oracle : {ι : Type} → LEQuery α ι → ι)
    (xs : List α) {run : QuickSortRun α} (hrun : run ∈ (randQuickSort oracle xs).support) :
    run.output.Perm xs ∧
      ∀ (r : α → α → Prop) [DecidableRel r] [Std.Total r] [IsTrans α r],
        (∀ a b, oracle (.le a b) = decide (r a b)) → run.output.Pairwise r := by
  suffices ∀ n (ys : List α), ys.length = n →
      ∀ {run : QuickSortRun α}, run ∈ (randQuickSort oracle ys).support →
        run.output.Perm ys ∧
          ∀ (r : α → α → Prop) [DecidableRel r] [Std.Total r] [IsTrans α r],
            (∀ a b, oracle (.le a b) = decide (r a b)) → run.output.Pairwise r from
    this xs.length xs rfl hrun
  intro n
  induction n using Nat.strong_induction_on with
  | _ m ih =>
    intro ys hn run hrun
    cases ys with
    | nil =>
      rw [randQuickSort_nil, PMF.support_pure, Set.mem_singleton_iff] at hrun
      subst hrun
      exact ⟨List.Perm.refl [], fun _ _ _ _ _ => List.Pairwise.nil⟩
    | cons a tl =>
      rw [randQuickSort_cons] at hrun
      simp only [PMF.support_bind, Set.mem_iUnion, PMF.support_pure, Set.mem_singleton_iff] at hrun
      obtain ⟨idx, -, rLo, hrLo, rHi, hrHi, rfl⟩ := hrun
      obtain ⟨hpermLo, hsortLo⟩ :=
        ih _ (hn ▸ length_filter_eraseIdx_lt (fun x => oracle (.le x (a :: tl)[idx])) idx)
          _ rfl hrLo
      obtain ⟨hpermHi, hsortHi⟩ :=
        ih _ (hn ▸ length_filter_eraseIdx_lt (fun x => !oracle (.le x (a :: tl)[idx])) idx)
          _ rfl hrHi
      exact ⟨perm_partition_pivot oracle hpermLo hpermHi,
        fun r _ _ _ horacle => pairwise_partition_pivot oracle r horacle
          hpermLo hpermHi (hsortLo r horacle) (hsortHi r horacle)⟩

/-! ## Interval-endpoint comparison predicate and partition-trace characterization -/

/-- Under pivot priority ordering `π : Equiv.Perm (Fin n)` (smaller `π k` means `k` is chosen as
pivot earlier), elements `i` and `j` (`i ≤ j`) are compared iff `i` or `j` has the smallest pivot
time among `{i, i + 1, ..., j}`. -/
@[expose] def quicksortCompared {n : ℕ} (π : Equiv.Perm (Fin n)) (i j : Fin n) : Prop :=
  (∀ k : Fin n, i ≤ k → k ≤ j → π i ≤ π k) ∨
  (∀ k : Fin n, i ≤ k → k ≤ j → π j ≤ π k)

instance instDecidableQuicksortCompared {n : ℕ} (π : Equiv.Perm (Fin n)) (i j : Fin n) :
    Decidable (quicksortCompared π i j) := by
  unfold quicksortCompared
  infer_instance

/-- Total number of pairwise comparisons performed by randomized QuickSort under pivot ordering
`π : Equiv.Perm (Fin n)`. -/
@[expose] def quicksortComparisons {n : ℕ} (π : Equiv.Perm (Fin n)) : ℕ :=
  ((Finset.univ : Finset (Fin n × Fin n)).filter fun p ↦
    p.1 < p.2 ∧ quicksortCompared π p.1 p.2).card

private theorem mem_queriedPairs_quickSortByPriority_mem {α : Type} (prio : α → ℕ)
    (oracle : {ι : Type} → LEQuery α ι → ι) :
    ∀ (xs : List α), xs.Nodup →
      ∀ (a b : α), (a, b) ∈ LEQuery.queriedPairs oracle (quickSortByPriority prio xs) →
        a ∈ xs ∧ b ∈ xs ∧ a ≠ b := by
  suffices ∀ n (xs : List α), xs.length = n → xs.Nodup →
      ∀ (a b : α), (a, b) ∈ LEQuery.queriedPairs oracle (quickSortByPriority prio xs) →
        a ∈ xs ∧ b ∈ xs ∧ a ≠ b from
    fun xs => this xs.length xs rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ m ih =>
    intro xs hn hnd a b hab
    cases xs with
    | nil =>
      rw [quickSortByPriority_nil] at hab
      simp at hab
    | cons x tl =>
      have hne : x :: tl ≠ [] := List.cons_ne_nil _ _
      rw [queriedPairs_quickSortByPriority_of_ne_nil prio oracle hne] at hab
      set idx := minIndex prio (x :: tl) hne
      set p := (x :: tl)[idx]
      set rest := (x :: tl).eraseIdx idx
      set lo := rest.filter (fun y => oracle (.le y p))
      set hi := rest.filter (fun y => !oracle (.le y p))
      have hrest_sub : rest.Sublist (x :: tl) := List.eraseIdx_sublist _ _
      have hrest_nd : rest.Nodup := hrest_sub.nodup hnd
      have hp_not_rest : p ∉ rest := not_mem_eraseIdx_of_nodup hnd idx
      simp only [List.mem_append, List.mem_map, Prod.mk.injEq] at hab
      rcases hab with (⟨y, hy, rfl, rfl⟩ | hlo) | hhi
      · exact ⟨hrest_sub.subset hy, List.getElem_mem idx.isLt, fun h => hp_not_rest (h ▸ hy)⟩
      · obtain ⟨ha, hb, hne'⟩ :=
          ih _ (hn ▸ length_filter_eraseIdx_lt (fun y => oracle (.le y p)) idx)
            _ rfl (hrest_nd.filter _) a b hlo
        exact ⟨hrest_sub.subset (List.mem_filter.mp ha).1,
          hrest_sub.subset (List.mem_filter.mp hb).1, hne'⟩
      · obtain ⟨ha, hb, hne'⟩ :=
          ih _ (hn ▸ length_filter_eraseIdx_lt (fun y => !oracle (.le y p)) idx)
            _ rfl (hrest_nd.filter _) a b hhi
        exact ⟨hrest_sub.subset (List.mem_filter.mp ha).1,
          hrest_sub.subset (List.mem_filter.mp hb).1, hne'⟩

private theorem nodup_unordered_queriedPairs_quickSortByPriority {n : ℕ}
    (π : Equiv.Perm (Fin n)) :
    ∀ (xs : List (Fin n)), xs.Nodup →
      ((LEQuery.queriedPairs (LEQuery.keyOracle id)
        (quickSortByPriority (fun x => (π x).val) xs)).map
        fun q => (min q.1 q.2, max q.1 q.2)).Nodup := by
  suffices ∀ m (xs : List (Fin n)), xs.length = m → xs.Nodup →
      ((LEQuery.queriedPairs (LEQuery.keyOracle id)
        (quickSortByPriority (fun x => (π x).val) xs)).map
        fun q => (min q.1 q.2, max q.1 q.2)).Nodup from
    fun xs => this xs.length xs rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro xs hn hnd
    cases xs with
    | nil =>
      rw [quickSortByPriority_nil]
      simp
    | cons x tl =>
      have hne : x :: tl ≠ [] := List.cons_ne_nil _ _
      rw [queriedPairs_quickSortByPriority_of_ne_nil _ _ hne]
      set idx := minIndex (fun y => (π y).val) (x :: tl) hne
      set p := (x :: tl)[idx]
      set rest := (x :: tl).eraseIdx idx
      set lo := rest.filter (fun y => LEQuery.keyOracle id (.le y p))
      set hi := rest.filter (fun y => !LEQuery.keyOracle id (.le y p))
      have hrest_sub : rest.Sublist (x :: tl) := List.eraseIdx_sublist _ _
      have hrest_nd : rest.Nodup := hrest_sub.nodup hnd
      have hp_not_rest : p ∉ rest := not_mem_eraseIdx_of_nodup hnd idx
      have hlo_lt_p : ∀ y ∈ lo, y < p := by
        intro y hy
        have ⟨hy_rest, hle⟩ := List.mem_filter.mp hy
        have hle' : y ≤ p := of_decide_eq_true (by simpa [LEQuery.keyOracle] using hle)
        exact lt_of_le_of_ne hle' fun h => hp_not_rest (h ▸ hy_rest)
      have hhi_gt_p : ∀ y ∈ hi, p < y := by
        intro y hy
        have ⟨_, hnot⟩ := List.mem_filter.mp hy
        have hnot' : ¬ y ≤ p := of_decide_eq_false (by simpa [LEQuery.keyOracle] using hnot)
        exact lt_of_not_ge hnot'
      have hnd_lo := ih _ ((length_filter_eraseIdx_lt
        (fun y => LEQuery.keyOracle id (.le y p)) idx).trans_eq hn) _ rfl (hrest_nd.filter _)
      have hnd_hi := ih _ ((length_filter_eraseIdx_lt
        (fun y => !LEQuery.keyOracle id (.le y p)) idx).trans_eq hn) _ rfl (hrest_nd.filter _)
      have hnd_root : ((rest.map fun y => (y, p)).map
          fun q => (min q.1 q.2, max q.1 q.2)).Nodup := by
        rw [List.map_map]
        refine hrest_nd.map_on fun y₁ hy₁ y₂ hy₂ h => ?_
        simp only [Function.comp_apply, Prod.mk.injEq] at h
        have hne₁ : y₁ ≠ p := fun heq => hp_not_rest (heq ▸ hy₁)
        have hne₂ : y₂ ≠ p := fun heq => hp_not_rest (heq ▸ hy₂)
        rcases lt_or_gt_of_ne hne₁ with h₁ | h₁ <;> rcases lt_or_gt_of_ne hne₂ with h₂ | h₂
        · rw [min_eq_left h₁.le, min_eq_left h₂.le] at h; exact h.1
        · rw [max_eq_right h₁.le, min_eq_right h₂.le, max_eq_left h₂.le] at h
          exact absurd (h.2 ▸ h₂) (lt_irrefl p)
        · rw [min_eq_right h₁.le, max_eq_left h₁.le, max_eq_right h₂.le] at h
          exact absurd (h.2.symm ▸ h₁) (lt_irrefl p)
        · rw [max_eq_left h₁.le, max_eq_left h₂.le] at h; exact h.2
      simp only [List.map_append]
      rw [List.nodup_append, List.nodup_append]
      refine ⟨⟨hnd_root, hnd_lo, ?_⟩, hnd_hi, ?_⟩
      · intro q hq₁ r hr₂ hqr
        subst hqr
        obtain ⟨⟨a, b⟩, hab, rfl⟩ := List.mem_map.mp hr₂
        obtain ⟨⟨c, d⟩, hcd, heq⟩ := List.mem_map.mp hq₁
        obtain ⟨y, _, hcd_eq⟩ := List.mem_map.mp hcd
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hcd_eq
        obtain ⟨ha, hb, _⟩ :=
          mem_queriedPairs_quickSortByPriority_mem _ _ lo (hrest_nd.filter _) a b hab
        have hmax : max a b < p := max_lt (hlo_lt_p a ha) (hlo_lt_p b hb)
        have hle_max : p ≤ max y p := le_max_right y p
        have hmax_eq : max y p = max a b := congrArg Prod.snd heq
        exact absurd (hmax_eq ▸ hle_max) (not_le_of_gt hmax)
      · intro q hq₁ r hr₂ hqr
        subst hqr
        obtain ⟨⟨a, b⟩, hab, rfl⟩ := List.mem_map.mp hr₂
        obtain ⟨ha, hb, _⟩ :=
          mem_queriedPairs_quickSortByPriority_mem _ _ hi (hrest_nd.filter _) a b hab
        have hmin : p < min a b := lt_min (hhi_gt_p a ha) (hhi_gt_p b hb)
        rcases List.mem_append.mp hq₁ with hroot | hlo
        · obtain ⟨⟨c, d⟩, hcd, heq⟩ := List.mem_map.mp hroot
          obtain ⟨y, _, hcd_eq⟩ := List.mem_map.mp hcd
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hcd_eq
          have hle_min : min y p ≤ p := min_le_right y p
          have hmin_eq : min y p = min a b := congrArg Prod.fst heq
          exact absurd (hmin_eq ▸ hle_min) (not_le_of_gt hmin)
        · obtain ⟨⟨c, d⟩, hcd, heq⟩ := List.mem_map.mp hlo
          obtain ⟨hc, _, _⟩ :=
            mem_queriedPairs_quickSortByPriority_mem _ _ lo (hrest_nd.filter _) c d hcd
          have hlt_min : min c d < p := (min_le_left c d).trans_lt (hlo_lt_p c hc)
          have hmin_eq : min c d = min a b := congrArg Prod.fst heq
          exact absurd (hmin_eq ▸ hlt_min) (not_lt_of_ge hmin.le)

private theorem mem_queriedPairs_quickSortByPriority_nodup_iff {n : ℕ}
    (π : Equiv.Perm (Fin n)) :
    ∀ (xs : List (Fin n)), xs.Nodup →
      ∀ {i j : Fin n}, i ∈ xs → j ∈ xs → i < j →
        (((i, j) ∈ LEQuery.queriedPairs (LEQuery.keyOracle id)
              (quickSortByPriority (fun x => (π x).val) xs) ∨
          (j, i) ∈ LEQuery.queriedPairs (LEQuery.keyOracle id)
              (quickSortByPriority (fun x => (π x).val) xs)) ↔
          (∀ k ∈ xs, i ≤ k → k ≤ j → π i ≤ π k) ∨
          (∀ k ∈ xs, i ≤ k → k ≤ j → π j ≤ π k)) := by
  suffices ∀ m (xs : List (Fin n)), xs.length = m → xs.Nodup →
      ∀ {i j : Fin n}, i ∈ xs → j ∈ xs → i < j →
        (((i, j) ∈ LEQuery.queriedPairs (LEQuery.keyOracle id)
              (quickSortByPriority (fun x => (π x).val) xs) ∨
          (j, i) ∈ LEQuery.queriedPairs (LEQuery.keyOracle id)
              (quickSortByPriority (fun x => (π x).val) xs)) ↔
          (∀ k ∈ xs, i ≤ k → k ≤ j → π i ≤ π k) ∨
          (∀ k ∈ xs, i ≤ k → k ≤ j → π j ≤ π k)) from
    fun xs => this xs.length xs rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro xs hn hnd i j hi hj hij
    cases xs with
    | nil => cases hi
    | cons x tl =>
      have hne : x :: tl ≠ [] := List.cons_ne_nil _ _
      rw [queriedPairs_quickSortByPriority_of_ne_nil _ _ hne]
      set idx := minIndex (fun y => (π y).val) (x :: tl) hne
      set p := (x :: tl)[idx]
      set rest := (x :: tl).eraseIdx idx
      set lo := rest.filter (fun y => LEQuery.keyOracle id (.le y p))
      set hiList := rest.filter (fun y => !LEQuery.keyOracle id (.le y p))
      have hp_mem : p ∈ x :: tl := List.getElem_mem idx.isLt
      have hp_min : ∀ k ∈ x :: tl, π p ≤ π k := by
        intro k hk
        obtain ⟨u, hu, rfl⟩ := List.mem_iff_getElem.mp hk
        exact minIndex_le (fun y => (π y).val) (x :: tl) hne ⟨u, hu⟩
      have hrest_sub : rest.Sublist (x :: tl) := List.eraseIdx_sublist _ _
      have hrest_nd : rest.Nodup := hrest_sub.nodup hnd
      have hmem_rest : ∀ y, y ∈ rest ↔ y ∈ x :: tl ∧ y ≠ p := by
        intro y
        have hperm : (p :: rest).Perm (x :: tl) := List.getElem_cons_eraseIdx_perm idx.isLt
        have hp_not : p ∉ rest := not_mem_eraseIdx_of_nodup hnd idx
        constructor
        · intro hy
          exact ⟨hrest_sub.subset hy, fun h => hp_not (h ▸ hy)⟩
        · rintro ⟨hy, hyne⟩
          rcases List.mem_cons.mp (hperm.symm.subset hy) with rfl | hy'
          · exact absurd rfl hyne
          · exact hy'
      have hmem_lo : ∀ y, y ∈ lo ↔ y ∈ x :: tl ∧ y < p := by
        intro y
        simp only [lo, List.mem_filter, hmem_rest, LEQuery.keyOracle_le, id_eq, decide_eq_true_eq]
        exact ⟨fun ⟨⟨hy, hne'⟩, hle⟩ => ⟨hy, lt_of_le_of_ne hle hne'⟩,
          fun ⟨hy, hlt⟩ => ⟨⟨hy, ne_of_lt hlt⟩, hlt.le⟩⟩
      have hmem_hi : ∀ y, y ∈ hiList ↔ y ∈ x :: tl ∧ p < y := by
        intro y
        simp only [hiList, List.mem_filter, hmem_rest, LEQuery.keyOracle_le, id_eq,
          Bool.not_eq_true', decide_eq_false_iff_not, not_le]
        exact ⟨fun ⟨⟨hy, _⟩, hlt⟩ => ⟨hy, hlt⟩, fun ⟨hy, hlt⟩ => ⟨⟨hy, ne_of_gt hlt⟩, hlt⟩⟩
      have hlo_lt : lo.length < m :=
        hn ▸ length_filter_eraseIdx_lt (fun y => LEQuery.keyOracle id (.le y p)) idx
      have hhi_lt : hiList.length < m :=
        hn ▸ length_filter_eraseIdx_lt (fun y => !LEQuery.keyOracle id (.le y p)) idx
      have h_interval_congr : ∀ (sub : List (Fin n)),
          (∀ k, (k ∈ sub ∧ i ≤ k ∧ k ≤ j) ↔ (k ∈ x :: tl ∧ i ≤ k ∧ k ≤ j)) →
          (((∀ k ∈ sub, i ≤ k → k ≤ j → π i ≤ π k) ∨
            (∀ k ∈ sub, i ≤ k → k ≤ j → π j ≤ π k)) ↔
           ((∀ k ∈ x :: tl, i ≤ k → k ≤ j → π i ≤ π k) ∨
            (∀ k ∈ x :: tl, i ≤ k → k ≤ j → π j ≤ π k))) := by
        intro sub hiff
        constructor <;> rintro (h | h)
        · exact Or.inl fun k hk h1 h2 => h k ((hiff k).mpr ⟨hk, h1, h2⟩).1 h1 h2
        · exact Or.inr fun k hk h1 h2 => h k ((hiff k).mpr ⟨hk, h1, h2⟩).1 h1 h2
        · exact Or.inl fun k hk h1 h2 => h k ((hiff k).mp ⟨hk, h1, h2⟩).1 h1 h2
        · exact Or.inr fun k hk h1 h2 => h k ((hiff k).mp ⟨hk, h1, h2⟩).1 h1 h2
      have hnot_queried : ∀ {sub : List (Fin n)} (hsub_nd : sub.Nodup) (a b : Fin n),
          (a ∉ sub ∨ b ∉ sub) →
          (a, b) ∉ LEQuery.queriedPairs (LEQuery.keyOracle id)
              (quickSortByPriority (fun y => (π y).val) sub) := by
        intro sub hsub_nd a b hnot hab
        have hmem := mem_queriedPairs_quickSortByPriority_mem _ _ sub hsub_nd a b hab
        exact hnot.elim (fun h => h hmem.1) (fun h => h hmem.2.1)
      rcases lt_trichotomy p i with hpi | hpi_eq | hip
      · -- Case `p < i < j`: both `i` and `j` fall into `hiList`.
        have hi_not_lo : i ∉ lo := fun h => not_lt_of_ge hpi.le ((hmem_lo i).mp h).2
        have hlo_none := And.intro
          (hnot_queried (sub := lo) (hrest_nd.filter _) i j (Or.inl hi_not_lo))
          (hnot_queried (sub := lo) (hrest_nd.filter _) j i (Or.inr hi_not_lo))
        have hroot_none : (i, j) ∉ rest.map (fun y => (y, p)) ∧
            (j, i) ∉ rest.map (fun y => (y, p)) := by
          constructor <;> simp only [List.mem_map, Prod.mk.injEq, not_exists, not_and] <;>
            intro y _ _ hjp
          · exact ne_of_gt (hpi.trans hij) hjp.symm
          · exact ne_of_gt hpi hjp.symm
        have hih := ih hiList.length hhi_lt hiList rfl (hrest_nd.filter _)
          ((hmem_hi i).mpr ⟨hi, hpi⟩) ((hmem_hi j).mpr ⟨hj, hpi.trans hij⟩) hij
        simp only [List.mem_append, hroot_none.1, hroot_none.2, hlo_none.1, hlo_none.2,
          false_or, or_false]
        rw [hih]
        exact h_interval_congr hiList fun k => by
          simp only [hmem_hi]
          exact ⟨fun ⟨⟨hk, _⟩, h1, h2⟩ => ⟨hk, h1, h2⟩,
            fun ⟨hk, h1, h2⟩ => ⟨⟨hk, hpi.trans_le h1⟩, h1, h2⟩⟩
      · -- Case `p = i`: `j` is compared directly to pivot `p = i` at the root.
        constructor
        · intro _; exact Or.inl fun k hk _ _ => hpi_eq ▸ hp_min k hk
        · intro _
          refine Or.inr (List.mem_append_left _ (List.mem_append_left _ ?_))
          exact List.mem_map.mpr ⟨j, (hmem_rest j).mpr ⟨hj, hpi_eq ▸ ne_of_gt hij⟩,
            Prod.ext rfl hpi_eq⟩
      · rcases lt_trichotomy p j with hpj | hpj_eq | hjp
        · -- Case `i < p < j`: separated without being compared.
          have hj_not_lo : j ∉ lo := fun h => not_lt_of_ge hpj.le ((hmem_lo j).mp h).2
          have hi_not_hi : i ∉ hiList := fun h => not_lt_of_ge hip.le ((hmem_hi i).mp h).2
          constructor
          · intro h
            simp only [List.mem_append, List.mem_map, Prod.mk.injEq] at h
            rcases h with ((⟨y, _, _, hjp'⟩ | hlo) | hhi) | ((⟨y, _, _, hip'⟩ | hlo) | hhi)
            · exact absurd hjp'.symm (ne_of_gt hpj)
            · exact False.elim (hnot_queried (hrest_nd.filter _) i j (Or.inr hj_not_lo) hlo)
            · exact False.elim (hnot_queried (hrest_nd.filter _) i j (Or.inl hi_not_hi) hhi)
            · exact absurd hip'.symm (ne_of_lt hip)
            · exact False.elim (hnot_queried (hrest_nd.filter _) j i (Or.inl hj_not_lo) hlo)
            · exact False.elim (hnot_queried (hrest_nd.filter _) j i (Or.inr hi_not_hi) hhi)
          · rintro (h | h)
            · have h1 : π i ≤ π p := h p hp_mem hip.le hpj.le
              have h2 : π p ≤ π i := hp_min i hi
              exact absurd (π.injective (le_antisymm h1 h2)) (ne_of_lt hip)
            · have h1 : π j ≤ π p := h p hp_mem hip.le hpj.le
              have h2 : π p ≤ π j := hp_min j hj
              exact absurd (π.injective (le_antisymm h1 h2)) (ne_of_gt hpj)
        · -- Case `p = j`: `i` is compared directly to pivot `p = j` at the root.
          constructor
          · intro _; exact Or.inr fun k hk _ _ => hpj_eq ▸ hp_min k hk
          · intro _
            refine Or.inl (List.mem_append_left _ (List.mem_append_left _ ?_))
            exact List.mem_map.mpr ⟨i, (hmem_rest i).mpr ⟨hi, hpj_eq ▸ ne_of_lt hij⟩,
              Prod.ext rfl hpj_eq⟩
        · -- Case `i < j < p`: both `i` and `j` fall into `lo`.
          have hi_not_hi : i ∉ hiList :=
            fun h => not_lt_of_ge (hij.trans hjp).le ((hmem_hi i).mp h).2
          have hhi_none := And.intro
            (hnot_queried (sub := hiList) (hrest_nd.filter _) i j (Or.inl hi_not_hi))
            (hnot_queried (sub := hiList) (hrest_nd.filter _) j i (Or.inr hi_not_hi))
          have hroot_none : (i, j) ∉ rest.map (fun y => (y, p)) ∧
              (j, i) ∉ rest.map (fun y => (y, p)) := by
            constructor <;> simp only [List.mem_map, Prod.mk.injEq, not_exists, not_and] <;>
              intro y _ _ hjp'
            · exact ne_of_lt hjp hjp'.symm
            · exact ne_of_lt (hij.trans hjp) hjp'.symm
          have hih := ih lo.length hlo_lt lo rfl (hrest_nd.filter _)
            ((hmem_lo i).mpr ⟨hi, hij.trans hjp⟩) ((hmem_lo j).mpr ⟨hj, hjp⟩) hij
          simp only [List.mem_append, hroot_none.1, hroot_none.2, hhi_none.1, hhi_none.2,
            false_or, or_false]
          rw [hih]
          exact h_interval_congr lo fun k => by
            simp only [hmem_lo]
            exact ⟨fun ⟨⟨hk, _⟩, h1, h2⟩ => ⟨hk, h1, h2⟩,
              fun ⟨hk, h1, h2⟩ => ⟨⟨hk, lt_of_le_of_lt h2 hjp⟩, h1, h2⟩⟩

/-- **Partition-trace characterization**: on any ordering `xs` of the `n` distinct ranks `Fin n`,
ranks `i < j` are compared during the partition trace of `quickSortByPriority` under priority
permutation `π` if and only if `i` or `j` has minimum priority in `[i, j]`
(`quicksortCompared π i j`). -/
theorem mem_queriedPairs_quickSortByPriority_iff {n : ℕ} (π : Equiv.Perm (Fin n))
    {xs : List (Fin n)} (hxs : xs.Perm (List.finRange n)) {i j : Fin n} (hij : i < j) :
    ((i, j) ∈ LEQuery.queriedPairs (LEQuery.keyOracle id)
        (quickSortByPriority (fun x => (π x).val) xs) ∨
      (j, i) ∈ LEQuery.queriedPairs (LEQuery.keyOracle id)
        (quickSortByPriority (fun x => (π x).val) xs)) ↔
      quicksortCompared π i j := by
  have hnd : xs.Nodup := hxs.nodup_iff.mpr (List.nodup_finRange n)
  have hmem : ∀ k : Fin n, k ∈ xs := fun k => hxs.symm.subset (List.mem_finRange k)
  rw [mem_queriedPairs_quickSortByPriority_nodup_iff π xs hnd (hmem i) (hmem j) hij]
  simp [quicksortCompared, hmem]

/-- The exact comparison count of `quickSortByPriority` on any ordering `xs` of the `n` distinct
ranks `Fin n` equals `quicksortComparisons π`. -/
theorem countQueries_quickSortByPriority {n : ℕ} (π : Equiv.Perm (Fin n))
    {xs : List (Fin n)} (hxs : xs.Perm (List.finRange n)) :
    (quickSortByPriority (fun x => (π x).val) xs).countQueries (LEQuery.keyOracle id) =
      quicksortComparisons π := by
  have hnd : xs.Nodup := hxs.nodup_iff.mpr (List.nodup_finRange n)
  set tr := LEQuery.queriedPairs (LEQuery.keyOracle id)
    (quickSortByPriority (fun x => (π x).val) xs)
  set pairs := tr.map fun q => (min q.1 q.2, max q.1 q.2)
  have hpairs_nd : pairs.Nodup := nodup_unordered_queriedPairs_quickSortByPriority π xs hnd
  rw [← LEQuery.length_queriedPairs, ← List.length_map (f := fun q : Fin n × Fin n =>
    (min q.1 q.2, max q.1 q.2)), ← List.toFinset_card_of_nodup hpairs_nd]
  unfold quicksortComparisons
  congr 1
  ext ⟨i, j⟩
  simp only [pairs, List.mem_toFinset, List.mem_map, Prod.exists, Prod.mk.injEq,
    Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨a, b, hab, rfl, rfl⟩
    have hne : a ≠ b := (mem_queriedPairs_quickSortByPriority_mem _ _ xs hnd a b hab).2.2
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · rw [min_eq_left hlt.le, max_eq_right hlt.le]
      exact ⟨hlt, (mem_queriedPairs_quickSortByPriority_iff π hxs hlt).mp (Or.inl hab)⟩
    · rw [min_eq_right hlt.le, max_eq_left hlt.le]
      exact ⟨hlt, (mem_queriedPairs_quickSortByPriority_iff π hxs hlt).mp (Or.inr hab)⟩
  · rintro ⟨hij, hcmp⟩
    rcases (mem_queriedPairs_quickSortByPriority_iff π hxs hij).mpr hcmp with h | h
    · exact ⟨i, j, h, min_eq_left hij.le, max_eq_right hij.le⟩
    · exact ⟨j, i, h, min_eq_right hij.le, max_eq_left hij.le⟩

/-! ## Equivalence between recursive uniform pivots and uniform global priorities -/

private noncomputable def permOfMin (m : ℕ) (idx : Fin (m + 1)) (τ : Equiv.Perm (Fin m)) :
    Equiv.Perm (Fin (m + 1)) :=
  (Equiv.ofBijective (Fin.cases idx (idx.succAbove ∘ τ.symm)) (by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun j k h => ?_, rfl⟩
    induction j using Fin.cases with
    | zero =>
      induction k using Fin.cases with
      | zero => rfl
      | succ k' => exact absurd h (Fin.succAbove_ne idx _).symm
    | succ j' =>
      induction k using Fin.cases with
      | zero => exact absurd h (Fin.succAbove_ne idx _)
      | succ k' =>
        simp only [Fin.cases_succ, Function.comp_apply] at h
        exact congrArg Fin.succ (τ.symm.injective (Fin.succAbove_right_injective h)))).symm

private theorem permOfMin_self (m : ℕ) (idx : Fin (m + 1)) (τ : Equiv.Perm (Fin m)) :
    permOfMin m idx τ idx = 0 := by
  apply (permOfMin m idx τ).symm.injective
  simp [permOfMin]

private theorem permOfMin_succAbove (m : ℕ) (idx : Fin (m + 1)) (τ : Equiv.Perm (Fin m))
    (j : Fin m) :
    permOfMin m idx τ (idx.succAbove j) = (τ j).succ := by
  apply (permOfMin m idx τ).symm.injective
  simp [permOfMin]

private noncomputable def permDecomposeMin (m : ℕ) :
    Fin (m + 1) × Equiv.Perm (Fin m) ≃ Equiv.Perm (Fin (m + 1)) :=
  Equiv.ofBijective (fun p => permOfMin m p.1 p.2) (by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, by simp [Fintype.card_perm, Fintype.card_fin, Nat.factorial_succ]⟩
    rintro ⟨idx₁, τ₁⟩ ⟨idx₂, τ₂⟩ h
    have hidx : idx₁ = idx₂ := by
      have h0 := congrArg (fun π : Equiv.Perm (Fin (m + 1)) => π.symm 0) h
      have h1 : (permOfMin m idx₁ τ₁).symm 0 = idx₁ := by simp [permOfMin]
      have h2 : (permOfMin m idx₂ τ₂).symm 0 = idx₂ := by simp [permOfMin]
      exact h1.symm.trans (h0.trans h2)
    subst hidx
    refine Prod.ext rfl (Equiv.ext fun j => ?_)
    have hj := congrArg (fun π : Equiv.Perm (Fin (m + 1)) => π (idx₁.succAbove j)) h
    simp only [permOfMin_succAbove] at hj
    exact Fin.succ_injective _ hj)

private noncomputable def equivSumSplitCombine {l h m : ℕ} (hlh : l + h = m)
    (p : { A : Finset (Fin m) // A.card = l } × Equiv.Perm (Fin l) × Equiv.Perm (Fin h)) :
    Fin l ⊕ Fin h ≃ Fin m :=
  let A := p.1.val
  have hA : A.card = l := p.1.property
  have hAc : Aᶜ.card = h := by
    have := Finset.card_compl A
    simp only [Fintype.card_fin] at this
    omega
  Equiv.ofBijective
    (Sum.elim (fun i => A.orderEmbOfFin hA (p.2.1 i))
      (fun j => Aᶜ.orderEmbOfFin hAc (p.2.2 j)))
    (by
      rw [Fintype.bijective_iff_injective_and_card]
      refine ⟨?_, by simp [hlh]⟩
      intro x y hxy
      rcases x with i₁ | j₁ <;> rcases y with i₂ | j₂
      · simp only [Sum.elim_inl] at hxy
        exact congrArg Sum.inl (p.2.1.injective ((A.orderEmbOfFin hA).injective hxy))
      · simp only [Sum.elim_inl, Sum.elim_inr] at hxy
        have h1 : A.orderEmbOfFin hA (p.2.1 i₁) ∈ A := Finset.orderEmbOfFin_mem A hA _
        have h2 : Aᶜ.orderEmbOfFin hAc (p.2.2 j₂) ∈ Aᶜ := Finset.orderEmbOfFin_mem Aᶜ hAc _
        exact absurd (hxy ▸ h1) (Finset.mem_compl.mp h2)
      · simp only [Sum.elim_inl, Sum.elim_inr] at hxy
        have h1 : Aᶜ.orderEmbOfFin hAc (p.2.2 j₁) ∈ Aᶜ := Finset.orderEmbOfFin_mem Aᶜ hAc _
        have h2 : A.orderEmbOfFin hA (p.2.1 i₂) ∈ A := Finset.orderEmbOfFin_mem A hA _
        exact absurd (hxy.symm ▸ h2) (Finset.mem_compl.mp h1)
      · simp only [Sum.elim_inr] at hxy
        exact congrArg Sum.inr (p.2.2.injective ((Aᶜ.orderEmbOfFin hAc).injective hxy)))

private noncomputable def equivSumSplit {l h m : ℕ} (hlh : l + h = m) :
    ({ A : Finset (Fin m) // A.card = l } × Equiv.Perm (Fin l) × Equiv.Perm (Fin h)) ≃
      (Fin l ⊕ Fin h ≃ Fin m) :=
  Equiv.ofBijective (equivSumSplitCombine hlh) (by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨A₁, hA₁⟩, τ₁_lo, τ₁_hi⟩ ⟨⟨A₂, hA₂⟩, τ₂_lo, τ₂_hi⟩ heq
      have hAeq : A₁ = A₂ := by
        ext x
        have hmem : ∀ (A : Finset (Fin m)) (hA : A.card = l)
            (τ_lo : Equiv.Perm (Fin l)) (τ_hi : Equiv.Perm (Fin h)),
            x ∈ A ↔ ∃ i : Fin l,
              equivSumSplitCombine hlh (⟨A, hA⟩, τ_lo, τ_hi) (Sum.inl i) = x := by
          intro A hA τ_lo τ_hi
          constructor
          · intro hx
            obtain ⟨k, rfl⟩ := (Finset.range_orderEmbOfFin A hA).symm.subset hx
            exact ⟨τ_lo.symm k, by simp [equivSumSplitCombine]⟩
          · rintro ⟨i, rfl⟩
            exact Finset.orderEmbOfFin_mem A hA _
        rw [hmem A₁ hA₁ τ₁_lo τ₁_hi, hmem A₂ hA₂ τ₂_lo τ₂_hi, heq]
      subst hAeq
      have hlo : τ₁_lo = τ₂_lo := Equiv.ext fun i => by
        have hi := congrArg (fun e : Fin l ⊕ Fin h ≃ Fin m => e (Sum.inl i)) heq
        simp only [equivSumSplitCombine, Equiv.ofBijective_apply, Sum.elim_inl] at hi
        exact (A₁.orderEmbOfFin hA₁).injective hi
      have hhi : τ₁_hi = τ₂_hi := Equiv.ext fun j => by
        have hj := congrArg (fun e : Fin l ⊕ Fin h ≃ Fin m => e (Sum.inr j)) heq
        simp only [equivSumSplitCombine, Equiv.ofBijective_apply, Sum.elim_inr] at hj
        exact (A₁ᶜ.orderEmbOfFin _).injective hj
      simp [hlo, hhi]
    · have hcardA : Fintype.card { A : Finset (Fin m) // A.card = l } = m.choose l := by
        let e : { A : Finset (Fin m) // A.card = l } ≃
            (Finset.powersetCard l (Finset.univ : Finset (Fin m))) :=
          { toFun := fun ⟨A, hA⟩ => ⟨A, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ A, hA⟩⟩
            invFun := fun ⟨A, hA⟩ => ⟨A, (Finset.mem_powersetCard.mp hA).2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard,
          Finset.card_univ, Fintype.card_fin]
      have hcard_rhs : Fintype.card (Fin l ⊕ Fin h ≃ Fin m) = m.factorial := by
        have e0 : Fin l ⊕ Fin h ≃ Fin m := finSumFinEquiv.trans (finCongr hlh)
        rw [Fintype.card_congr (Equiv.equivCongr e0 (Equiv.refl (Fin m))),
          Fintype.card_perm, Fintype.card_fin]
      rw [Fintype.card_prod, Fintype.card_prod, hcardA, Fintype.card_perm, Fintype.card_perm,
        Fintype.card_fin, Fintype.card_fin, hcard_rhs, ← mul_assoc]
      have hsub : m - l = h := by omega
      rw [← hsub]
      exact Nat.choose_mul_factorial_mul_factorial (by omega))

private theorem idxOf_getElem_of_nodup {α : Type} [DecidableEq α] {xs : List α} (hnd : xs.Nodup)
    {i : ℕ} (hi : i < xs.length) : xs.idxOf xs[i] = i :=
  have hlt : xs.idxOf xs[i] < xs.length := List.idxOf_lt_length_of_mem (List.getElem_mem hi)
  congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨xs.idxOf xs[i], hlt⟩)
    (a₂ := ⟨i, hi⟩) (List.getElem_idxOf hlt))

private def indexPrio {α : Type} [DecidableEq α] (xs : List α)
    (π : Equiv.Perm (Fin xs.length)) (x : α) : ℕ :=
  if h : x ∈ xs then (π ⟨xs.idxOf x, List.idxOf_lt_length_of_mem h⟩).val else 0

private theorem indexPrio_getElem {α : Type} [DecidableEq α] {xs : List α} (hnd : xs.Nodup)
    (π : Equiv.Perm (Fin xs.length)) {i : ℕ} (hi : i < xs.length) :
    indexPrio xs π xs[i] = (π ⟨i, hi⟩).val := by
  simp only [indexPrio, List.getElem_mem hi, ↓reduceDIte]
  congr 2
  exact Fin.ext (idxOf_getElem_of_nodup hnd hi)

private theorem indexPrio_getElem_fin {α : Type} [DecidableEq α] {xs : List α} (hnd : xs.Nodup)
    (π : Equiv.Perm (Fin xs.length)) (i : Fin xs.length) :
    indexPrio xs π xs[i] = (π i).val :=
  indexPrio_getElem hnd π i.isLt

private theorem getElem_eraseIdx_succAbove {α : Type} {a : α} {tl : List α}
    (idx : Fin (a :: tl).length) (j : Fin tl.length) :
    ((a :: tl).eraseIdx idx)[j.val]'(by
      rw [List.length_eraseIdx_of_lt idx.isLt]; simp) =
      (a :: tl)[(idx.succAbove j).val]'((idx.succAbove j).isLt) := by
  rw [List.getElem_eraseIdx]
  by_cases h : j.val < idx.val
  · simp [h, Fin.succAbove, Fin.lt_def]
  · simp [h, Fin.succAbove, Fin.lt_def]

private theorem quickSortByPriority_congr_branch {α : Type} [DecidableEq α]
    {a : α} {tl sub : List α} (hnd : (a :: tl).Nodup)
    (hsub : sub.Sublist (a :: tl)) (idx : Fin (a :: tl).length)
    (τ : Equiv.Perm (Fin tl.length)) (τ_sub : Equiv.Perm (Fin sub.length))
    (S : Finset (Fin tl.length)) (hS : S.card = sub.length)
    (emb : Fin sub.length → Fin tl.length)
    (hemb_get : ∀ i : Fin sub.length,
      sub[i] = (a :: tl)[(idx.succAbove (emb i)).val]'((idx.succAbove (emb i)).isLt))
    (hemb_τ : ∀ i : Fin sub.length, τ (emb i) = S.orderEmbOfFin hS (τ_sub i)) :
    quickSortByPriority (indexPrio (a :: tl) (permDecomposeMin tl.length (idx, τ))) sub =
      quickSortByPriority (indexPrio sub τ_sub) sub := by
  have hsub_nd : sub.Nodup := hsub.nodup hnd
  set π : Equiv.Perm (Fin (a :: tl).length) := permDecomposeMin tl.length (idx, τ)
  have hπ_def : π = permOfMin tl.length idx τ := rfl
  refine quickSortByPriority_congr_order sub ?_ ?_
  · intro i j hij
    obtain ⟨u, hu, hgu⟩ := List.mem_iff_getElem.mp (hsub.subset (List.getElem_mem i.isLt))
    obtain ⟨v, hv, hgv⟩ := List.mem_iff_getElem.mp (hsub.subset (List.getElem_mem j.isLt))
    simp only [Fin.getElem_fin] at hij
    rw [← hgu, ← hgv, indexPrio_getElem hnd, indexPrio_getElem hnd] at hij
    have huv : (⟨u, hu⟩ : Fin (a :: tl).length) = ⟨v, hv⟩ := π.injective (Fin.ext hij)
    have hval : sub[i] = sub[j] := by
      simp only [Fin.getElem_fin]
      rw [← hgu, ← hgv]
      exact congrArg (fun k : Fin (a :: tl).length => (a :: tl)[k]) huv
    exact (List.nodup_iff_injective_getElem.mp hsub_nd) hval
  · intro x hx y hy
    obtain ⟨i, hi', rfl⟩ := List.mem_iff_getElem.mp hx
    obtain ⟨j, hj', rfl⟩ := List.mem_iff_getElem.mp hy
    let fi : Fin sub.length := ⟨i, hi'⟩
    let fj : Fin sub.length := ⟨j, hj'⟩
    have hget_i := hemb_get fi
    have hget_j := hemb_get fj
    change indexPrio (a :: tl) π sub[fi] < indexPrio (a :: tl) π sub[fj] ↔
      indexPrio sub τ_sub sub[fi] < indexPrio sub τ_sub sub[fj]
    rw [indexPrio_getElem_fin hsub_nd τ_sub fi, indexPrio_getElem_fin hsub_nd τ_sub fj]
    rw [hget_i, hget_j, indexPrio_getElem hnd π, indexPrio_getElem hnd π]
    simp only [hπ_def, Fin.eta, permOfMin_succAbove, hemb_τ, Fin.val_succ, Nat.add_lt_add_iff_right]
    change S.orderEmbOfFin hS (τ_sub fi) < S.orderEmbOfFin hS (τ_sub fj) ↔ τ_sub fi < τ_sub fj
    exact (S.orderEmbOfFin hS).lt_iff_lt

private theorem randQuickSort_eq_map_indexPriority {α : Type} [DecidableEq α]
    (oracle : {ι : Type} → LEQuery α ι → ι) :
    ∀ (xs : List α), xs.Nodup →
      randQuickSort oracle xs =
        (Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin xs.length))).map
          (fun π => QuickSortRun.ofProgram oracle
            (quickSortByPriority (indexPrio xs π) xs)) := by
  suffices ∀ n (xs : List α), xs.length = n → xs.Nodup →
      randQuickSort oracle xs =
        (Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin xs.length))).map
          (fun π => QuickSortRun.ofProgram oracle
            (quickSortByPriority (indexPrio xs π) xs)) from
    fun xs => this xs.length xs rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro xs hn hnd
    cases xs with
    | nil =>
      rw [randQuickSort_nil]
      have huniq : Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin 0)) = PMF.pure 1 := by
        ext π
        have hπ : π = 1 := Subsingleton.elim π 1
        subst hπ
        simp
      change PMF.pure ⟨[], []⟩ =
        (Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin 0))).map
          (fun π => QuickSortRun.ofProgram oracle
            (quickSortByPriority (indexPrio [] π) []))
      rw [huniq, PMF.pure_map]
      simp [QuickSortRun.ofProgram, quickSortByPriority_nil]
    | cons a tl =>
      set xs := a :: tl
      set m := tl.length
      have hne : xs ≠ [] := List.cons_ne_nil _ _
      rw [randQuickSort_cons]
      have hstep1 :
          (Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin (m + 1)))).map
            (fun π => QuickSortRun.ofProgram oracle
              (quickSortByPriority (indexPrio xs π) xs)) =
          (Cslib.Probability.PMF.uniformOfFintype (Fin (m + 1))).bind fun idx =>
            (Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin m))).map fun τ =>
              QuickSortRun.ofProgram oracle
                (quickSortByPriority (indexPrio xs (permDecomposeMin m (idx, τ))) xs) := by
        rw [← Cslib.Probability.PMF.uniformOfFintype_map_equiv (permDecomposeMin m),
          PMF.map_comp, ← Cslib.Probability.PMF.uniformOfFintype_prod, PMF.map_bind]
        congr 1; funext idx
        rw [PMF.map_comp]
        rfl
      change _ = (Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin (m + 1)))).map
        (fun π => QuickSortRun.ofProgram oracle (quickSortByPriority (indexPrio xs π) xs))
      rw [hstep1]
      congr 1; funext idx
      set p := xs[idx]
      set rest := xs.eraseIdx idx
      set lo := rest.filter (fun x => oracle (.le x p))
      set hi := rest.filter (fun x => !oracle (.le x p))
      have hrest_len : rest.length = m := by
        simpa [rest, m] using List.length_eraseIdx_of_lt idx.isLt
      have hrest_sub : rest.Sublist xs := List.eraseIdx_sublist _ _
      have hrest_nd : rest.Nodup := hrest_sub.nodup hnd
      have hlo_nd : lo.Nodup := hrest_nd.filter _
      have hhi_nd : hi.Nodup := hrest_nd.filter _
      have hlh : lo.length + hi.length = m := by
        have hperm := List.filter_append_perm (fun x => oracle (.le x p)) rest
        have hlen_eq : lo.length + hi.length = rest.length := by
          simpa [lo, hi, List.length_append] using hperm.length_eq
        omega
      have hm : m + 1 = n := hn
      have hlo_lt : lo.length < n := by omega
      have hhi_lt : hi.length < n := by omega
      rw [ih lo.length hlo_lt lo rfl hlo_nd, ih hi.length hhi_lt hi rfl hhi_nd]
      let splitEquiv : Fin lo.length ⊕ Fin hi.length ≃ Fin m :=
        { toFun := Sum.elim
            (fun i => ⟨rest.idxOf lo[i], by
              have hmem : lo[i] ∈ rest := (List.mem_filter.mp (List.getElem_mem i.isLt)).1
              rw [← hrest_len]; exact List.idxOf_lt_length_of_mem hmem⟩)
            (fun j => ⟨rest.idxOf hi[j], by
              have hmem : hi[j] ∈ rest := (List.mem_filter.mp (List.getElem_mem j.isLt)).1
              rw [← hrest_len]; exact List.idxOf_lt_length_of_mem hmem⟩)
          invFun := fun k =>
            have hk : k.val < rest.length := by omega
            if hb : oracle (.le rest[k.val] p) then
              Sum.inl ⟨lo.idxOf rest[k.val],
                List.idxOf_lt_length_of_mem (List.mem_filter.mpr ⟨List.getElem_mem hk, hb⟩)⟩
            else
              Sum.inr ⟨hi.idxOf rest[k.val],
                List.idxOf_lt_length_of_mem (List.mem_filter.mpr ⟨List.getElem_mem hk, by
                  simpa using hb⟩)⟩
          left_inv := fun x => by
            rcases x with i | j
            · have hb : oracle (.le lo[i] p) = true :=
                (List.mem_filter.mp (List.getElem_mem i.isLt)).2
              simp only [Sum.elim_inl, List.getElem_idxOf, hb, ↓reduceDIte]
              exact congrArg Sum.inl (Fin.ext (by
                simpa [Fin.getElem_fin] using idxOf_getElem_of_nodup hlo_nd i.isLt))
            · have hb : ¬ oracle (.le hi[j] p) = true := by
                have := (List.mem_filter.mp (List.getElem_mem j.isLt)).2
                simpa using this
              simp only [Sum.elim_inr, List.getElem_idxOf, hb]
              exact congrArg Sum.inr (Fin.ext (by
                simpa [Fin.getElem_fin] using idxOf_getElem_of_nodup hhi_nd j.isLt))
          right_inv := fun k => by
            have hk : k.val < rest.length := by omega
            dsimp only
            split_ifs with hb
            · simp only [Sum.elim_inl]
              have hmem : rest[k.val] ∈ lo := List.mem_filter.mpr ⟨List.getElem_mem hk, hb⟩
              have hget : lo[lo.idxOf rest[k.val]]'(List.idxOf_lt_length_of_mem hmem) =
                  rest[k.val] := List.getElem_idxOf _
              exact Fin.ext (by
                simp only [Fin.getElem_fin, hget]
                exact idxOf_getElem_of_nodup hrest_nd hk)
            · simp only [Sum.elim_inr]
              have hmem : rest[k.val] ∈ hi :=
                List.mem_filter.mpr ⟨List.getElem_mem hk, by simpa using hb⟩
              have hget : hi[hi.idxOf rest[k.val]]'(List.idxOf_lt_length_of_mem hmem) =
                  rest[k.val] := List.getElem_idxOf _
              exact Fin.ext (by
                simp only [Fin.getElem_fin, hget]
                exact idxOf_getElem_of_nodup hrest_nd hk) }
      let eτ : ({ A : Finset (Fin m) // A.card = lo.length } ×
          Equiv.Perm (Fin lo.length) × Equiv.Perm (Fin hi.length)) ≃ Equiv.Perm (Fin m) :=
        (equivSumSplit hlh).trans
          { toFun := fun σ => splitEquiv.symm.trans σ
            invFun := fun τ => splitEquiv.trans τ
            left_inv := fun σ => Equiv.ext fun x => by simp
            right_inv := fun τ => Equiv.ext fun k => by simp }
      have : Nonempty { A : Finset (Fin m) // A.card = lo.length } :=
        ⟨⟨Finset.univ.map (Fin.castLEEmb (by omega : lo.length ≤ m)), by simp⟩⟩
      have hrun_eq : ∀ (A : { A : Finset (Fin m) // A.card = lo.length })
          (τ_lo : Equiv.Perm (Fin lo.length)) (τ_hi : Equiv.Perm (Fin hi.length)),
          QuickSortRun.ofProgram oracle
              (quickSortByPriority
                (indexPrio xs (permDecomposeMin m (idx, eτ (A, τ_lo, τ_hi)))) xs) =
            let rLo := QuickSortRun.ofProgram oracle (quickSortByPriority (indexPrio lo τ_lo) lo)
            let rHi := QuickSortRun.ofProgram oracle (quickSortByPriority (indexPrio hi τ_hi) hi)
            ⟨rLo.output ++ p :: rHi.output,
              rest.map (fun x => (x, p)) ++ rLo.comparisons ++ rHi.comparisons⟩ := by
        intro A τ_lo τ_hi
        set τ := eτ (A, τ_lo, τ_hi)
        set π := permDecomposeMin m (idx, τ)
        have hπ_def : π = permOfMin m idx τ := rfl
        have hmin_idx : minIndex (indexPrio xs π) xs hne = idx := by
          refine minIndex_eq_of_min (indexPrio xs π) hne ?_ ?_
          · intro i j hij
            rw [indexPrio_getElem_fin hnd, indexPrio_getElem_fin hnd] at hij
            exact π.injective (Fin.ext hij)
          · intro j
            rw [indexPrio_getElem_fin hnd, indexPrio_getElem_fin hnd, hπ_def, permOfMin_self]
            exact Nat.zero_le _
        have hlo_congr : quickSortByPriority (indexPrio xs π) lo =
            quickSortByPriority (indexPrio lo τ_lo) lo :=
          quickSortByPriority_congr_branch hnd ((List.filter_sublist).trans hrest_sub)
            idx τ τ_lo A.val A.property (fun i => splitEquiv (Sum.inl i))
            (fun i => by
              rw [← getElem_eraseIdx_succAbove idx (splitEquiv (Sum.inl i))]
              exact (List.getElem_idxOf _).symm)
            (fun i => by simp [τ, eτ, equivSumSplit, equivSumSplitCombine])
        have hAc : A.valᶜ.card = hi.length := by
          have := Finset.card_compl A.val
          simp only [Fintype.card_fin] at this
          have := A.property
          omega
        have hhi_congr : quickSortByPriority (indexPrio xs π) hi =
            quickSortByPriority (indexPrio hi τ_hi) hi :=
          quickSortByPriority_congr_branch hnd ((List.filter_sublist).trans hrest_sub)
            idx τ τ_hi A.valᶜ hAc (fun j => splitEquiv (Sum.inr j))
            (fun j => by
              rw [← getElem_eraseIdx_succAbove idx (splitEquiv (Sum.inr j))]
              exact (List.getElem_idxOf _).symm)
            (fun j => by simp [τ, eτ, equivSumSplit, equivSumSplitCombine])
        simp only [QuickSortRun.ofProgram,
          eval_quickSortByPriority_of_ne_nil (indexPrio xs π) oracle hne,
          queriedPairs_quickSortByPriority_of_ne_nil (indexPrio xs π) oracle hne,
          hmin_idx]
        change QuickSortRun.mk
            ((quickSortByPriority (indexPrio xs π) lo).eval oracle ++
              p :: (quickSortByPriority (indexPrio xs π) hi).eval oracle)
            (rest.map (fun x => (x, p)) ++
              LEQuery.queriedPairs oracle (quickSortByPriority (indexPrio xs π) lo) ++
              LEQuery.queriedPairs oracle (quickSortByPriority (indexPrio xs π) hi)) = _
        rw [hlo_congr, hhi_congr]
      rw [← Cslib.Probability.PMF.uniformOfFintype_map_equiv eτ, PMF.map_comp]
      rw [← Cslib.Probability.PMF.uniformOfFintype_prod, PMF.map_bind]
      have hconst : ∀ A : { A : Finset (Fin m) // A.card = lo.length },
          ((Cslib.Probability.PMF.uniformOfFintype
              (Equiv.Perm (Fin lo.length) × Equiv.Perm (Fin hi.length))).map
            fun q => (A, q)).map
              ((fun τ => QuickSortRun.ofProgram oracle
                (quickSortByPriority (indexPrio xs (permDecomposeMin m (idx, τ))) xs)) ∘ eτ) =
          ((Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin lo.length))).map
              (fun τ_lo => QuickSortRun.ofProgram oracle
                (quickSortByPriority (indexPrio lo τ_lo) lo))).bind fun rLo =>
            ((Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin hi.length))).map
              (fun τ_hi => QuickSortRun.ofProgram oracle
                (quickSortByPriority (indexPrio hi τ_hi) hi))).bind fun rHi =>
              PMF.pure ⟨rLo.output ++ p :: rHi.output,
                rest.map (fun x => (x, p)) ++ rLo.comparisons ++ rHi.comparisons⟩ := by
        intro A
        calc
          ((Cslib.Probability.PMF.uniformOfFintype
                (Equiv.Perm (Fin lo.length) × Equiv.Perm (Fin hi.length))).map
              fun q => (A, q)).map
                ((fun τ => QuickSortRun.ofProgram oracle
                  (quickSortByPriority (indexPrio xs (permDecomposeMin m (idx, τ))) xs)) ∘ eτ)
              = (Cslib.Probability.PMF.uniformOfFintype
                  (Equiv.Perm (Fin lo.length) × Equiv.Perm (Fin hi.length))).map
                  fun q => QuickSortRun.ofProgram oracle
                    (quickSortByPriority
                      (indexPrio xs (permDecomposeMin m (idx, eτ (A, q)))) xs) := by
                rw [PMF.map_comp]; rfl
          _ = (Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin lo.length))).bind
                fun τ_lo =>
                (Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin hi.length))).bind
                  fun τ_hi =>
                    PMF.pure (QuickSortRun.ofProgram oracle
                      (quickSortByPriority
                        (indexPrio xs (permDecomposeMin m (idx, eτ (A, τ_lo, τ_hi)))) xs)) := by
                rw [← Cslib.Probability.PMF.uniformOfFintype_prod, PMF.map_bind]
                congr 1; funext τ_lo
                rw [PMF.map_comp, ← PMF.bind_pure_comp]
                rfl
          _ = _ := by
                simp only [PMF.bind_map, Function.comp_def]
                congr 1; funext τ_lo
                congr 1; funext τ_hi
                exact congrArg PMF.pure (hrun_eq A τ_lo τ_hi)
      simp_rw [hconst]
      rw [PMF.bind_const]

/-- **Global-priority vs. recursive-pivot equivalence**: for any ordering `xs` of the `n` distinct
ranks `Fin n` and any comparison oracle `oracle`, running recursive uniform-pivot randomized
QuickSort (`randQuickSort oracle xs`) produces the exact same joint distribution over
`(output, comparison trace)` as sampling a single global priority permutation
`π : Equiv.Perm (Fin n)` uniformly at random and running `quickSortByPriority`. -/
theorem randQuickSort_eq_map_priority {n : ℕ}
    (oracle : {ι : Type} → LEQuery (Fin n) ι → ι)
    {xs : List (Fin n)} (hxs : xs.Perm (List.finRange n)) :
    randQuickSort oracle xs =
      (Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin n))).map
        (fun π => QuickSortRun.ofProgram oracle
          (quickSortByPriority (fun x => (π x).val) xs)) := by
  have hnd : xs.Nodup := hxs.nodup_iff.mpr (List.nodup_finRange n)
  have hlen : xs.length = n := by simpa using hxs.length_eq
  rw [randQuickSort_eq_map_indexPriority oracle xs hnd]
  let idxToRank : Fin xs.length ≃ Fin n :=
    Equiv.ofBijective (fun i => xs[i]) (by
      rw [Fintype.bijective_iff_injective_and_card]
      exact ⟨List.nodup_iff_injective_getElem.mp hnd, by simp [hlen]⟩)
  let ePerm : Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin xs.length) :=
    { toFun := fun π => (idxToRank.trans π).trans (finCongr hlen.symm)
      invFun := fun σ => (idxToRank.symm.trans σ).trans (finCongr hlen)
      left_inv := fun π => Equiv.ext fun x => by simp [finCongr]
      right_inv := fun σ => Equiv.ext fun i => by simp [finCongr] }
  rw [← Cslib.Probability.PMF.uniformOfFintype_map_equiv ePerm, PMF.map_comp]
  congr 1; funext π
  simp only [Function.comp_apply, QuickSortRun.ofProgram]
  have hprog : quickSortByPriority (indexPrio xs (ePerm π)) xs =
      quickSortByPriority (fun x => (π x).val) xs := by
    refine quickSortByPriority_congr_order xs ?_ ?_
    · intro i j hij
      rw [indexPrio_getElem_fin hnd, indexPrio_getElem_fin hnd] at hij
      exact (ePerm π).injective (Fin.ext hij)
    · intro x hx y hy
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hy
      rw [indexPrio_getElem hnd _ hi, indexPrio_getElem hnd _ hj]
      simp [ePerm, idxToRank]
  rw [hprog]

/-! ## Exact pairwise comparison counts and harmonic expectation -/

/-- Exact pairwise comparison count: among all `n!` pivot orderings `π`, elements `i < j` are
compared in exactly `2 * n! / (j - i + 1)` permutations. -/
theorem quicksort_pair_compared_card {n : ℕ} {i j : Fin n} (hij : i < j) :
    (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ quicksortCompared π i j).card *
      (j.val - i.val + 1) = 2 * n.factorial := by
  let S : Finset (Fin n) := Finset.Icc i j
  have hiS : i ∈ S := Finset.mem_Icc.mpr ⟨le_rfl, hij.le⟩
  have hjS : j ∈ S := Finset.mem_Icc.mpr ⟨hij.le, le_rfl⟩
  have hS_card : S.card = j.val - i.val + 1 := by
    rw [Fin.card_Icc]
    have hij' : i.val ≤ j.val := hij.le
    omega
  let A (a : Fin n) : Finset (Equiv.Perm (Fin n)) :=
    {π : Equiv.Perm (Fin n) | ∀ k ∈ S, π a ≤ π k}
  let M (a : Fin n) : Finset (Equiv.Perm (Fin n)) :=
    {σ : Equiv.Perm (Fin n) | ∀ u ∈ S, σ u ≤ σ a}
  have hcard_eq : ∀ a : Fin n, (A a).card = (M a).card := by
    intro a
    refine Finset.card_equiv (Equiv.mulLeft Fin.revPerm) fun π => ?_
    simp only [A, M, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.coe_mulLeft,
      Equiv.Perm.mul_apply, Fin.revPerm_apply, Fin.rev_le_rev]
  have hdisj_ij : Disjoint (A i) (A j) := by
    rw [Finset.disjoint_left]
    intro π hπi hπj
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hπi hπj
    exact ne_of_lt hij (π.injective (le_antisymm (hπi j hjS) (hπj i hiS)))
  have hfilter_eq :
      (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ quicksortCompared π i j) = A i ∪ A j := by
    ext π
    rw [Finset.mem_filter, Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    simp [quicksortCompared, S, and_imp]
  have hcard_union : (A i ∪ A j).card = 2 * (M i).card := by
    have hMj : (M j).card = (M i).card := by
      convert Equiv.Perm.card_filter_forall_le_eq hiS hjS using 2 <;>
        exact Finset.ext fun σ => by simp [M]
    rw [Finset.card_union_of_disjoint hdisj_ij, hcard_eq i, hcard_eq j, hMj]
    omega
  have htotal : S.card * (M i).card = n.factorial := by
    have h := Equiv.Perm.card_mul_card_filter_forall_le_eq_factorial hiS
    rw [Fintype.card_fin] at h
    convert h using 3
    exact Finset.ext fun σ => by simp [M]
  rw [hfilter_eq, hcard_union, ← hS_card]
  linarith

private lemma sum_quicksort_pair_probs (n : ℕ) :
    ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.1 < p.2),
      (2 : ℝ) / ((p.2.val - p.1.val + 1 : ℕ) : ℝ) =
      2 * ((n : ℝ) + 1) * (harmonic n : ℝ) - 4 * (n : ℝ) := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    let P := (Finset.univ : Finset (Fin (n + 1) × Fin (n + 1))).filter (fun p ↦ p.1 < p.2)
    let P_old := P.filter fun p ↦ p.2.val < n
    let P_new := P.filter fun p ↦ ¬ p.2.val < n
    have hsplit : P = P_old ∪ P_new := by
      ext p; simp only [P_old, P_new, Finset.mem_union, Finset.mem_filter]; tauto
    have hdisj : Disjoint P_old P_new := by
      rw [Finset.disjoint_left]
      intro p h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    change ∑ p ∈ P, (2 : ℝ) / ((p.2.val - p.1.val + 1 : ℕ) : ℝ) = _
    rw [hsplit, Finset.sum_union hdisj]
    have hold : ∑ p ∈ P_old, (2 : ℝ) / ((p.2.val - p.1.val + 1 : ℕ) : ℝ) =
        2 * ((n : ℝ) + 1) * (harmonic n : ℝ) - 4 * (n : ℝ) := by
      rw [← ih]
      refine Finset.sum_bij (fun p hp ↦ (⟨p.1.val, ?_⟩, ⟨p.2.val, ?_⟩)) ?_ ?_ ?_ ?_
      · have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
        have h2 := (Finset.mem_filter.mp hp).2
        exact lt_trans h1 h2
      · exact (Finset.mem_filter.mp hp).2
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
      · intro p₁ _ p₂ _ h
        have h1 : p₁.1.val = p₂.1.val := congrArg (fun q ↦ q.1.val) h
        have h2 : p₁.2.val = p₂.2.val := congrArg (fun q ↦ q.2.val) h
        exact Prod.ext (Fin.ext h1) (Fin.ext h2)
      · intro q hq
        refine ⟨(q.1.castSucc, q.2.castSucc), ?_, rfl⟩
        simp only [P_old, P, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc]
        exact ⟨(Finset.mem_filter.mp hq).2, q.2.isLt⟩
      · intro p hp; rfl
    have hnew : ∑ p ∈ P_new, (2 : ℝ) / ((p.2.val - p.1.val + 1 : ℕ) : ℝ) =
        2 * ((harmonic (n + 1) : ℝ) - 1) := by
      have hbij : ∑ p ∈ P_new, (2 : ℝ) / ((p.2.val - p.1.val + 1 : ℕ) : ℝ) =
          ∑ k ∈ Finset.range n, (2 : ℝ) / ((k + 2 : ℕ) : ℝ) := by
        refine Finset.sum_bij (fun p _ ↦ n - 1 - p.1.val) ?_ ?_ ?_ ?_
        · intro p hp
          have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
          have h2 := (Finset.mem_filter.mp hp).2
          have h2eq : p.2.val = n := by have := p.2.isLt; omega
          simp only [Finset.mem_range]
          have : p.1.val < n := by omega
          omega
        · intro p₁ hp₁ p₂ hp₂ h
          have h1a := (Finset.mem_filter.mp (Finset.mem_filter.mp hp₁).1).2
          have h2a := (Finset.mem_filter.mp hp₁).2
          have h1b := (Finset.mem_filter.mp (Finset.mem_filter.mp hp₂).1).2
          have h2b := (Finset.mem_filter.mp hp₂).2
          have h2eq1 : p₁.2.val = n := by have := p₁.2.isLt; omega
          have h2eq2 : p₂.2.val = n := by have := p₂.2.isLt; omega
          have hlt1 : p₁.1.val < n := by omega
          have hlt2 : p₂.1.val < n := by omega
          exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
        · intro k hk
          simp only [Finset.mem_range] at hk
          refine ⟨(⟨n - 1 - k, by omega⟩, ⟨n, by omega⟩), ?_, ?_⟩
          · simp only [P_new, P, Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨?_, by omega⟩
            change n - 1 - k < n
            omega
          · dsimp only; omega
        · intro p hp
          have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
          have h2 := (Finset.mem_filter.mp hp).2
          have h2eq : p.2.val = n := by have := p.2.isLt; omega
          have hlt : p.1.val < n := by omega
          congr 2
          omega
      rw [hbij]
      rw [cast_harmonic (n + 1), Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_add, inv_one, add_sub_cancel_right, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      push_cast
      rw [div_eq_mul_inv]
      ring
    rw [hold, hnew]
    have hstep : (harmonic (n + 1) : ℝ) = (harmonic n : ℝ) + ((n : ℝ) + 1)⁻¹ := by
      rw [cast_harmonic (n + 1), cast_harmonic n, Finset.sum_range_succ]
    rw [hstep]
    have hne : ((n : ℝ) + 1) ≠ 0 := by positivity
    push_cast
    field_simp [hne]
    ring

/-- **Expected Comparisons of Randomized QuickSort (Global Priority Average)**: averaging uniformly
over all `n!` pivot orderings `π : Equiv.Perm (Fin n)`, the expected number of comparisons
`quicksortComparisons π` (which equals the comparison-query count of `quickSortByPriority` on any
ordering of `Fin n`) is `2 * (n + 1) * H_n - 4 * n`. -/
theorem quicksort_expected_comparisons (n : ℕ) :
    (∑ π : Equiv.Perm (Fin n), (quicksortComparisons π : ℝ)) / (n.factorial : ℝ) =
      2 * ((n : ℝ) + 1) * (harmonic n : ℝ) - 4 * (n : ℝ) := by
  let P := (Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.1 < p.2)
  have hsum_eq : (∑ π : Equiv.Perm (Fin n), (quicksortComparisons π : ℝ)) =
      ∑ p ∈ P, ((Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
        quicksortCompared π p.1 p.2).card : ℝ) := by
    have h1 : ∀ π : Equiv.Perm (Fin n), (quicksortComparisons π : ℝ) =
        ∑ p ∈ P, if quicksortCompared π p.1 p.2 then (1 : ℝ) else 0 := by
      intro π
      simp only [quicksortComparisons, P, Finset.sum_boole]
      congr 2
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp [Finset.sum_boole]
  rw [hsum_eq, Finset.sum_div, ← sum_quicksort_pair_probs n]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
  have hcard := quicksort_pair_compared_card hlt
  have hcardR : ((Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
      quicksortCompared π p.1 p.2).card : ℝ) * ((p.2.val - p.1.val + 1 : ℕ) : ℝ) =
      2 * (n.factorial : ℝ) := by
    exact_mod_cast hcard
  have hfac_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hden_ne : ((p.2.val - p.1.val + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [div_eq_div_iff hfac_ne hden_ne]
  linarith

private theorem randQuickSort_map_of_oracle_eq {α β : Type}
    (oracle₁ : {ι : Type} → LEQuery α ι → ι)
    (oracle₂ : {ι : Type} → LEQuery β ι → ι)
    (f : α → β) :
    ∀ (xs : List α),
      (∀ a ∈ xs, ∀ b ∈ xs, oracle₂ (.le (f a) (f b)) = oracle₁ (.le a b)) →
      (randQuickSort oracle₁ xs).map
          (fun r => QuickSortRun.mk (r.output.map f)
            (r.comparisons.map fun q => (f q.1, f q.2))) =
        randQuickSort oracle₂ (xs.map f) := by
  suffices ∀ m (xs : List α), xs.length = m →
      (∀ a ∈ xs, ∀ b ∈ xs, oracle₂ (.le (f a) (f b)) = oracle₁ (.le a b)) →
      (randQuickSort oracle₁ xs).map
          (fun r => QuickSortRun.mk (r.output.map f)
            (r.comparisons.map fun q => (f q.1, f q.2))) =
        randQuickSort oracle₂ (xs.map f) from
    fun xs => this xs.length xs rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro xs hn hagree
    cases xs with
    | nil =>
      rw [randQuickSort_nil, List.map_nil, randQuickSort_nil, PMF.pure_map]
      rfl
    | cons a tl =>
      set xs := a :: tl
      rw [randQuickSort_cons, List.map_cons, randQuickSort_cons, PMF.map_bind]
      let eIdx : Fin xs.length ≃ Fin (f a :: tl.map f).length := finCongr (by simp [xs])
      rw [← Cslib.Probability.PMF.uniformOfFintype_map_equiv eIdx, PMF.bind_map]
      congr 1; funext idx
      set p := xs[idx]
      set rest := xs.eraseIdx idx
      set lo := rest.filter (fun x => oracle₁ (.le x p))
      set hi := rest.filter (fun x => !oracle₁ (.le x p))
      have hp_eq : (f a :: tl.map f)[eIdx idx] = f p := by
        have hlt : idx.val < (xs.map f).length := by
          have := idx.isLt; simp only [xs, List.length_map, List.length_cons] at this ⊢; omega
        change (xs.map f)[idx.val]'hlt = f xs[idx.val]
        simp
      have hrest_eq : (f a :: tl.map f).eraseIdx (eIdx idx) = rest.map f := by
        change (xs.map f).eraseIdx idx.val = (xs.eraseIdx idx.val).map f
        rw [List.eraseIdx_map]
      have hrest_sub : rest.Sublist xs := List.eraseIdx_sublist _ _
      have hp_mem : p ∈ xs := List.getElem_mem idx.isLt
      have hlo_eq : (rest.map f).filter (fun y => oracle₂ (.le y (f p))) = lo.map f := by
        rw [List.filter_map]
        congr 1
        exact List.filter_congr fun x hx => hagree x (hrest_sub.subset hx) p hp_mem
      have hhi_eq : (rest.map f).filter (fun y => !oracle₂ (.le y (f p))) = hi.map f := by
        rw [List.filter_map]
        congr 1
        exact List.filter_congr fun x hx =>
          congrArg (fun b => !b) (hagree x (hrest_sub.subset hx) p hp_mem)
      have hih_lo := ih _ (hn ▸ length_filter_eraseIdx_lt (fun x => oracle₁ (.le x p)) idx)
        lo rfl fun x hx y hy =>
        hagree x (hrest_sub.subset (List.mem_filter.mp hx).1)
          y (hrest_sub.subset (List.mem_filter.mp hy).1)
      have hih_hi := ih _ (hn ▸ length_filter_eraseIdx_lt (fun x => !oracle₁ (.le x p)) idx)
        hi rfl fun x hx y hy =>
        hagree x (hrest_sub.subset (List.mem_filter.mp hx).1)
          y (hrest_sub.subset (List.mem_filter.mp hy).1)
      simp only [Function.comp_apply, hp_eq, hrest_eq, hlo_eq, hhi_eq, ← hih_lo, ← hih_hi,
        PMF.map_bind, PMF.bind_map, PMF.pure_map]
      congr 1; funext rLo
      congr 1; funext rHi
      simp [List.map_map, Function.comp_def]

/-- **Exact Expected Comparison Count of Randomized QuickSort**: for any list `xs` whose keys
`key : α → W` in a linear order are pairwise distinct (`(xs.map key).Nodup`), the expected number
of pairwise key comparisons performed by recursive uniform-pivot randomized QuickSort
(`randQuickSort (LEQuery.keyOracle key) xs`) equals
`2 * (xs.length + 1) * H_{xs.length} - 4 * xs.length`. -/
theorem randQuickSort_expected_comparisons {α : Type} {W : Type*} [LinearOrder W]
    (key : α → W) (xs : List α) (hdistinct : (xs.map key).Nodup) :
    (∑' r, (randQuickSort (LEQuery.keyOracle key) xs r).toReal *
        (r.comparisons.length : ℝ)) =
      2 * ((xs.length : ℝ) + 1) * (harmonic xs.length : ℝ) - 4 * (xs.length : ℝ) := by
  classical
  cases xs with
  | nil =>
    rw [randQuickSort_nil, Cslib.Probability.PMF.tsum_pure_toReal_mul]
    simp
  | cons x₀ xs' =>
    set xs := x₀ :: xs'
    set n := xs.length
    have hpos : 0 < n := by simp [n, xs]
    let T : Finset W := (xs.map key).toFinset
    have hT_card : T.card = n := by
      rw [List.toFinset_card_of_nodup hdistinct, List.length_map]
    let iso : Fin n ≃o T := T.orderIsoOfFin hT_card
    let rank : α → Fin n := fun a =>
      if h : a ∈ xs then iso.symm ⟨key a, List.mem_toFinset.mpr (List.mem_map_of_mem h)⟩
      else ⟨0, hpos⟩
    have hrank_agree : ∀ a ∈ xs, ∀ b ∈ xs,
        LEQuery.keyOracle id (.le (rank a) (rank b)) = LEQuery.keyOracle key (.le a b) := by
      intro a ha b hb
      simp only [LEQuery.keyOracle_le, id_eq, rank, ha, hb, ↓reduceDIte]
      exact decide_eq_decide.mpr (iso.symm.le_iff_le)
    let ys : List (Fin n) := xs.map rank
    have hys_nd : ys.Nodup := by
      have hxs_nd : xs.Nodup := hdistinct.of_map key
      refine hxs_nd.map_on fun a ha b hb hr => ?_
      simp only [rank, ha, hb, ↓reduceDIte] at hr
      have hkey_eq : key a = key b := congrArg Subtype.val (iso.symm.injective hr)
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
      have hij : (⟨i, by simpa using hi⟩ : Fin (xs.map key).length) =
          ⟨j, by simpa using hj⟩ :=
        (List.nodup_iff_injective_getElem.mp hdistinct) (by simpa using hkey_eq)
      have hval : i = j := congrArg Fin.val hij
      subst hval; rfl
    have hys_perm : ys.Perm (List.finRange n) := by
      refine (List.perm_ext_iff_of_nodup hys_nd (List.nodup_finRange n)).mpr fun k => ?_
      have huniv : ys.toFinset = Finset.univ := Finset.eq_univ_of_card ys.toFinset (by
        rw [List.toFinset_card_of_nodup hys_nd, Fintype.card_fin]
        simp [ys, n])
      simp [← List.mem_toFinset, huniv]
    have hmap_len :
        (randQuickSort (LEQuery.keyOracle key) xs).map (fun r => r.comparisons.length) =
          (Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin n))).map
            quicksortComparisons := by
      have h1 := congrArg (fun μ => μ.map fun r : QuickSortRun (Fin n) => r.comparisons.length)
        (randQuickSort_map_of_oracle_eq (LEQuery.keyOracle key) (LEQuery.keyOracle id) rank xs
          hrank_agree)
      simp only [PMF.map_comp, Function.comp_def, List.length_map] at h1
      rw [h1, randQuickSort_eq_map_priority (LEQuery.keyOracle id) hys_perm, PMF.map_comp]
      congr 1; funext π
      simp only [Function.comp_apply, QuickSortRun.ofProgram, LEQuery.length_queriedPairs,
        countQueries_quickSortByPriority π hys_perm]
    have htsum_eq :
        (∑' r, (randQuickSort (LEQuery.keyOracle key) xs r).toReal *
            (r.comparisons.length : ℝ)) =
          ∑' k, (((randQuickSort (LEQuery.keyOracle key) xs).map
            (fun r => r.comparisons.length)) k).toReal * (k : ℝ) := by
      have htsum := Cslib.Probability.PMF.tsum_map_mul
        (randQuickSort (LEQuery.keyOracle key) xs) (fun r => r.comparisons.length)
        (fun k => (k : ℝ≥0∞))
      have hL := ENNReal.tsum_toReal_eq
        (f := fun r => randQuickSort (LEQuery.keyOracle key) xs r * (r.comparisons.length : ℝ≥0∞))
        fun r => ENNReal.mul_ne_top (PMF.apply_ne_top _ r) (ENNReal.natCast_ne_top _)
      have hR := ENNReal.tsum_toReal_eq
        (f := fun k => ((randQuickSort (LEQuery.keyOracle key) xs).map
          (fun r => r.comparisons.length)) k * (k : ℝ≥0∞))
        fun k => ENNReal.mul_ne_top (PMF.apply_ne_top _ k) (ENNReal.natCast_ne_top _)
      simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast] at hL hR
      exact hL.symm.trans ((congrArg ENNReal.toReal htsum.symm).trans hR)
    rw [htsum_eq, hmap_len]
    have hpush := Cslib.Probability.PMF.tsum_toReal_map_mul_natCast
      (Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin n)))
      quicksortComparisons (fun k => k)
    rw [hpush]
    simp only [Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_perm,
      Fintype.card_fin, ENNReal.toReal_inv, ENNReal.toReal_natCast, inv_mul_eq_div,
      ← Finset.sum_div]
    exact quicksort_expected_comparisons n

end Cslib.Algorithms.Sorting
