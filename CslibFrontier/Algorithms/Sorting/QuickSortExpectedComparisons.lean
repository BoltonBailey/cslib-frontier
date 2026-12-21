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
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Probability.Uniform
import CslibFrontier.Tactic.UniformRelabel
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Logic.Equiv.Fintype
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
open Cslib.ForMathlib.Equiv.Perm (card_filter_forall_le_eq
  card_mul_card_filter_forall_le_eq_factorial)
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

/-- `minIndex` only reads the comparisons `prio x ≤ prio y` between entries of the list. -/
private theorem minIndex_congr {α : Type} {prio₁ prio₂ : α → ℕ} :
    ∀ (xs : List α) (hxs : xs ≠ []),
      (∀ x ∈ xs, ∀ y ∈ xs, prio₁ x ≤ prio₁ y ↔ prio₂ x ≤ prio₂ y) →
      minIndex prio₁ xs hxs = minIndex prio₂ xs hxs
  | [_], _, _ => rfl
  | x :: y :: rest, _, hord => by
    have ih := minIndex_congr (y :: rest) (List.cons_ne_nil _ _) fun a ha b hb =>
      hord a (.tail _ ha) b (.tail _ hb)
    have hx := hord x (.head _) ((y :: rest)[minIndex prio₂ (y :: rest) (List.cons_ne_nil _ _)])
      (.tail _ (List.getElem_mem _))
    simp only [minIndex, ih, hx]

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
      of_decide_eq_false (horacle y xs[idx] ▸ by simpa using hy'.2)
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

/-- One unfolding of `quickSortByPriority` on a nonempty list, at a named pivot position. -/
private theorem quickSortByPriority_cons_of_minIndex {α : Type} (prio : α → ℕ) {a : α}
    {tl : List α} {idx : Fin (a :: tl).length}
    (h : minIndex prio (a :: tl) (List.cons_ne_nil a tl) = idx) :
    quickSortByPriority prio (a :: tl) = (do
      let res ← partitionSub (a :: tl)[idx] ((a :: tl).eraseIdx idx)
      let slo ← quickSortByPriority prio res.lo
      let shi ← quickSortByPriority prio res.hi
      pure (slo ++ (a :: tl)[idx] :: shi)) := by
  subst h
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
  intro xs
  induction xs using (measure List.length).wf.induction with | h xs ih => ?_
  cases xs with
  | nil =>
    rw [quickSortByPriority_nil]
    exact ⟨List.Perm.refl [], fun _ _ _ _ _ => List.Pairwise.nil⟩
  | cons a tl =>
    have hne : a :: tl ≠ [] := List.cons_ne_nil _ _
    rw [eval_quickSortByPriority_of_ne_nil prio oracle hne]
    set idx := minIndex prio (a :: tl) hne
    obtain ⟨hpermLo, hsortLo⟩ :=
      ih _ (length_filter_eraseIdx_lt (fun x => oracle (.le x (a :: tl)[idx])) idx)
    obtain ⟨hpermHi, hsortHi⟩ :=
      ih _ (length_filter_eraseIdx_lt (fun x => !oracle (.le x (a :: tl)[idx])) idx)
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

/-- Priority-driven QuickSort only reads the comparisons `prio x ≤ prio y` between entries of the
list. -/
private theorem quickSortByPriority_congr_order {α : Type} {prio₁ prio₂ : α → ℕ} (xs : List α)
    (hord : ∀ x ∈ xs, ∀ y ∈ xs, prio₁ x ≤ prio₁ y ↔ prio₂ x ≤ prio₂ y) :
    quickSortByPriority prio₁ xs = quickSortByPriority prio₂ xs := by
  induction xs using (measure List.length).wf.induction with | h xs ih => ?_
  cases xs with
  | nil => rw [quickSortByPriority_nil, quickSortByPriority_nil]
  | cons a tl =>
    rw [quickSortByPriority_cons_of_minIndex prio₁ (minIndex_congr _ _ hord),
      quickSortByPriority_cons_of_minIndex prio₂ rfl]
    refine congrArg _ (funext fun res => ?_)
    have hrest_len : ((a :: tl).eraseIdx (minIndex prio₂ (a :: tl) (List.cons_ne_nil a tl))).length
        = tl.length := (List.length_eraseIdx_of_lt (Fin.isLt _)).trans (by simp)
    have hsub {s : List α} (hs : s.Sublist (a :: tl)) :
        ∀ x ∈ s, ∀ y ∈ s, prio₁ x ≤ prio₁ y ↔ prio₂ x ≤ prio₂ y :=
      fun x hx y hy => hord x (hs.subset hx) y (hs.subset hy)
    have := res.length_add
    rw [ih res.lo (show _ < tl.length + 1 by omega)
        (hsub (res.lo_sublist.trans (List.eraseIdx_sublist _ _))),
      ih res.hi (show _ < tl.length + 1 by omega)
        (hsub (res.hi_sublist.trans (List.eraseIdx_sublist _ _)))]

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
  induction xs using (measure List.length).wf.induction generalizing run with
  | h ys ih => ?_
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
      ih _ (length_filter_eraseIdx_lt (fun x => oracle (.le x (a :: tl)[idx])) idx) hrLo
    obtain ⟨hpermHi, hsortHi⟩ :=
      ih _ (length_filter_eraseIdx_lt (fun x => !oracle (.le x (a :: tl)[idx])) idx) hrHi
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
  intro xs
  induction xs using (measure List.length).wf.induction with | h xs ih => ?_
  intro hnd a b hab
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
    · obtain ⟨ha, hb, hne'⟩ := ih _ (length_filter_eraseIdx_lt _ idx) (hrest_nd.filter _) a b hlo
      exact ⟨hrest_sub.subset (List.mem_filter.mp ha).1,
        hrest_sub.subset (List.mem_filter.mp hb).1, hne'⟩
    · obtain ⟨ha, hb, hne'⟩ := ih _ (length_filter_eraseIdx_lt _ idx) (hrest_nd.filter _) a b hhi
      exact ⟨hrest_sub.subset (List.mem_filter.mp ha).1,
        hrest_sub.subset (List.mem_filter.mp hb).1, hne'⟩

private theorem nodup_unordered_queriedPairs_quickSortByPriority {n : ℕ}
    (π : Equiv.Perm (Fin n)) :
    ∀ (xs : List (Fin n)), xs.Nodup →
      ((LEQuery.queriedPairs (LEQuery.keyOracle id)
        (quickSortByPriority (fun x => (π x).val) xs)).map
        fun q => (min q.1 q.2, max q.1 q.2)).Nodup := by
  intro xs
  induction xs using (measure List.length).wf.induction with | h xs ih => ?_
  intro hnd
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
    have hrest_nd : rest.Nodup := (List.eraseIdx_sublist _ _).nodup hnd
    have hp_not_rest : p ∉ rest := not_mem_eraseIdx_of_nodup hnd idx
    have hlo_lt_p : ∀ y ∈ lo, y < p := fun y hy =>
      lt_of_le_of_ne
        (of_decide_eq_true (by simpa [LEQuery.keyOracle] using (List.mem_filter.mp hy).2))
        fun h => hp_not_rest (h ▸ (List.mem_filter.mp hy).1)
    have hhi_gt_p : ∀ y ∈ hi, p < y := fun y hy =>
      lt_of_not_ge
        (of_decide_eq_false (by simpa [LEQuery.keyOracle] using (List.mem_filter.mp hy).2))
    have hlo_max : ∀ q ∈ (LEQuery.queriedPairs (LEQuery.keyOracle id)
        (quickSortByPriority (fun y => (π y).val) lo)).map fun q => (min q.1 q.2, max q.1 q.2),
        q.2 < p := by
      intro q hq
      obtain ⟨⟨a, b⟩, hab, rfl⟩ := List.mem_map.mp hq
      obtain ⟨ha, hb, _⟩ :=
        mem_queriedPairs_quickSortByPriority_mem _ _ lo (hrest_nd.filter _) a b hab
      exact max_lt (hlo_lt_p a ha) (hlo_lt_p b hb)
    have hhi_min : ∀ q ∈ (LEQuery.queriedPairs (LEQuery.keyOracle id)
        (quickSortByPriority (fun y => (π y).val) hi)).map fun q => (min q.1 q.2, max q.1 q.2),
        p < q.1 := by
      intro q hq
      obtain ⟨⟨a, b⟩, hab, rfl⟩ := List.mem_map.mp hq
      obtain ⟨ha, hb, _⟩ :=
        mem_queriedPairs_quickSortByPriority_mem _ _ hi (hrest_nd.filter _) a b hab
      exact lt_min (hhi_gt_p a ha) (hhi_gt_p b hb)
    have hnd_root : ((rest.map fun y => (y, p)).map
        fun q => (min q.1 q.2, max q.1 q.2)).Nodup := by
      rw [List.map_map]
      refine hrest_nd.map_on fun y₁ _ y₂ _ h => ?_
      simp only [Function.comp_apply, Prod.mk.injEq] at h
      have h1 := congrArg Fin.val h.1
      have h2 := congrArg Fin.val h.2
      simp only [Fin.val_min, Fin.val_max] at h1 h2
      exact Fin.ext (by omega)
    simp only [List.map_append]
    rw [List.nodup_append, List.nodup_append]
    refine ⟨⟨hnd_root, ih _ (length_filter_eraseIdx_lt _ idx) (hrest_nd.filter _),
      fun q hq _ hr hqr => ?_⟩, ih _ (length_filter_eraseIdx_lt _ idx) (hrest_nd.filter _),
      fun q hq _ hr hqr => ?_⟩
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hq
      obtain ⟨y, _, rfl⟩ := List.mem_map.mp hw
      exact not_le_of_gt (hlo_max _ (hqr ▸ hr)) (le_max_right y p)
    · have hlt := hhi_min _ (hqr ▸ hr)
      rcases List.mem_append.mp hq with hroot | hlo
      · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hroot
        obtain ⟨y, _, rfl⟩ := List.mem_map.mp hw
        exact not_le_of_gt hlt (min_le_right y p)
      · obtain ⟨⟨a, b⟩, _, rfl⟩ := List.mem_map.mp hlo
        exact not_lt_of_ge hlt.le (min_le_max.trans_lt (hlo_max _ hlo))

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
  intro xs
  induction xs using (measure List.length).wf.induction with | h xs ih => ?_
  intro hnd i j hi hj hij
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
    have hp_min : ∀ k ∈ x :: tl, π p ≤ π k := fun k hk => by
      obtain ⟨u, hu, rfl⟩ := List.mem_iff_getElem.mp hk
      exact minIndex_le (fun y => (π y).val) (x :: tl) hne ⟨u, hu⟩
    have hrest_sub : rest.Sublist (x :: tl) := List.eraseIdx_sublist _ _
    have hrest_nd : rest.Nodup := hrest_sub.nodup hnd
    have hmem_rest (y : Fin n) : y ∈ rest ↔ y ∈ x :: tl ∧ y ≠ p :=
      ⟨fun hy => ⟨hrest_sub.subset hy,
          fun h => not_mem_eraseIdx_of_nodup hnd idx (by simpa [p, h] using hy)⟩,
        fun ⟨hy, hyne⟩ =>
          (List.mem_cons.mp
            ((List.getElem_cons_eraseIdx_perm idx.isLt).symm.subset hy)).resolve_left hyne⟩
    have hmem_lo (y : Fin n) : y ∈ lo ↔ y ∈ x :: tl ∧ y < p := by
      simp only [lo, List.mem_filter, hmem_rest, LEQuery.keyOracle_le, id_eq, decide_eq_true_eq]
      exact ⟨fun ⟨⟨hy, hne'⟩, hle⟩ => ⟨hy, lt_of_le_of_ne hle hne'⟩,
        fun ⟨hy, hlt⟩ => ⟨⟨hy, ne_of_lt hlt⟩, hlt.le⟩⟩
    have hmem_hi (y : Fin n) : y ∈ hiList ↔ y ∈ x :: tl ∧ p < y := by
      simp only [hiList, List.mem_filter, hmem_rest, LEQuery.keyOracle_le, id_eq,
        Bool.not_eq_true', decide_eq_false_iff_not, not_le]
      exact ⟨fun ⟨⟨hy, _⟩, hlt⟩ => ⟨hy, hlt⟩, fun ⟨hy, hlt⟩ => ⟨⟨hy, ne_of_gt hlt⟩, hlt⟩⟩
    have h_interval_congr {sub : List (Fin n)}
        (hiff : ∀ k, i ≤ k → k ≤ j → (k ∈ sub ↔ k ∈ x :: tl)) :
        ((∀ k ∈ sub, i ≤ k → k ≤ j → π i ≤ π k) ∨
          (∀ k ∈ sub, i ≤ k → k ≤ j → π j ≤ π k)) ↔
        ((∀ k ∈ x :: tl, i ≤ k → k ≤ j → π i ≤ π k) ∨
          (∀ k ∈ x :: tl, i ≤ k → k ≤ j → π j ≤ π k)) :=
      or_congr
        (forall_congr' fun k => ⟨fun h hk h1 h2 => h ((hiff k h1 h2).mpr hk) h1 h2,
          fun h hk h1 h2 => h ((hiff k h1 h2).mp hk) h1 h2⟩)
        (forall_congr' fun k => ⟨fun h hk h1 h2 => h ((hiff k h1 h2).mpr hk) h1 h2,
          fun h hk h1 h2 => h ((hiff k h1 h2).mp hk) h1 h2⟩)
    have hnot_queried {sub : List (Fin n)} (hsub_nd : sub.Nodup) (a b : Fin n)
        (hnot : a ∉ sub ∨ b ∉ sub) :
        (a, b) ∉ LEQuery.queriedPairs (LEQuery.keyOracle id)
            (quickSortByPriority (fun y => (π y).val) sub) := fun hab =>
      let hmem := mem_queriedPairs_quickSortByPriority_mem _ _ sub hsub_nd a b hab
      hnot.elim (· hmem.1) (· hmem.2.1)
    have hlo_nd : lo.Nodup := hrest_nd.filter _
    have hhi_nd : hiList.Nodup := hrest_nd.filter _
    have hroot_none (hpi : p ≠ i) (hpj : p ≠ j) :
        (i, j) ∉ rest.map (fun y => (y, p)) ∧ (j, i) ∉ rest.map (fun y => (y, p)) := by
      simp [List.mem_map, hpi, hpj]
    rcases lt_trichotomy p i with hpi | hpi_eq | hip
    · have hi_not_lo : i ∉ lo := fun h => not_lt_of_ge hpi.le ((hmem_lo i).mp h).2
      have hroot := hroot_none hpi.ne (hpi.trans hij).ne
      simp only [List.mem_append, hroot.1, hroot.2,
        hnot_queried hlo_nd i j (Or.inl hi_not_lo),
        hnot_queried hlo_nd j i (Or.inr hi_not_lo), false_or]
      rw [ih hiList (length_filter_eraseIdx_lt _ idx) hhi_nd
        ((hmem_hi i).mpr ⟨hi, hpi⟩) ((hmem_hi j).mpr ⟨hj, hpi.trans hij⟩) hij]
      exact h_interval_congr fun k h1 _ => by
        simp only [hmem_hi, and_iff_left_iff_imp]
        exact fun _ => hpi.trans_le h1
    · exact ⟨fun _ => Or.inl fun k hk _ _ => hpi_eq ▸ hp_min k hk, fun _ =>
        Or.inr (List.mem_append_left _ (List.mem_append_left _
          (List.mem_map.mpr ⟨j, (hmem_rest j).mpr ⟨hj, hpi_eq ▸ hij.ne'⟩, hpi_eq ▸ rfl⟩)))⟩
    · rcases lt_trichotomy p j with hpj | hpj_eq | hjp
      · have hj_not_lo : j ∉ lo := fun h => not_lt_of_ge hpj.le ((hmem_lo j).mp h).2
        have hi_not_hi : i ∉ hiList := fun h => not_lt_of_ge hip.le ((hmem_hi i).mp h).2
        have hroot := hroot_none hip.ne' hpj.ne
        constructor
        · simp only [List.mem_append, hroot.1, hroot.2,
            hnot_queried hlo_nd i j (Or.inr hj_not_lo),
            hnot_queried hhi_nd i j (Or.inl hi_not_hi),
            hnot_queried hlo_nd j i (Or.inl hj_not_lo),
            hnot_queried hhi_nd j i (Or.inr hi_not_hi), or_self, IsEmpty.forall_iff]
        · rintro (h | h)
          · exact False.elim
              (hip.ne (π.injective (le_antisymm (h p hp_mem hip.le hpj.le) (hp_min i hi))))
          · exact False.elim
              (hpj.ne' (π.injective (le_antisymm (h p hp_mem hip.le hpj.le) (hp_min j hj))))
      · exact ⟨fun _ => Or.inr fun k hk _ _ => hpj_eq ▸ hp_min k hk, fun _ =>
          Or.inl (List.mem_append_left _ (List.mem_append_left _
            (List.mem_map.mpr ⟨i, (hmem_rest i).mpr ⟨hi, hpj_eq ▸ hij.ne⟩, hpj_eq ▸ rfl⟩)))⟩
      · have hi_not_hi : i ∉ hiList :=
          fun h => not_lt_of_ge (hij.trans hjp).le ((hmem_hi i).mp h).2
        have hroot := hroot_none (hij.trans hjp).ne' hjp.ne'
        simp only [List.mem_append, hroot.1, hroot.2,
          hnot_queried hhi_nd i j (Or.inl hi_not_hi),
          hnot_queried hhi_nd j i (Or.inr hi_not_hi), false_or, or_false]
        rw [ih lo (length_filter_eraseIdx_lt _ idx) hlo_nd
          ((hmem_lo i).mpr ⟨hi, hij.trans hjp⟩) ((hmem_lo j).mpr ⟨hj, hjp⟩) hij]
        exact h_interval_congr fun k _ h2 => by
          simp only [hmem_lo, and_iff_left_iff_imp]
          exact fun _ => lt_of_le_of_lt h2 hjp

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

/-- The priority permutation of `Fin (m + 1)` that gives position `idx` the least priority `0` and
orders the remaining positions `idx.succAbove j` by `τ`. -/
private def permOfMin {m : ℕ} (idx : Fin (m + 1)) (τ : Equiv.Perm (Fin m)) :
    Equiv.Perm (Fin (m + 1)) :=
  (finSuccEquiv' idx).trans ((Equiv.optionCongr τ).trans (finSuccEquiv m).symm)

@[simp] private theorem permOfMin_self {m : ℕ} (idx : Fin (m + 1)) (τ : Equiv.Perm (Fin m)) :
    permOfMin idx τ idx = 0 := by
  simp [permOfMin]

@[simp] private theorem permOfMin_succAbove {m : ℕ} (idx : Fin (m + 1)) (τ : Equiv.Perm (Fin m))
    (j : Fin m) : permOfMin idx τ (idx.succAbove j) = (τ j).succ := by
  simp [permOfMin]

/-- A uniform priority permutation is a uniform least-priority position together with an
independent uniform order of the other positions. -/
private theorem uniformOfFintype_map_eq_bind_permOfMin {m : ℕ} {β : Type}
    (F : Equiv.Perm (Fin (m + 1)) → β) :
    (Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin (m + 1)))).map F =
      (Cslib.Probability.PMF.uniformOfFintype (Fin (m + 1))).bind fun idx =>
        (Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin m))).map fun τ =>
          F (permOfMin idx τ) := by
  relabel_uniform (fun p : Fin (m + 1) × Equiv.Perm (Fin m) => permOfMin p.1 p.2)
  · rintro ⟨idx₁, τ₁⟩ ⟨idx₂, τ₂⟩ h
    simp only at h
    obtain rfl : idx₁ = idx₂ :=
      (permOfMin idx₂ τ₂).injective (by rw [permOfMin_self, ← h, permOfMin_self])
    exact Prod.ext rfl (Equiv.ext fun j => Fin.succ_injective _ (by
      simpa using DFunLike.congr_fun h (idx₁.succAbove j)))
  · simp [Fintype.card_perm, Nat.factorial_succ]

/-- The relative order of the values of a tuple `u`: `rank u i` is the position of `u i` once
the values of `u` are sorted. -/
private def rank {l m : ℕ} (u : Fin l → Fin m) : Equiv.Perm (Fin l) :=
  (Tuple.sort u)⁻¹

private theorem rank_le_rank_iff {l m : ℕ} {u : Fin l → Fin m} (hu : Function.Injective u)
    (i j : Fin l) : rank u i ≤ rank u j ↔ u i ≤ u j := by
  have hmono : StrictMono (u ∘ Tuple.sort u) :=
    (Tuple.monotone_sort u).strictMono_of_injective (hu.comp (Tuple.sort u).injective)
  simpa [rank] using (hmono.le_iff_le (a := rank u i) (b := rank u j)).symm

private theorem rank_comp_perm {l m : ℕ} {u : Fin l → Fin m} (hu : Function.Injective u)
    (c : Equiv.Perm (Fin l)) : rank (u ∘ c) = rank u * c := by
  have hsort : Tuple.sort (u ∘ c) = c⁻¹ * Tuple.sort u := Equiv.ext fun i =>
    (hu.comp c.injective) (congrFun (Tuple.unique_monotone (Tuple.monotone_sort (u ∘ c))
      (f := u ∘ c) (τ := c⁻¹ * Tuple.sort u) (by
        convert Tuple.monotone_sort u using 1
        funext j
        simp)) i)
  simp [rank, hsort]

/-- The relative orders of a uniform permutation on two disjoint blocks of positions are
independent and uniform. -/
private theorem uniformOfFintype_map_rank_pair {l h m : ℕ} (f : Fin l ↪ Fin m) (g : Fin h ↪ Fin m)
    (hfg : ∀ i j, f i ≠ g j) :
    (Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin m))).map
        (fun τ : Equiv.Perm (Fin m) => (rank (τ ∘ f), rank (τ ∘ g))) =
      Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin l) × Equiv.Perm (Fin h)) := by
  refine Cslib.Probability.PMF.uniformOfFintype_map_of_mul_shift fun ⟨c, d⟩ =>
    ⟨Equiv.mulRight (c.viaFintypeEmbedding f * d.viaFintypeEmbedding g), fun τ => ?_⟩
  have hf (i : Fin l) : (c.viaFintypeEmbedding f * d.viaFintypeEmbedding g) (f i) = f (c i) := by
    rw [Equiv.Perm.mul_apply, Equiv.Perm.viaFintypeEmbedding_apply_notMem_range d g
      (fun ⟨j, hj⟩ => hfg i j hj.symm), Equiv.Perm.viaFintypeEmbedding_apply_image]
  have hg (j : Fin h) : (c.viaFintypeEmbedding f * d.viaFintypeEmbedding g) (g j) = g (d j) := by
    rw [Equiv.Perm.mul_apply, Equiv.Perm.viaFintypeEmbedding_apply_image,
      Equiv.Perm.viaFintypeEmbedding_apply_notMem_range c f (fun ⟨i, hi⟩ => hfg i _ hi)]
  rw [Prod.mk_mul_mk, ← rank_comp_perm (τ.injective.comp f.injective),
    ← rank_comp_perm (τ.injective.comp g.injective)]
  congr 2 <;> ext <;> simp only [Function.comp_apply, Equiv.coe_mulRight, Equiv.Perm.mul_apply τ,
    hf, hg]

/-- The position in `rest` of each entry of a duplicate-free sublist `sub`, with `m = rest.length`.
-/
private def subPos {α : Type} [DecidableEq α] {rest sub : List α} {m : ℕ} (hm : rest.length = m)
    (hsub : ∀ x ∈ sub, x ∈ rest) (hnd : sub.Nodup) : Fin sub.length ↪ Fin m where
  toFun i := ⟨rest.idxOf sub[i], hm ▸ List.idxOf_lt_length_of_mem (hsub _ (List.getElem_mem _))⟩
  inj' i j h := Fin.ext <| (hnd.getElem_inj_iff).mp <|
    (List.idxOf_inj (hsub _ (List.getElem_mem _))).mp (Fin.val_eq_of_eq h)

private theorem getElem_subPos {α : Type} [DecidableEq α] {rest sub : List α} {m : ℕ}
    (hm : rest.length = m) (hsub : ∀ x ∈ sub, x ∈ rest) (hnd : sub.Nodup) (i : Fin sub.length) :
    rest[(subPos hm hsub hnd i).val]'(hm ▸ (subPos hm hsub hnd i).isLt) = sub[i] :=
  List.getElem_idxOf _

private def indexPrio {α : Type} [DecidableEq α] (xs : List α)
    (π : Equiv.Perm (Fin xs.length)) (x : α) : ℕ :=
  if h : x ∈ xs then (π ⟨xs.idxOf x, List.idxOf_lt_length_of_mem h⟩).val else 0

private theorem indexPrio_getElem {α : Type} [DecidableEq α] {xs : List α} (hnd : xs.Nodup)
    (π : Equiv.Perm (Fin xs.length)) (i : Fin xs.length) :
    indexPrio xs π xs[(i : ℕ)] = (π i).val := by
  simp [indexPrio, hnd.idxOf_getElem]

private theorem getElem_eraseIdx_succAbove {α : Type} {a : α} {tl : List α}
    (idx : Fin (a :: tl).length) (j : Fin tl.length) :
    ((a :: tl).eraseIdx idx)[j.val]'(by
      rw [List.length_eraseIdx_of_lt idx.isLt]; simp) =
      (a :: tl)[(idx.succAbove j).val]'((idx.succAbove j).isLt) := by
  rw [List.getElem_eraseIdx]
  by_cases h : j.val < idx.val
  · simp [h, Fin.succAbove, Fin.lt_def]
  · simp [h, Fin.succAbove, Fin.lt_def]

/-- Global priorities read through positions `pos` in `xs` and their relative order `τ` on a
sublist `sub` give the same priority-driven QuickSort on `sub`. -/
private theorem quickSortByPriority_indexPrio_sub {α : Type} [DecidableEq α] {xs sub : List α}
    (hnd : xs.Nodup) (hsub : sub.Nodup) (π : Equiv.Perm (Fin xs.length))
    (τ : Equiv.Perm (Fin sub.length)) (pos : Fin sub.length → Fin xs.length)
    (hpos : ∀ i, xs[pos i] = sub[i]) (hτ : ∀ i j, τ i ≤ τ j ↔ π (pos i) ≤ π (pos j)) :
    quickSortByPriority (indexPrio xs π) sub = quickSortByPriority (indexPrio sub τ) sub := by
  have hπ (k : Fin sub.length) : indexPrio xs π sub[(k : ℕ)] = (π (pos k)).val := by
    rw [← indexPrio_getElem hnd]
    exact congrArg _ (by simpa using (hpos k).symm)
  refine quickSortByPriority_congr_order sub fun x hx y hy => ?_
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hx
  obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hy
  simp only [List.get_eq_getElem, hπ, indexPrio_getElem hsub, Fin.val_fin_le, hτ]

private theorem randQuickSort_eq_map_indexPriority {α : Type} [DecidableEq α]
    (oracle : {ι : Type} → LEQuery α ι → ι) :
    ∀ (xs : List α), xs.Nodup →
      randQuickSort oracle xs =
        (Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin xs.length))).map
          (fun π => QuickSortRun.ofProgram oracle
            (quickSortByPriority (indexPrio xs π) xs)) := by
  intro xs
  induction xs using (measure List.length).wf.induction with | h xs ih => ?_
  intro hnd
  cases xs with
  | nil =>
    simp only [randQuickSort_nil, QuickSortRun.ofProgram, quickSortByPriority_nil,
      FreeM.eval_pure, LEQuery.queriedPairs_pure]
    exact (PMF.map_const _ _).symm
  | cons a tl =>
    have hne : a :: tl ≠ [] := List.cons_ne_nil _ _
    rw [randQuickSort_cons]
    refine Eq.trans ?_ (uniformOfFintype_map_eq_bind_permOfMin (m := tl.length) _).symm
    refine congrArg _ (funext fun idx => ?_)
    set p := (a :: tl)[idx]
    set rest := (a :: tl).eraseIdx idx
    set lo := rest.filter fun x => oracle (.le x p)
    set hi := rest.filter fun x => !oracle (.le x p)
    have hrest_nd : rest.Nodup := (List.eraseIdx_sublist _ _).nodup hnd
    have hrest_len : rest.length = tl.length := by
      simpa [rest] using List.length_eraseIdx_of_lt idx.isLt
    have hlo_nd : lo.Nodup := hrest_nd.filter _
    have hhi_nd : hi.Nodup := hrest_nd.filter _
    rw [ih lo (length_filter_eraseIdx_lt _ idx) hlo_nd,
      ih hi (length_filter_eraseIdx_lt _ idx) hhi_nd]
    -- positions in `rest` of the two partition sides
    let fLo := subPos hrest_len (fun _ hx => (List.mem_filter.mp hx).1) hlo_nd
    let fHi := subPos hrest_len (fun _ hx => (List.mem_filter.mp hx).1) hhi_nd
    have hdisj (i : Fin lo.length) (j : Fin hi.length) : fLo i ≠ fHi j := fun h => by
      have hb := (List.mem_filter.mp (List.getElem_mem i.isLt)).2
      have hb' := (List.mem_filter.mp (List.getElem_mem j.isLt)).2
      rw [(List.idxOf_inj (List.mem_filter.mp (List.getElem_mem i.isLt)).1).mp
        (Fin.val_eq_of_eq h)] at hb
      simp only [Bool.not_eq_true'] at hb'
      exact Bool.false_ne_true (hb'.symm.trans hb)
    have hpos {sub : List α} (hsub : ∀ x ∈ sub, x ∈ rest) (hsnd : sub.Nodup) (i : Fin sub.length) :
        (a :: tl)[idx.succAbove (subPos hrest_len hsub hsnd i)] = sub[i] := by
      rw [Fin.getElem_fin, ← getElem_eraseIdx_succAbove]
      exact getElem_subPos hrest_len hsub hsnd i
    -- the relative orders of the two sides, and the run assembled from them
    let R (τ : Equiv.Perm (Fin tl.length)) := (rank (τ ∘ fLo), rank (τ ∘ fHi))
    let G (q : Equiv.Perm (Fin lo.length) × Equiv.Perm (Fin hi.length)) : QuickSortRun α :=
      let rLo := QuickSortRun.ofProgram oracle (quickSortByPriority (indexPrio lo q.1) lo)
      let rHi := QuickSortRun.ofProgram oracle (quickSortByPriority (indexPrio hi q.2) hi)
      ⟨rLo.output ++ p :: rHi.output,
        rest.map (fun x => (x, p)) ++ rLo.comparisons ++ rHi.comparisons⟩
    have hrun (τ : Equiv.Perm (Fin tl.length)) :
        QuickSortRun.ofProgram oracle
            (quickSortByPriority (indexPrio (a :: tl) (permOfMin idx τ)) (a :: tl)) =
          G (R τ) := by
      have hmin : minIndex (indexPrio (a :: tl) (permOfMin idx τ)) (a :: tl) hne = idx :=
        minIndex_eq_of_min _ hne
          (fun i j h => (permOfMin idx τ).injective (Fin.ext (by
            simpa [indexPrio_getElem hnd] using h)))
          fun j => by simp [indexPrio_getElem hnd]
      have hbranch {sub : List α} (hsub : sub.Nodup) (f : Fin sub.length ↪ Fin tl.length)
          (hf : ∀ i, (a :: tl)[idx.succAbove (f i)] = sub[i]) :
          quickSortByPriority (indexPrio (a :: tl) (permOfMin idx τ)) sub =
            quickSortByPriority (indexPrio sub (rank (τ ∘ f))) sub :=
        quickSortByPriority_indexPrio_sub hnd hsub _ _ (fun i => idx.succAbove (f i)) hf
          fun i j => by simp [rank_le_rank_iff (τ.injective.comp f.injective)]
      simp only [QuickSortRun.ofProgram,
        eval_quickSortByPriority_of_ne_nil _ oracle hne,
        queriedPairs_quickSortByPriority_of_ne_nil _ oracle hne, hmin]
      rw [hbranch hlo_nd fLo (hpos _ hlo_nd), hbranch hhi_nd fHi (hpos _ hhi_nd)]
      rfl
    rw [funext hrun, ← Function.comp_def G R, ← PMF.map_comp,
      uniformOfFintype_map_rank_pair fLo fHi hdisj]
    simp only [PMF.bind_map]
    exact Cslib.Probability.PMF.uniformOfFintype_bind_map fun a b => G (a, b)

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
  let idxToRank : Fin xs.length ≃ Fin n :=
    hnd.getEquivOfForallMemList xs fun k => hxs.symm.subset (List.mem_finRange k)
  rw [randQuickSort_eq_map_indexPriority oracle xs hnd]
  relabel_uniform (Equiv.equivCongr idxToRank.symm (finCongr hlen.symm)) with π
  refine congrArg _ (quickSortByPriority_congr_order xs fun x hx y hy => ?_)
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hx
  obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hy
  simp only [List.get_eq_getElem, indexPrio_getElem hnd]
  simp [idxToRank]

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
      convert card_filter_forall_le_eq hiS hjS using 2 <;>
        exact Finset.ext fun σ => by simp [M]
    rw [Finset.card_union_of_disjoint hdisj_ij, hcard_eq i, hcard_eq j, hMj]
    omega
  have htotal : S.card * (M i).card = n.factorial := by
    have h := card_mul_card_filter_forall_le_eq_factorial hiS
    rw [Fintype.card_fin] at h
    convert h using 3
    exact Finset.ext fun σ => by simp [M]
  rw [hfilter_eq, hcard_union, ← hS_card]
  linarith

private lemma sum_quicksort_pair_probs (n : ℕ) :
    ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.1 < p.2),
      (2 : ℝ) / ((p.2.val - p.1.val + 1 : ℕ) : ℝ) =
      2 * ((n : ℝ) + 1) * (harmonic n : ℝ) - 4 * (n : ℝ) := by
  have hiter (m : ℕ) :
      ∑ p ∈ (Finset.univ : Finset (Fin m × Fin m)).filter (fun p ↦ p.1 < p.2),
        (2 : ℝ) / ((p.2.val - p.1.val + 1 : ℕ) : ℝ) =
        ∑ j : Fin m, ∑ i : Fin m,
          if i < j then (2 : ℝ) / ((j.val - i.val + 1 : ℕ) : ℝ) else 0 := by
    rw [Finset.sum_filter, Fintype.sum_prod_type_right]
  rw [hiter]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    have hold : ∑ j : Fin n, ∑ i : Fin (n + 1),
        (if i < j.castSucc then (2 : ℝ) / ((j.castSucc.val - i.val + 1 : ℕ) : ℝ) else 0) =
        2 * ((n : ℝ) + 1) * (harmonic n : ℝ) - 4 * (n : ℝ) := by
      rw [← ih]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Fin.sum_univ_castSucc, ite_eq_right (not_lt.mpr (Fin.le_last j.castSucc)), add_zero]
      simp only [Fin.castSucc_lt_castSucc_iff, Fin.val_castSucc]
    have hnew : ∑ i : Fin (n + 1),
        (if i < Fin.last n then (2 : ℝ) / (((Fin.last n).val - i.val + 1 : ℕ) : ℝ) else 0) =
        2 * ((harmonic (n + 1) : ℝ) - 1) := by
      rw [Fin.sum_univ_castSucc, ite_eq_right (lt_irrefl _), add_zero]
      have hrev : ∑ i : Fin n,
          (if i.castSucc < Fin.last n then
            (2 : ℝ) / (((Fin.last n).val - i.castSucc.val + 1 : ℕ) : ℝ) else 0) =
          ∑ k : Fin n, (2 : ℝ) / ((k.val + 2 : ℕ) : ℝ) := by
        rw [← Equiv.sum_comp Fin.revPerm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [ite_eq_left (Fin.castSucc_lt_last _)]
        congr 2
        rw [Fin.val_last, Fin.val_castSucc, Fin.revPerm_apply, Fin.val_rev,
          Nat.sub_sub_self k.isLt]
      rw [hrev, Fin.sum_univ_eq_sum_range (fun k => (2 : ℝ) / ((k + 2 : ℕ) : ℝ)),
        cast_harmonic (n + 1), Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_add, inv_one, add_sub_cancel_right, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      push_cast
      rw [div_eq_mul_inv]
      ring
    rw [hold, hnew, cast_harmonic (n + 1), cast_harmonic n, Finset.sum_range_succ]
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
  intro xs
  induction xs using (measure List.length).wf.induction with | h xs ih => ?_
  intro hagree
  cases xs with
  | nil =>
    rw [randQuickSort_nil, List.map_nil, randQuickSort_nil, PMF.pure_map]
    rfl
  | cons a tl =>
    set xs := a :: tl
    rw [randQuickSort_cons, List.map_cons, randQuickSort_cons, PMF.map_bind]
    let eIdx : Fin xs.length ≃ Fin (f a :: tl.map f).length := finCongr (by simp [xs])
    relabel_uniform eIdx with idx
    set p := xs[idx]
    set rest := xs.eraseIdx idx
    set lo := rest.filter (fun x => oracle₁ (.le x p))
    set hi := rest.filter (fun x => !oracle₁ (.le x p))
    have hp_eq : (f a :: tl.map f)[eIdx idx] = f p := by
      have hlt : idx.val < (xs.map f).length := by
        simpa [xs] using idx.isLt
      change (xs.map f)[idx.val]'hlt = f xs[idx.val]
      simp
    have hrest_eq : (f a :: tl.map f).eraseIdx (eIdx idx) = rest.map f := by
      change (xs.map f).eraseIdx idx.val = (xs.eraseIdx idx.val).map f
      rw [List.eraseIdx_map]
    have hrest_sub : rest.Sublist xs := List.eraseIdx_sublist _ _
    have hp_mem : p ∈ xs := List.getElem_mem idx.isLt
    have hlo_eq : (rest.map f).filter (fun y => oracle₂ (.le y (f p))) = lo.map f := by
      rw [List.filter_map]
      exact congrArg (List.map f)
        (List.filter_congr fun x hx => hagree x (hrest_sub.subset hx) p hp_mem)
    have hhi_eq : (rest.map f).filter (fun y => !oracle₂ (.le y (f p))) = hi.map f := by
      rw [List.filter_map]
      exact congrArg (List.map f) (List.filter_congr fun x hx =>
        congrArg (fun b => !b) (hagree x (hrest_sub.subset hx) p hp_mem))
    have hih_lo := ih lo (length_filter_eraseIdx_lt _ idx) fun x hx y hy =>
      hagree x (hrest_sub.subset (List.mem_filter.mp hx).1)
        y (hrest_sub.subset (List.mem_filter.mp hy).1)
    have hih_hi := ih hi (length_filter_eraseIdx_lt _ idx) fun x hx y hy =>
      hagree x (hrest_sub.subset (List.mem_filter.mp hx).1)
        y (hrest_sub.subset (List.mem_filter.mp hy).1)
    simp only [hp_eq, hrest_eq, hlo_eq, hhi_eq, ← hih_lo, ← hih_hi, PMF.bind_map]
    congr 1 with rLo
    congr 1 with rHi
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
      refine (hdistinct.of_map key).map_on fun a ha b hb hr => ?_
      simp only [rank, ha, hb, ↓reduceDIte] at hr
      exact (List.nodup_map_iff_inj_on (hdistinct.of_map key)).mp hdistinct a ha b hb
        (congrArg Subtype.val (iso.symm.injective hr))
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
      congr 1 with π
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
    rw [hpush, Cslib.Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div, Fintype.card_perm,
      Fintype.card_fin]
    exact quicksort_expected_comparisons n

end Cslib.Algorithms.Sorting
