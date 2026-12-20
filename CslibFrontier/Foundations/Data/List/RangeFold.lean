/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Data/List/Range.lean`)

public import CslibFrontier.Init

/-!
# Range-indexed list folds and zip-range helpers

Generic list lemmas for folding over paired even/odd range buckets (`foldl_range_two_mul`),
folding an index-matching lookup over `List.zipWith Prod.mk xs (List.range xs.length)`
(`foldl_pickIndexed_eq`), and membership bounds for `List.zipWith Prod.mk xs (List.range xs.length)`
(`zipWith_range_mem_lt`).

## Main results

* `Cslib.ForMathlib.List.foldl_range_two_mul`: splits a bucket fold over `List.range (2 * T)` into
  paired `2 * t` and `2 * t + 1` steps.
* `Cslib.ForMathlib.List.foldl_pickIndexed_eq`: an index-matching fold over `xs` zipped with its
  indices recovers `xs[idx]`.
* `Cslib.ForMathlib.List.zipWith_range_mem_lt`: every pair `(a, i)` in `xs` zipped with
  `List.range xs.length` satisfies `a ∈ xs` and `i < xs.length`.
-/

public section

namespace Cslib.ForMathlib.List

/-- Generic bucket-fold over `List.range (2 * T)` split into even (`2 * t`) and odd (`2 * t + 1`)
buckets. -/
theorem foldl_range_two_mul {α σ : Type*} (f : σ → α → σ) (g : ℕ → List α) (T : ℕ) (init : σ) :
    ((List.range (2 * T)).flatMap g).foldl f init =
      (List.range T).foldl (fun s t => ((g (2 * t) ++ g (2 * t + 1)).foldl f s)) init := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [show 2 * (T + 1) = 2 * T + 1 + 1 by omega, List.range_succ, List.range_succ,
      List.flatMap_append, List.flatMap_append, List.flatMap_singleton, List.flatMap_singleton,
      List.foldl_append, List.foldl_append, ih, List.range_succ, List.foldl_append,
      List.foldl_cons, List.foldl_nil, List.foldl_append]

/-- Folding an index-matching lookup over `List.zipWith Prod.mk xs (List.range xs.length)`
recovers `xs[idx]` whenever `idx < xs.length`. -/
theorem foldl_pickIndexed_eq {α : Type*} (xs : List α) (dflt : α) {idx : ℕ}
    (hidx : idx < xs.length) :
    (List.zipWith Prod.mk xs (List.range xs.length)).foldl
      (fun acc si => if si.2 = idx then si.1 else acc) dflt = xs[idx] := by
  have hgen : ∀ (m : ℕ) (hm : m ≤ xs.length) (init : α),
      ((List.zipWith Prod.mk xs (List.range xs.length)).take m).foldl
        (fun acc si => if si.2 = idx then si.1 else acc) init =
      if h : idx < m then xs[idx]'(h.trans_le hm) else init := by
    intro m hm init
    induction m with
    | zero => simp
    | succ m ih =>
      have hlt_len : m < (List.zipWith Prod.mk xs (List.range xs.length)).length := by
        simp
        omega
      rw [List.take_succ_eq_append_getElem hlt_len, List.foldl_append, List.foldl_cons,
        List.foldl_nil, ih (by omega)]
      simp only [List.getElem_zipWith, List.getElem_range]
      by_cases h1 : m = idx
      · subst h1
        simp
      · by_cases h2 : idx < m <;>
          simp [h1, h2, show idx < m + 1 ↔ idx < m ∨ m = idx by omega]
  have := hgen xs.length le_rfl dflt
  rw [List.take_of_length_le (by simp)] at this
  simpa [hidx] using this

/-- Every entry `(a, i)` of `List.zipWith Prod.mk xs (List.range xs.length)` satisfies `a ∈ xs`
and `i < xs.length`. -/
theorem zipWith_range_mem_lt {α : Type*} {xs : List α} {p : α × ℕ}
    (hp : p ∈ List.zipWith Prod.mk xs (List.range xs.length)) :
    p.1 ∈ xs ∧ p.2 < xs.length := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
  simp only [List.length_zipWith, List.length_range, min_self] at hj
  simp only [List.getElem_zipWith, List.getElem_range]
  exact ⟨List.getElem_mem hj, hj⟩

end Cslib.ForMathlib.List
