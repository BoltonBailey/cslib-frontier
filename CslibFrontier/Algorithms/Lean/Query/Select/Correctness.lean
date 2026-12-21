/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.Query.Select.Defs
public import CslibFrontier.Foundations.Data.List.OrderStatistic
public import Cslib.Algorithms.Lean.Query.Sort.Merge.Lemmas

/-!
# Correctness of deterministic selection

Against an oracle implementing a total preorder `r`, `Cslib.Query.select k xs` returns an element
of rank `k` of `xs` when `k < xs.length`, and `none` otherwise. For a linear order the result is
`xs.mergeSort[k]?`.

The heart of the argument is the median-of-medians counting bound
(`Cslib.Query.length_filter_lt_le_selectSideBound`): if `p` has rank `⌊(g - 1) / 2⌋` among the
`g = ⌈n / 5⌉` group medians of a list of `n` elements, then at least `3 * ⌊(g - 1) / 2⌋ + 1`
elements lie at or above `p` and as many at or below it, so at most `selectSideBound n` elements
lie strictly on either side. This is the counting step of [CLRS2009], Section 9.3, with the
partial group and the pivot itself accounted exactly.

## Main results

* `Cslib.Query.eval_groupMedian`, `Cslib.Query.eval_partition3`: evaluation of the building
  blocks; `Cslib.Query.eval_partition3_of_total`: against a total preorder, the partition splits
  the list into the elements strictly below, equivalent to, and strictly above the pivot.
* `Cslib.Query.length_eval_medians`, `Cslib.Query.mem_of_mem_eval_medians`: the medians list has
  `⌈n / 5⌉` entries, all from the input.
* `Cslib.Query.three_mul_countP_eval_medians_rel_le`,
  `Cslib.Query.three_mul_countP_eval_medians_rel_le'`: each group median above (below) `p`
  contributes three elements of its group above (below) `p`.
* `Cslib.Query.length_filter_lt_le_selectSideBound`,
  `Cslib.Query.length_filter_gt_le_selectSideBound`: the median-of-medians counting bound.
* `Cslib.Query.select_isOrderStatistic`, `Cslib.Query.eval_select_eq_none`: correctness of
  `select` against a total preorder.
* `Cslib.Query.eval_select_eq_getElem?_mergeSort`: for a linear order, `select k xs` returns
  `xs.mergeSort[k]?`.

## References

* [M. Blum, R. W. Floyd, V. Pratt, R. L. Rivest and R. E. Tarjan, *Time bounds for
  selection*][BlumFloydPrattRivestTarjan1973].
* [T. H. Cormen, C. E. Leiserson, R. L. Rivest and C. Stein, *Introduction to
  Algorithms*][CLRS2009], Section 9.3.
-/

public section

namespace Cslib.Query

variable {α : Type}

/-! ## Building blocks -/

/-- The group median is the entry at index `xs.length / 2` of the sorted group. -/
@[simp] theorem eval_groupMedian (oracle : {ι : Type} → LEQuery α ι → ι) (x : α) (xs : List α) :
    (groupMedian x xs).eval oracle =
      ((x :: xs).mergeSort fun a b => oracle (.le a b)).getD (xs.length / 2) x := by
  simp [groupMedian]

private theorem eval_groupMedian_eq_getElem (oracle : {ι : Type} → LEQuery α ι → ι) (x : α)
    (xs : List α) :
    (groupMedian x xs).eval oracle =
      ((x :: xs).mergeSort fun a b => oracle (.le a b))[xs.length / 2]'(by
        grind [List.length_mergeSort]) := by
  rw [eval_groupMedian, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by grind [List.length_mergeSort]), Option.getD_some]

/-- The group median is an element of the group. -/
theorem eval_groupMedian_mem (oracle : {ι : Type} → LEQuery α ι → ι) (x : α) (xs : List α) :
    (groupMedian x xs).eval oracle ∈ x :: xs :=
  eval_groupMedian_eq_getElem oracle x xs ▸ (List.mergeSort_perm ..).subset (List.getElem_mem _)

/-- Against a total preorder, an element `p` at or below the median of a group of `s` elements is
at or below at least `⌈s / 2⌉` of them, and an element at or above the median is at or above
at least `⌈s / 2⌉` of them. -/
theorem le_countP_of_rel_eval_groupMedian (r : α → α → Prop) [DecidableRel r] [Std.Total r]
    [IsTrans α r] (oracle : {ι : Type} → LEQuery α ι → ι)
    (horacle : ∀ a b, oracle (.le a b) = decide (r a b)) (x : α) (xs : List α) (p : α) :
    (r p ((groupMedian x xs).eval oracle) →
      (xs.length + 2) / 2 ≤ (x :: xs).countP (fun y => r p y)) ∧
    (r ((groupMedian x xs).eval oracle) p →
      (xs.length + 2) / 2 ≤ (x :: xs).countP (fun y => r y p)) := by
  have hperm := List.mergeSort_perm (x :: xs) fun a b => oracle (.le a b)
  have hsorted := eval_mergeSort oracle (x :: xs) ▸ mergeSort_sorted r oracle horacle (x :: xs)
  rw [eval_groupMedian_eq_getElem]
  exact ⟨fun hp => by grind [hsorted.length_sub_le_countP _ hp, hperm.countP_eq, hperm.length_eq],
    fun hp => by grind [hsorted.add_one_le_countP _ hp, hperm.countP_eq]⟩

/-- The medians list of a list of `n` elements has `⌈n / 5⌉` entries, for every oracle. -/
@[simp] theorem length_eval_medians (oracle : {ι : Type} → LEQuery α ι → ι) (xs : List α) :
    ((medians xs).eval oracle).length = (xs.length + 4) / 5 := by
  fun_induction medians xs with
  | case1 => grind [FreeM.eval_bind, FreeM.eval_pure]
  | case2 _ xs _ => rcases xs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩ <;> simp_all
  | case3 => simp

/-- Every group median is an element of the input, for every oracle. -/
theorem mem_of_mem_eval_medians (oracle : {ι : Type} → LEQuery α ι → ι) {xs : List α} {m : α}
    (hm : m ∈ (medians xs).eval oracle) : m ∈ xs := by
  fun_induction medians xs with
  | case1 a b c d e rest ih =>
    rcases by simpa using hm with rfl | h
    · obtain ⟨⟨i, hi⟩, heq⟩ := eval_medianFive_mem_range oracle ![a, b, c, d, e]
      match i, hi with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => simp [← heq]
    · exact List.mem_append_right [a, b, c, d, e] (ih h)
  | case2 x xs _ => grind [FreeM.eval_bind, FreeM.eval_pure, eval_groupMedian_mem oracle x xs]
  | case3 => simp at hm

/-- Each full group whose median satisfies `P` contributes three elements satisfying `P`.
The last partial group can fall short by two. -/
private theorem three_mul_countP_eval_medians_le (r : α → α → Prop) [DecidableRel r] [Std.Total r]
    [IsTrans α r] (oracle : {ι : Type} → LEQuery α ι → ι)
    (horacle : ∀ a b, oracle (.le a b) = decide (r a b))
    (P : α → Prop) [DecidablePred P]
    (hgroup : ∀ x xs, P ((groupMedian x xs).eval oracle) →
      (xs.length + 2) / 2 ≤ (x :: xs).countP (fun y => P y))
    (xs : List α) :
    3 * ((medians xs).eval oracle).countP (fun y => P y) ≤ xs.countP (fun y => P y) + 2 := by
  fun_induction medians xs with
  | case1 a b c d e rest ih =>
    have he : (medianFive ![a, b, c, d, e]).eval oracle =
        (groupMedian a [b, c, d, e]).eval oracle := by simp [eval_medianFive r oracle horacle]
    grind [FreeM.eval_bind, FreeM.eval_pure, hgroup a [b, c, d, e]]
  | case2 x xs _ => grind [FreeM.eval_bind, FreeM.eval_pure, hgroup x xs]
  | case3 => simp

/-- Each group median at or above `p` contributes three elements of its group at or above `p`:
`3 * #{medians ≥ p} ≤ #{xs ≥ p} + 2`. -/
theorem three_mul_countP_eval_medians_rel_le (r : α → α → Prop) [DecidableRel r] [Std.Total r]
    [IsTrans α r] (oracle : {ι : Type} → LEQuery α ι → ι)
    (horacle : ∀ a b, oracle (.le a b) = decide (r a b)) (p : α) (xs : List α) :
    3 * ((medians xs).eval oracle).countP (fun y => r p y) ≤ xs.countP (fun y => r p y) + 2 :=
  three_mul_countP_eval_medians_le r oracle horacle (fun y => r p y)
    (fun x xs => (le_countP_of_rel_eval_groupMedian r oracle horacle x xs p).1) xs

/-- Each group median at or below `p` contributes three elements of its group at or below `p`:
`3 * #{medians ≤ p} ≤ #{xs ≤ p} + 2`. -/
theorem three_mul_countP_eval_medians_rel_le' (r : α → α → Prop) [DecidableRel r] [Std.Total r]
    [IsTrans α r] (oracle : {ι : Type} → LEQuery α ι → ι)
    (horacle : ∀ a b, oracle (.le a b) = decide (r a b)) (p : α) (xs : List α) :
    3 * ((medians xs).eval oracle).countP (fun y => r y p) ≤ xs.countP (fun y => r y p) + 2 :=
  three_mul_countP_eval_medians_le r oracle horacle (fun y => r y p)
    (fun x xs => (le_countP_of_rel_eval_groupMedian r oracle horacle x xs p).2) xs

/-- The three-way partition, as filters by the oracle's answers. -/
@[simp] theorem eval_partition3 (oracle : {ι : Type} → LEQuery α ι → ι) (p : α) (xs : List α) :
    (partition3 p xs).eval oracle =
      (xs.filter (fun x => oracle (.le x p) && !oracle (.le p x)),
        xs.filter (fun x => oracle (.le x p) && oracle (.le p x)),
        xs.filter (fun x => !oracle (.le x p))) := by
  fun_induction partition3 p xs with
  | case1 => rfl
  | case2 x xs ih =>
    simp only [FreeM.eval_bind, ih]
    cases h1 : oracle (.le x p) <;> cases h2 : oracle (.le p x) <;> simp [h1, h2]

/-- Against a total preorder, the three-way partition splits `xs` into the elements strictly below,
equivalent to, and strictly above the pivot. -/
theorem eval_partition3_of_total (r : α → α → Prop) [DecidableRel r] [Std.Total r]
    (oracle : {ι : Type} → LEQuery α ι → ι) (horacle : ∀ a b, oracle (.le a b) = decide (r a b))
    (p : α) (xs : List α) :
    (partition3 p xs).eval oracle =
      (xs.filter (fun x => ¬ r p x), xs.filter (fun x => r x p ∧ r p x),
        xs.filter (fun x => ¬ r x p)) := by
  simp only [eval_partition3, horacle, Prod.mk.injEq, ← Bool.decide_and, ← decide_not, and_true]
  exact List.filter_congr fun x _ => decide_eq_decide.2
    ⟨And.right, fun h => ⟨(Std.Total.total x p).resolve_right h, h⟩⟩

/-! ## The median-of-medians counting bound -/

/-- **The median-of-medians counting bound, lower side.** Against a total preorder, if `p` has
rank `⌊(g - 1) / 2⌋` among the `g = ⌈n / 5⌉` group medians of a list of `n` elements, then at most
`selectSideBound n = n - 3 * ⌊(g - 1) / 2⌋ - 1` elements lie strictly below `p`. -/
theorem length_filter_lt_le_selectSideBound (r : α → α → Prop) [DecidableRel r] [Std.Total r]
    [IsTrans α r] (oracle : {ι : Type} → LEQuery α ι → ι)
    (horacle : ∀ a b, oracle (.le a b) = decide (r a b)) {xs : List α} {p : α}
    (hp : ((medians xs).eval oracle).IsOrderStatistic r (((xs.length + 4) / 5 - 1) / 2) p) :
    (xs.filter (fun x => ¬ r p x)).length ≤ selectSideBound xs.length := by
  grind [three_mul_countP_eval_medians_rel_le r oracle horacle p xs, hp.countP_lt_le,
    length_eval_medians oracle xs, List.countP_eq_length_filter, decide_not,
    ((medians xs).eval oracle).length_eq_countP_add_countP (fun x => decide (r p x)),
    xs.length_eq_countP_add_countP (fun x => decide (r p x))]

/-- **The median-of-medians counting bound, upper side.** Against a total preorder, if `p` has
rank `⌊(g - 1) / 2⌋` among the `g = ⌈n / 5⌉` group medians of a list of `n` elements, then at most
`selectSideBound n = n - 3 * ⌊(g - 1) / 2⌋ - 1` elements lie strictly above `p`. -/
theorem length_filter_gt_le_selectSideBound (r : α → α → Prop) [DecidableRel r] [Std.Total r]
    [IsTrans α r] (oracle : {ι : Type} → LEQuery α ι → ι)
    (horacle : ∀ a b, oracle (.le a b) = decide (r a b)) {xs : List α} {p : α}
    (hp : ((medians xs).eval oracle).IsOrderStatistic r (((xs.length + 4) / 5 - 1) / 2) p) :
    (xs.filter (fun x => ¬ r x p)).length ≤ selectSideBound xs.length := by
  grind [three_mul_countP_eval_medians_rel_le' r oracle horacle p xs, hp.lt_countP_le,
    xs.length_eq_countP_add_countP (fun x => decide (r x p)),
    List.countP_eq_length_filter, decide_not]

/-! ## Correctness of `select` -/

/-- The correctness invariant of `select`, by induction on the length of the list. -/
private theorem select_correct (r : α → α → Prop) [DecidableRel r] [Std.Total r] [IsTrans α r]
    (oracle : {ι : Type} → LEQuery α ι → ι) (horacle : ∀ a b, oracle (.le a b) = decide (r a b))
    (k : ℕ) (xs : List α) :
    (k < xs.length → ∃ y, (select k xs).eval oracle = some y ∧ xs.IsOrderStatistic r k y) ∧
    (xs.length ≤ k → (select k xs).eval oracle = none) := by
  induction xs using (measure (List.length : List α → ℕ)).wf.induction generalizing k with
  | h xs ih =>
  by_cases hsmall : xs.length ≤ selectCutoff
  · rw [select, dite_eq_left hsmall]
    simp only [FreeM.eval_bind, eval_mergeSort, FreeM.eval_pure]
    exact ⟨fun hk => ⟨_, List.getElem?_eq_getElem (by simpa using hk),
        List.isOrderStatistic_getElem_of_perm (List.mergeSort_perm ..)
          (eval_mergeSort oracle xs ▸ mergeSort_sorted r oracle horacle xs) _⟩,
      fun hk => List.getElem?_eq_none (by simpa using hk)⟩
  have hMlt : ((medians xs).eval oracle).length < xs.length := by grind [length_eval_medians]
  obtain ⟨p, hp, hpos⟩ := (ih _ hMlt ((((medians xs).eval oracle).length - 1) / 2)).1
    (by grind [length_eval_medians])
  have hpos := length_eval_medians oracle xs ▸ hpos
  have hL := length_filter_lt_le_selectSideBound r oracle horacle hpos
  have hG := length_filter_gt_le_selectSideBound r oracle horacle hpos
  rw [select, dite_eq_right hsmall]
  simp only [FreeM.eval_bind, dite_eq_left hMlt, hp,
    eval_partition3_of_total r oracle horacle p xs, dite_eq_left hL, dite_eq_left hG]
  have ⟨hcLE, hsum⟩ : xs.countP (fun x => r x p) =
      (xs.filter (fun x => ¬ r p x)).length + (xs.filter (fun x => r x p ∧ r p x)).length ∧
      xs.length = xs.countP (fun x => r x p) + (xs.filter (fun x => ¬ r x p)).length :=
    xs.rec (by simp) fun a l ih => by grind [Std.Total.total a p]
  simp only [selectSideBound, selectCutoff] at hL hG hsmall
  set L := xs.filter (fun x => ¬ r p x)
  set E := xs.filter (fun x => r x p ∧ r p x)
  set G := xs.filter (fun x => ¬ r x p)
  split_ifs with hkL hkE
  · exact ⟨fun _ => ((ih L (show L.length < xs.length by omega) k).1 hkL).imp fun y ⟨hy, hyos⟩ =>
      ⟨hy, hyos.of_filter fun x _ hyx hpx => hyx (_root_.trans ((Std.Total.total y p).resolve_right
        (of_decide_eq_true (List.mem_filter.mp hyos.mem).2)) hpx)⟩, fun _ => by omega⟩
  · exact ⟨fun _ => ⟨p, rfl, mem_of_mem_eval_medians oracle hpos.mem,
      List.countP_eq_length_filter ▸ Nat.le_of_not_lt hkL, by omega⟩, fun _ => by omega⟩
  · obtain ⟨h1, h2⟩ := ih G (show G.length < xs.length by omega) (k - L.length - E.length)
    exact ⟨fun hk => (h1 (by omega)).imp fun y ⟨hy, hyos⟩ => ⟨hy, by
      simpa only [decide_not, Bool.not_not,
        show k - L.length - E.length + xs.countP (fun x => r x p) = k by omega] using
        hyos.of_filter_add fun x _ hx => _root_.trans (not_not.mp hx)
          ((Std.Total.total y p).resolve_left (of_decide_eq_true (List.mem_filter.mp hyos.mem).2))⟩,
      fun hk => h2 (by omega)⟩

/-- **Correctness of selection.** Against an oracle implementing a total preorder `r`,
`select k xs` returns an element of rank `k` of `xs` whenever `k < xs.length`. -/
theorem select_isOrderStatistic (r : α → α → Prop) [DecidableRel r] [Std.Total r] [IsTrans α r]
    (oracle : {ι : Type} → LEQuery α ι → ι) (horacle : ∀ a b, oracle (.le a b) = decide (r a b))
    {k : ℕ} {xs : List α} (hk : k < xs.length) :
    ∃ y, (select k xs).eval oracle = some y ∧ xs.IsOrderStatistic r k y :=
  (select_correct r oracle horacle k xs).1 hk

/-- Against an oracle implementing a total preorder, `select k xs` returns `none` when
`xs.length ≤ k`. -/
theorem eval_select_eq_none (r : α → α → Prop) [DecidableRel r] [Std.Total r] [IsTrans α r]
    (oracle : {ι : Type} → LEQuery α ι → ι) (horacle : ∀ a b, oracle (.le a b) = decide (r a b))
    {k : ℕ} {xs : List α} (hk : xs.length ≤ k) : (select k xs).eval oracle = none :=
  (select_correct r oracle horacle k xs).2 hk

/-- **Correctness of selection in a linear order.** Against the oracle answering `a ≤ b`,
`select k xs` returns the `k`-th entry of `xs.mergeSort`, or `none` when `xs.length ≤ k`. -/
theorem eval_select_eq_getElem?_mergeSort {β : Type} [LinearOrder β]
    (oracle : {ι : Type} → LEQuery β ι → ι) (horacle : ∀ a b, oracle (.le a b) = decide (a ≤ b))
    (k : ℕ) (xs : List β) : (select k xs).eval oracle = xs.mergeSort[k]? := by
  by_cases hk : k < xs.length
  · obtain ⟨y, hy, hyos⟩ := select_isOrderStatistic (· ≤ ·) oracle horacle hk
    rw [hy, List.isOrderStatistic_iff_mergeSort.mp hyos]
  · simp [eval_select_eq_none (· ≤ ·) oracle horacle (Nat.le_of_not_lt hk), Nat.le_of_not_lt hk]

end Cslib.Query
