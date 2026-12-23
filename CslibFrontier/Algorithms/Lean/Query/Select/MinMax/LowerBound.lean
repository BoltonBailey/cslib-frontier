/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.Query.Select.MinMax.Basic
public import CslibFrontier.Algorithms.Lean.Query.Sort.LEQuery.Fooling
public import Mathlib.Data.Finset.Card
import CslibFrontier.Algorithms.Lean.Query.Bounds.DistinctInputs
import CslibFrontier.Algorithms.Lean.Query.Sort.LEQuery.Adversary
import CslibFrontier.Foundations.Data.List.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Comparison lower bounds for the minimum, and for the minimum and maximum

In cslib's comparison-query model `FreeM (LEQuery α)`:

* every correct algorithm for the minimum (`Cslib.Query.IsMinAlg`) makes at least `n - 1`
  comparisons on every list of `n` distinct elements, against **every** oracle implementing a
  linear order (`Cslib.Query.IsMinAlg.length_sub_one_le_countQueries`);
* every correct algorithm for the minimum and maximum together (`Cslib.Query.IsMinMaxAlg`) makes
  at least `⌈3n/2⌉ - 2` comparisons on every list of `n` distinct elements, against **some**
  oracle implementing a linear order (`Cslib.Query.IsMinMaxAlg.exists_le_countQueries`).

Both bounds are attained, by `Cslib.Query.findMin` and `Cslib.Query.findMinMax`.

## Proof

Call `x` *found above* by a run if some comparison `a ≤ b` of the run with `a ≠ b` has `x` on its
strictly larger side: `x = b` and the answer is true, or `x = a` and the answer is false
(`Cslib.Query.FoundAbove`). In a linear order, moving an element that was never found above to
the bottom (`Cslib.Query.moveToBot`) does not change any answer of the run
(`Cslib.Query.agreeOn_moveToBot`, `Cslib.Query.eval_moveToBot_eq`), so a correct algorithm cannot
tell the two orders apart, and its answer must be a least element of both. Hence every element
except the reported minimum is found above by the run, and since each comparison finds at most
one element above, a run of a correct minimum algorithm has at least `n - 1` comparisons. The dual
argument (`Cslib.Query.moveToTop`) shows that every element except the reported maximum is *found
below* (`Cslib.Query.FoundBelow`) by a run of a correct minimum-and-maximum algorithm.

For the minimum and maximum, the adversary answers each comparison by moving one of the two
elements to the top or the bottom of its current linear order, which keeps every earlier answer.
An element that has only been found above moves to the top and wins, one that has only been found
below moves to the bottom and loses, and otherwise the adversary keeps its order. Let an element
weigh `1` if it has been found neither above nor below, `2` if it has been found exactly one way,
and `4` if both. Then the total weight of the input grows by at most `2` per comparison, from `n`
at the start to at least `4n - 4` at the end. This is the classical argument of Pohl ([Pohl1972];
see [Knuth1998], Section 5.3.3, and [CLRS2009], Section 9.1), with the element states recorded as
facts about the run.

## Main results

* `Cslib.Query.IsMinAlg.card_toFinset_sub_one_le_countQueries`,
  `Cslib.Query.IsMinAlg.length_sub_one_le_countQueries`: `n - 1` comparisons against every linear
  order.
* `Cslib.Query.IsMinAlg.lowerBound_infinite`: the `n - 1` bound as a `Cslib.Query.LowerBound`.
* `Cslib.Query.IsMinAlg.countQueries_findMin_le`: `findMin` is optimal on every input.
* `Cslib.Query.IsMinMaxAlg.exists_card_toFinset_le_countQueries`,
  `Cslib.Query.IsMinMaxAlg.exists_le_countQueries`: `⌈3n/2⌉ - 2` comparisons against some linear
  order.
* `Cslib.Query.IsMinMaxAlg.lowerBound_infinite`: the `⌈3n/2⌉ - 2` bound as a
  `Cslib.Query.LowerBound`.
* `Cslib.Query.IsMinMaxAlg.exists_countQueries_findMinMax_le`: `findMinMax` is optimal on every
  input.

## References

* [I. Pohl, *A sorting problem and its complexity*][Pohl1972].
* [D. E. Knuth, *The Art of Computer Programming, Volume 3: Sorting and Searching*][Knuth1998],
  Section 5.3.3.
* [T. H. Cormen, C. E. Leiserson, R. L. Rivest and C. Stein, *Introduction to
  Algorithms*][CLRS2009], Section 9.1.
-/

public section

namespace Cslib.Query

variable {α : Type}

/-! ## The minimum -/

/-- **Lower bound for the minimum, per input.** Against every oracle implementing a linear order,
a correct algorithm for the minimum makes at least `n - 1` comparisons on a list with `n` distinct
entries: every entry except the reported minimum must be found above by some comparison, and each
comparison finds at most one entry above. -/
theorem IsMinAlg.card_toFinset_sub_one_le_countQueries [DecidableEq α]
    {alg : List α → FreeM (LEQuery α) (Option α)} (halg : IsMinAlg alg)
    (r : α → α → Prop) [DecidableRel r] [IsLinearOrder α r]
    (oracle : {ι : Type} → LEQuery α ι → ι) (horacle : ∀ a b, oracle (.le a b) = decide (r a b))
    (xs : List α) : xs.toFinset.card - 1 ≤ (alg xs).countQueries oracle := by
  classical
  rcases eq_or_ne xs [] with rfl | hxs
  · simp
  obtain ⟨m, hm, -, hmin⟩ := halg.correct r oracle horacle xs hxs
  set Q := LEQuery.queriedPairs oracle (alg xs)
  have habove (x : α) (hx : x ∈ xs) (hxm : x ≠ m) : FoundAbove r Q x := by
    by_contra hnot
    have := isLinearOrder_moveToBot r x
    obtain ⟨m', hm', -, hmin'⟩ := halg.correct (moveToBot r x)
      (LEQuery.oracleOf fun a b => decide (moveToBot r x a b)) (fun _ _ => rfl) xs hxs
    rw [eval_moveToBot_eq oracle horacle (alg xs) hnot, hm] at hm'
    have := hmin' x hx
    grind [moveToBot_iff]
  have hcard := Finset.card_le_length_of_subset
    (s := xs.toFinset.erase m) (l := Q.map fun ab => if r ab.1 ab.2 then ab.2 else ab.1)
    fun x hx => by
      obtain ⟨hxm, hx⟩ := Finset.mem_erase.mp hx
      obtain ⟨a, b, hab, -, h⟩ := foundAbove_iff.mp (habove x (List.mem_toFinset.mp hx) hxm)
      exact List.mem_map.mpr ⟨(a, b), hab, by grind⟩
  simp only [List.length_map, Q, LEQuery.length_queriedPairs] at hcard
  have := Finset.card_sub_one_le_card_erase (s := xs.toFinset) (a := m)
  omega

/-- **Lower bound for the minimum.** Against every oracle implementing a linear order, a correct
algorithm for the minimum makes at least `n - 1` comparisons on every list of `n` distinct
elements. -/
theorem IsMinAlg.length_sub_one_le_countQueries {alg : List α → FreeM (LEQuery α) (Option α)}
    (halg : IsMinAlg alg) (r : α → α → Prop) [DecidableRel r] [IsLinearOrder α r]
    (oracle : {ι : Type} → LEQuery α ι → ι) (horacle : ∀ a b, oracle (.le a b) = decide (r a b))
    {xs : List α} (hxs : xs.Nodup) : xs.length - 1 ≤ (alg xs).countQueries oracle := by
  classical
  rw [← List.toFinset_card_of_nodup hxs]
  exact halg.card_toFinset_sub_one_le_countQueries r oracle horacle xs

/-- **Lower bound for the minimum**, as a query lower bound: on an infinite type, every correct
algorithm for the minimum makes at least `n - 1` comparisons on some list of length `n`. -/
theorem IsMinAlg.lowerBound_infinite [Infinite α] {alg : List α → FreeM (LEQuery α) (Option α)}
    (halg : IsMinAlg alg) : LowerBound alg List.length (· - 1) := by
  classical
  let := (exists_wellFoundedLT α).choose
  exact LowerBound.of_nodup fun xs hnodup =>
    ⟨LEQuery.oracleOf fun a b => decide (a ≤ b),
      halg.length_sub_one_le_countQueries (· ≤ ·) _ (fun _ _ => rfl) hnodup⟩

/-- The linear scan is optimal on every input: on a list of distinct elements, a correct algorithm
for the minimum makes, against every oracle implementing a linear order, at least as many
comparisons as `findMin` makes against any oracle. -/
theorem IsMinAlg.countQueries_findMin_le {alg : List α → FreeM (LEQuery α) (Option α)}
    (halg : IsMinAlg alg) (r : α → α → Prop) [DecidableRel r] [IsLinearOrder α r]
    (oracle : {ι : Type} → LEQuery α ι → ι) (horacle : ∀ a b, oracle (.le a b) = decide (r a b))
    {xs : List α} (hxs : xs.Nodup) (oracle' : {ι : Type} → LEQuery α ι → ι) :
    (findMin xs).countQueries oracle' ≤ (alg xs).countQueries oracle :=
  (countQueries_findMin oracle' xs).trans_le
    (halg.length_sub_one_le_countQueries r oracle horacle hxs)

/-! ## The adversary for the minimum and maximum -/

open Classical in
/-- The weight of an element that is found above (`A`) or below (`B`): `1`, `2`, `2` or `4`. -/
private noncomputable def wt (A B : Prop) : ℕ := (if A then 2 else 1) * (if B then 2 else 1)

/-- The potential of the comparisons `T` against `r` on the elements `S`: the total weight of the
elements of `S`. -/
private noncomputable def potential (S : Finset α) (r : α → α → Prop) (T : List (α × α)) : ℕ :=
  ∑ x ∈ S, wt (FoundAbove r T x) (FoundBelow r T x)

/-- The total weight grows by at most `2` when `w` becomes found above and `l` found below,
provided `w` was found above already if `l` was only found above, and `l` was found below already
if `w` was only found below. -/
private theorem sum_wt_le (S : Finset α) (A B A' B' : α → Prop) {w l : α}
    (hwl : w ≠ l) (hA : ∀ x, A' x ↔ A x ∨ x = w) (hB : ∀ x, B' x ↔ B x ∨ x = l)
    (h1 : B w ∧ ¬ A w → B l) (h2 : A l ∧ ¬ B l → A w) :
    ∑ x ∈ S, wt (A' x) (B' x) ≤ ∑ x ∈ S, wt (A x) (B x) + 2 := by
  classical
  set d : α → ℕ := fun x => wt (A' x) (B' x) - wt (A x) (B x)
  have hsum := Finset.sum_le_sum (s := S) fun x _ =>
    show wt (A' x) (B' x) ≤ wt (A x) (B x) + (if x = w then d w else 0) +
      (if x = l then d l else 0) by grind [wt]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq'] at hsum
  grind [wt]

/-- **One adversary step.** Before a comparison `a ≤ b`, the adversary can move to a linear order
that keeps the earlier answers `T` and lets the potential grow by at most `2`: it raises an
element only found above, lowers an element only found below, and keeps `r` otherwise. -/
private theorem exists_step (S : Finset α) (r : α → α → Prop) [IsLinearOrder α r]
    (T : List (α × α)) (a b : α) :
    ∃ r' : α → α → Prop, IsLinearOrder α r' ∧ AgreeOn r r' T ∧
      potential S r' (T ++ [(a, b)]) ≤ potential S r T + 2 := by
  classical
  obtain rfl | hab := eq_or_ne a b
  · exact ⟨r, inferInstance, AgreeOn.refl r T, by
      simp only [potential, foundAbove_append_singleton_self, foundBelow_append_singleton_self]
      omega⟩
  let onlyA x := FoundAbove r T x ∧ ¬ FoundBelow r T x
  let onlyB x := FoundBelow r T x ∧ ¬ FoundAbove r T x
  have key (r' : α → α → Prop) (hr' : IsLinearOrder α r') (hagree : AgreeOn r r' T)
      (hcond : (r' a b → (onlyB b → FoundBelow r T a) ∧ (onlyA a → FoundAbove r T b)) ∧
        (¬ r' a b → (onlyB a → FoundBelow r T b) ∧ (onlyA b → FoundAbove r T a))) :
      ∃ r', IsLinearOrder α r' ∧ AgreeOn r r' T ∧
        potential S r' (T ++ [(a, b)]) ≤ potential S r T + 2 := by
    refine ⟨r', hr', hagree, ?_⟩
    rw [show potential S r T = potential S r' T from Finset.sum_congr rfl fun x _ => by
      rw [propext (foundAbove_congr hagree x), propext (foundBelow_congr hagree x)]]
    simp only [onlyA, onlyB, foundAbove_congr hagree, foundBelow_congr hagree] at hcond
    by_cases h : r' a b
    · exact sum_wt_le S _ _ _ _ hab.symm (foundAbove_append_singleton_of_rel hab h)
        (foundBelow_append_singleton_of_rel hab h) (hcond.1 h).1 (hcond.1 h).2
    · exact sum_wt_le S _ _ _ _ hab (foundAbove_append_singleton_of_not_rel hab h)
        (foundBelow_append_singleton_of_not_rel hab h) (hcond.2 h).1 (hcond.2 h).2
  by_cases hUa : onlyA a
  · exact key _ (isLinearOrder_moveToTop r a) (agreeOn_moveToTop hUa.2) (by grind [moveToTop_iff])
  by_cases hUb : onlyA b
  · exact key _ (isLinearOrder_moveToTop r b) (agreeOn_moveToTop hUb.2) (by grind [moveToTop_top])
  by_cases hDa : onlyB a
  · exact key _ (isLinearOrder_moveToBot r a) (agreeOn_moveToBot hDa.2) (by grind [moveToBot_bot])
  by_cases hDb : onlyB b
  · exact key _ (isLinearOrder_moveToBot r b) (agreeOn_moveToBot hDb.2) (by grind [moveToBot_iff])
  exact key r inferInstance (AgreeOn.refl r T) (by grind)

/-- If every element of `S` except `m` is found above and every element except `M` is found
below, then the potential is at least `4 |S| - 4`. -/
private theorem potential_ge (S : Finset α) (r : α → α → Prop)
    (T : List (α × α)) (m M : α) (habove : ∀ x ∈ S, x ≠ m → FoundAbove r T x)
    (hbelow : ∀ x ∈ S, x ≠ M → FoundBelow r T x) : 4 * S.card ≤ potential S r T + 4 := by
  classical
  have hsum := Finset.sum_le_sum (s := S) fun x hx =>
    show 4 ≤ wt (FoundAbove r T x) (FoundBelow r T x) + (if x = m then 2 else 0) +
      (if x = M then 2 else 0) by grind [wt]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_const, Nat.nsmul_eq_mul] at hsum
  grind [potential]

/-! ## The minimum and maximum -/

/-- **Lower bound for the minimum and maximum, per input.** For every correct algorithm for the
minimum and maximum and every list `xs` with `n` distinct entries, some oracle implementing a
linear order makes the algorithm use at least `⌈3n/2⌉ - 2 = (3n + 1) / 2 - 2` comparisons on
`xs`. -/
theorem IsMinMaxAlg.exists_card_toFinset_le_countQueries [DecidableEq α]
    {alg : List α → FreeM (LEQuery α) (Option (α × α))} (halg : IsMinMaxAlg alg) (xs : List α) :
    ∃ f : α → α → Bool, IsLinearOrder α (fun a b => f a b = true) ∧
      (3 * xs.toFinset.card + 1) / 2 - 2 ≤ (alg xs).countQueries (LEQuery.oracleOf f) := by
  classical
  set S := xs.toFinset
  obtain ⟨f, hr, hpot⟩ := LEQuery.exists_adversary_run (alg xs)
    (fun r T => potential S r T ≤ S.card + 2 * T.length)
    (fun _ _ => by simp [potential, wt]) fun r _ T hT a b => by
      obtain ⟨s, hs, hkeep, hstep⟩ := exists_step S r T a b
      exact ⟨s, hs, hkeep, by simp only [List.length_append, List.length_singleton]; omega⟩
  refine ⟨f, hr, ?_⟩
  set r := fun a b => f a b = true
  set oracle : {ι : Type} → LEQuery α ι → ι := LEQuery.oracleOf f
  rw [LEQuery.length_queriedPairs] at hpot
  rcases eq_or_ne xs [] with rfl | hxs
  · simp [S]
  have horacle (a b : α) : oracle (.le a b) = decide (r a b) := by simp [oracle, r]
  obtain ⟨m, M, hmM, -, -, hbound⟩ := halg.correct r oracle horacle xs hxs
  set Q := LEQuery.queriedPairs oracle (alg xs)
  have habove (x : α) (hx : x ∈ S) (hxm : x ≠ m) : FoundAbove r Q x := by
    by_contra hnot
    have := isLinearOrder_moveToBot r x
    obtain ⟨m', M', hmM', -, -, hbound'⟩ := halg.correct (moveToBot r x)
      (LEQuery.oracleOf fun a b => decide (moveToBot r x a b)) (fun _ _ => rfl) xs hxs
    rw [eval_moveToBot_eq oracle horacle (alg xs) hnot, hmM] at hmM'
    have := (hbound' x (List.mem_toFinset.mp hx)).1
    grind [moveToBot_iff]
  have hbelow (x : α) (hx : x ∈ S) (hxM : x ≠ M) : FoundBelow r Q x := by
    by_contra hnot
    have := isLinearOrder_moveToTop r x
    obtain ⟨m', M', hmM', -, -, hbound'⟩ := halg.correct (moveToTop r x)
      (LEQuery.oracleOf fun a b => decide (moveToTop r x a b)) (fun _ _ => rfl) xs hxs
    rw [eval_moveToTop_eq oracle horacle (alg xs) hnot, hmM] at hmM'
    have := (hbound' x (List.mem_toFinset.mp hx)).2
    grind [moveToTop_iff]
  have hge := potential_ge S r Q m M habove hbelow
  omega

/-- **Lower bound for the minimum and maximum** (Pohl). For every correct algorithm for the
minimum and maximum and every list of `n` distinct elements, some oracle implementing a linear
order makes the algorithm use at least `⌈3n/2⌉ - 2 = (3n + 1) / 2 - 2` comparisons. -/
theorem IsMinMaxAlg.exists_le_countQueries {alg : List α → FreeM (LEQuery α) (Option (α × α))}
    (halg : IsMinMaxAlg alg) {xs : List α} (hxs : xs.Nodup) :
    ∃ f : α → α → Bool, IsLinearOrder α (fun a b => f a b = true) ∧
      (3 * xs.length + 1) / 2 - 2 ≤ (alg xs).countQueries (LEQuery.oracleOf f) := by
  classical
  rw [← List.toFinset_card_of_nodup hxs]
  exact halg.exists_card_toFinset_le_countQueries xs

/-- **Lower bound for the minimum and maximum**, as a query lower bound: on an infinite type,
every correct algorithm for the minimum and maximum makes at least `⌈3n/2⌉ - 2` comparisons on
some list of length `n`. -/
theorem IsMinMaxAlg.lowerBound_infinite [Infinite α]
    {alg : List α → FreeM (LEQuery α) (Option (α × α))} (halg : IsMinMaxAlg alg) :
    LowerBound alg List.length (fun n => (3 * n + 1) / 2 - 2) :=
  LowerBound.of_nodup fun _ hnodup =>
    let ⟨f, _, h⟩ := halg.exists_le_countQueries hnodup
    ⟨LEQuery.oracleOf f, h⟩

/-- Pairwise comparison is optimal on every input: on a list of distinct elements, a correct
algorithm for the minimum and maximum makes, against some oracle implementing a linear order, at
least as many comparisons as `findMinMax` makes against any oracle. -/
theorem IsMinMaxAlg.exists_countQueries_findMinMax_le
    {alg : List α → FreeM (LEQuery α) (Option (α × α))} (halg : IsMinMaxAlg alg) {xs : List α}
    (hxs : xs.Nodup) (oracle : {ι : Type} → LEQuery α ι → ι) :
    ∃ f : α → α → Bool, IsLinearOrder α (fun a b => f a b = true) ∧
      (findMinMax xs).countQueries oracle ≤ (alg xs).countQueries (LEQuery.oracleOf f) := by
  obtain ⟨f, hf, h⟩ := halg.exists_le_countQueries hxs
  exact ⟨f, hf, (countQueries_findMinMax oracle xs).trans_le h⟩

end Cslib.Query
