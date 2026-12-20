/-
Copyright (c) 2026 Jesse Alama, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse Alama, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.BPlusTree.Comparisons.Query
public import CslibFrontier.DataStructure.BPlusTree.Range
import CslibFrontier.Foundations.Data.Nat.MulPred

/-!
# Comparison cost of B+-tree closed-interval queries

`rangeQ` instantiates `rangeM` in CSLib's query-complexity framework, at `FreeM (LEQuery α)` with
the comparison query `LEQuery.ask` and the trivial `visit := pure ()`, so that every key
comparison is a query and node visits are free. `eval_rangeQ` identifies its value under
`BTree.orderOracle` with `range`, through the transfer lemma `map_rangeM`.

## The constants

* At an interior node the walk compares each separator it reaches with both bounds: two
  comparisons per separator reached.
* In a leaf the scan compares keys with `lo` up to and including the first key that is not below
  `lo`, and then keys with `hi` from that key up to and including the first key above `hi`. A
  leaf of `n` entries costs at most `n + 1` comparisons, exactly `n + 1` when `n ≥ 1` and all of
  its keys lie in the interval, and none when it is empty.
* A separator is not an entry, so nothing returned pays for its two comparisons. A returned leaf
  of `n` entries costs `n + 1` and the separator before it two, and `n + 3 ≤ 4 * n`: four
  comparisons per returned entry. A subtree of a well-formed tree with `k ≥ 1` entries, all in
  the interval, costs at most `4 * k - 2`. That count is attained when every leaf holds one
  entry, which `t = 2` allows; the test module `CslibFrontierTests.BPlusTreeComparisons` has the
  instance with `k = 2`. A tree of height `h` with singleton leaves and one separator per
  interior node holds `2 ^ (h - 1)` entries, and a query that returns them all costs
  `4 * k - 2`, which exceeds `4 * t * h + c * k` for large `h` whenever `c < 4`: no constant
  below four per entry holds. That last step is argued here and is not a Lean statement.
* The rest is charged to two boundary paths. On the path toward `lo` the walk can pass all of
  the at most `2 * t - 1` separators of a node, `2 * (2 * t - 1)` comparisons per level. On the
  path toward `hi` one separator above `hi` stops the walk at each level, two comparisons per
  level. A leaf has height `1`, so the scans of the two boundary leaves are inside the `height`
  term.

`countQueries_rangeQ_le` adds these up: at most `4 * t * height + 4 * k` comparisons on a
well-formed tree, where `k` is the length of the output. It is proved through three auxiliary
bounds by recursion on the tree: for a subtree whose entries all lie in the interval, for one
whose keys are all at least `lo`, and for the general case with a per-level charge.

The classic B-tree's bound is `4 * t * height + 2 * k` (`BTree.countQueries_rangeQ_of_occupied`):
there a separator inside the interval is itself a returned entry and pays for its two
comparisons.

The bound is stated at the order's oracle only: under another oracle the output is not the
output under `≤`, so a bound in its length is not meaningful. It counts comparisons, not page
reads. A bound in the number of leaves of the run of `range_eq_flatten_run` belongs to a store
with chained leaves, which this file does not model.

## Main definitions

* `rangeQ`: B+-tree closed-interval query counting comparisons.

## Main results

* `eval_rangeQ`: the value of `rangeQ` at the order's oracle is `range`.
* `countQueries_rangeQ_le`: on a well-formed tree `rangeQ` asks at most
  `4 * t * tr.height + 4 * (range lo hi tr).length` comparisons.

## References

The bound and its constants are original to this repository.
[T. H. Cormen, C. E. Leiserson, R. L. Rivest and C. Stein, *Introduction to Algorithms*,
Chapter 18][CLRS2009] treats classic B-trees only.
-/

public section

open Cslib (FreeM)
open Cslib.Query (LEQuery)
open Cslib.SortedAssoc (leI)
open Cslib.ForMathlib.Nat (add_mul_pred_le)

namespace Cslib.DataStructure.BPlusTree

section Comparisons

variable {α β : Type} {t : ℕ} {tr : BPlusTree α β}

/-- Closed-interval query, issuing one query per key comparison. -/
def rangeQ (lo hi : α) (tr : BPlusTree α β) : FreeM (LEQuery α) (List (α × β)) :=
  rangeM LEQuery.ask (pure ()) lo hi tr

/-- `rangeQ` is `rangeM` with the comparison query and free visits. -/
theorem rangeQ_def (lo hi : α) : rangeQ lo hi tr = rangeM LEQuery.ask (pure ()) lo hi tr := (rfl)

variable [LinearOrder α]

/-- Under the order's oracle, `rangeQ` evaluates to `range`. -/
@[simp] theorem eval_rangeQ (lo hi : α) :
    (rangeQ lo hi tr).eval BTree.orderOracle = range lo hi tr := by
  simpa [range_def, rangeQ] using
    Id.ext_iff.1
      (map_rangeM (FreeM.isMonadHom_pure_eval BTree.orderOracle) LEQuery.ask (pure ()) lo hi tr)

/-! ### Comparison counts -/

/-- A node without separators costs what its only child costs. -/
@[simp] theorem countQueries_rangeQ_node_nil (lo hi : α) (first : BPlusTree α β) :
    (rangeQ lo hi (.node first [])).countQueries BTree.orderOracle =
      (rangeQ lo hi first).countQueries BTree.orderOracle := by
  simp [rangeQ, rangeM]

/-- The first separator is compared with both bounds. The child before it is searched unless the
separator is at most `lo`, and the walk goes on, as on the node without its first child and
separator, when the separator is at most `hi`. -/
@[simp] theorem countQueries_rangeQ_node_cons (lo hi s : α) (first c : BPlusTree α β)
    (rest : List (Branch α β)) :
    (rangeQ lo hi (.node first ((s, c) :: rest))).countQueries BTree.orderOracle =
      2 + (if s ≤ lo then 0 else (rangeQ lo hi first).countQueries BTree.orderOracle) +
        (if s ≤ hi then (rangeQ lo hi (.node c rest)).countQueries BTree.orderOracle else 0) := by
  by_cases hlo : s ≤ lo <;> by_cases hhi : s ≤ hi <;>
    simp [rangeQ, rangeM, hlo, hhi] <;> omega

/-- Taking the keys up to `hi` asks one comparison per entry taken and at most one more, for the
key that stops the scan. -/
private theorem countQueries_takeUpToM_le (hi : α) (l : List (α × β)) :
    (SortedAssoc.takeUpToM LEQuery.ask hi l).countQueries BTree.orderOracle ≤
      (Id.run (SortedAssoc.takeUpToM leI hi l)).length + 1 := by
  induction l with
  | nil => simp [SortedAssoc.takeUpToM]
  | cons p l ih =>
    by_cases h : p.1 ≤ hi <;> simp [SortedAssoc.takeUpToM, leI, h]
    omega

/-- Taking the keys up to `hi` asks at most one comparison per entry. -/
private theorem countQueries_takeUpToM_le_length (hi : α) (l : List (α × β)) :
    (SortedAssoc.takeUpToM LEQuery.ask hi l).countQueries BTree.orderOracle ≤ l.length := by
  induction l with
  | nil => simp [SortedAssoc.takeUpToM]
  | cons p l ih =>
    by_cases h : p.1 ≤ hi <;> simp [SortedAssoc.takeUpToM, h]
    omega

/-- The empty leaf costs no comparison. -/
private theorem countQueries_rangeQ_leaf_nil (lo hi : α) :
    (rangeQ lo hi (.leaf [] : BPlusTree α β)).countQueries BTree.orderOracle = 0 := by
  simp [rangeQ, rangeM, SortedAssoc.rangeM]

/-- A leaf costs at most one comparison per entry and one more: the first key that is not below
`lo` is compared with both bounds. -/
private theorem countQueries_rangeQ_leaf_le (lo hi : α) (entries : List (α × β)) :
    (rangeQ lo hi (.leaf entries)).countQueries BTree.orderOracle ≤ entries.length + 1 := by
  rw [rangeQ, rangeM, pure_bind]
  induction entries with
  | nil => simp [SortedAssoc.rangeM]
  | cons p l ih =>
    have := countQueries_takeUpToM_le_length hi (p :: l)
    rw [List.length_cons] at this
    by_cases h : lo ≤ p.1 <;> simp [SortedAssoc.rangeM, h] <;> omega

/-- A leaf whose keys are all at least `lo` costs at most two comparisons beyond one per entry
returned: the first key is compared with `lo`, and the key that stops the scan with `hi`. -/
private theorem countQueries_rangeQ_leaf_le_of_forall_lo_le {lo hi : α} {entries : List (α × β)}
    (hlo : ∀ p ∈ entries, lo ≤ p.1) :
    (rangeQ lo hi (.leaf entries)).countQueries BTree.orderOracle ≤
      (range lo hi (.leaf entries)).length + 2 := by
  rw [rangeQ, rangeM, pure_bind, range_leaf]
  cases entries with
  | nil => simp [SortedAssoc.rangeM]
  | cons p l =>
    have h : lo ≤ p.1 := hlo p List.mem_cons_self
    have := countQueries_takeUpToM_le hi (p :: l)
    rw [SortedAssoc.idRun_rangeM_cons, ite_eq_left h]
    simp [SortedAssoc.rangeM, h]
    omega

/-! ### Auxiliary bounds -/

omit [LinearOrder α] in
/-- For an occupied first child of a node and per-level charge `m ≥ 4 * t - 2`, the child's
budget fits below the root of its parent. -/
private theorem first_budget_le {m : ℕ} {first : BPlusTree α β} (rest : List (Branch α β))
    (hfirst : Occupied t first) (hm : 4 * t - 2 ≤ m) :
    2 * first.width + m * (first.height - 1) ≤ m * ((node first rest).height - 1) := by
  have := hfirst.width_le
  exact (add_mul_pred_le (by omega) first.height_pos).trans (Nat.mul_le_mul_left m
    (by have := height_first_succ_le (first := first) (rest := rest); omega))

omit [LinearOrder α] in
/-- The node without its first child and separator is no higher than the node. -/
private theorem height_node_le_height_node_cons (first c : BPlusTree α β) (s : α)
    (rest : List (Branch α β)) :
    (node c rest).height ≤ (node first ((s, c) :: rest)).height := by
  simp only [height_node, heightRest_cons]
  omega

/-- The number of entries returned at a node's first separator. -/
private theorem length_range_node_cons (lo hi s : α) (first c : BPlusTree α β)
    (rest : List (Branch α β)) :
    (range lo hi (.node first ((s, c) :: rest))).length =
      (if s ≤ lo then 0 else (range lo hi first).length) +
        if s ≤ hi then (range lo hi (.node c rest)).length else 0 := by
  rw [range_node_cons]
  split_ifs <;> simp

/-- Under the search invariant the first child of a node has an entry. -/
private theorem SearchInvariant.size_first_pos {first : BPlusTree α β} {rest : List (Branch α β)}
    (h : SearchInvariant t (.node first rest)) : 0 < first.size :=
  (h.occupied first List.mem_cons_self).size_pos h.two_le

/-- Under the search invariant the node without its first child and separator has an entry. -/
private theorem SearchInvariant.size_tail_pos {first c : BPlusTree α β} {s : α}
    {rest : List (Branch α β)} (h : SearchInvariant t (.node first ((s, c) :: rest))) :
    0 < (node c rest).size := by
  have := h.tail.size_first_pos
  rw [size_node]
  omega

variable {lo hi : α}

/-- A query whose interval contains every entry of a tree that has one costs four comparisons
per entry returned, less two: every separator is compared with both bounds, every leaf costs one
comparison more than it has entries, and there is one separator fewer than there are leaves. -/
private theorem countQueries_rangeQ_add_two_le (h : SearchInvariant t tr)
    (hin : ∀ p ∈ tr.toList, lo ≤ p.1 ∧ p.1 ≤ hi) (hpos : 0 < tr.size) :
    (rangeQ lo hi tr).countQueries BTree.orderOracle + 2 ≤ 4 * (range lo hi tr).length := by
  induction h using SearchInvariant.induction with
  | leaf entries h =>
    have hk : (range lo hi (.leaf entries)).length = entries.length := by
      rw [range_leaf, SortedAssoc.idRun_rangeM (by simpa using h.sorted), SortedAssoc.range,
        List.filter_eq_self.2 (by simpa using hin)]
    have := countQueries_rangeQ_leaf_le lo hi entries
    rw [size_leaf] at hpos
    omega
  | node_nil first h ih =>
    simpa using ih (by simpa using hin) h.size_first_pos
  | node_cons first s c rest h hlt hge ihFirst ihTail =>
    rw [toList_node_cons, List.forall_mem_append] at hin
    obtain ⟨p, hp⟩ := List.exists_mem_of_length_pos h.size_first_pos
    obtain ⟨q, hq⟩ := List.exists_mem_of_length_pos h.size_tail_pos
    have hlo : ¬ s ≤ lo := not_le.2 ((hin.1 p hp).1.trans_lt (hlt p hp))
    have hhi : s ≤ hi := (hge q hq).trans (hin.2 q hq).2
    have := ihFirst hin.1 h.size_first_pos
    have := ihTail hin.2 h.size_tail_pos
    rw [countQueries_rangeQ_node_cons, length_range_node_cons]
    simp only [hlo, hhi, ↓reduceIte]
    omega

/-- A query on a tree whose keys are all at least `lo` costs at most two comparisons per level
beyond four per entry returned: the separator above `hi` that stops the walk on the path toward
`hi`, and in the leaf the first key and the key that stops the scan. -/
private theorem countQueries_rangeQ_le_of_forall_lo_le (h : SearchInvariant t tr)
    (hlo : ∀ p ∈ tr.toList, lo ≤ p.1) :
    (rangeQ lo hi tr).countQueries BTree.orderOracle ≤
      2 * tr.height + 4 * (range lo hi tr).length := by
  induction h using SearchInvariant.induction with
  | leaf entries h =>
    have := countQueries_rangeQ_leaf_le_of_forall_lo_le (hi := hi) (by simpa using hlo)
    rw [height_leaf]
    omega
  | node_nil first h ih =>
    have := ih (by simpa using hlo)
    have := height_first_succ_le (first := first) (rest := [])
    simp only [countQueries_rangeQ_node_nil, range_node_nil]
    omega
  | node_cons first s c rest h hlt hge ihFirst ihTail =>
    rw [toList_node_cons, List.forall_mem_append] at hlo
    obtain ⟨p, hp⟩ := List.exists_mem_of_length_pos h.size_first_pos
    have hs : ¬ s ≤ lo := not_le.2 ((hlo.1 p hp).trans_lt (hlt p hp))
    have := height_first_succ_le (first := first) (rest := (s, c) :: rest)
    have := height_node_le_height_node_cons first c s rest
    rw [countQueries_rangeQ_node_cons, length_range_node_cons]
    by_cases hhi : s ≤ hi
    · have := countQueries_rangeQ_add_two_le (h.child List.mem_cons_self)
        (fun p hp => ⟨hlo.1 p hp, ((hlt p hp).trans_le hhi).le⟩) h.size_first_pos
      have := ihTail hlo.2
      simp only [hs, hhi, ↓reduceIte]
      omega
    · have := ihFirst hlo.1
      simp only [hs, hhi, ↓reduceIte]
      omega

/-- Below the root, a level needs only `4 * t - 2` comparisons when all keys are at most `hi`.
Allowing two more comparisons per level also covers the path that stops at `hi`. In either case
the bound charges two comparisons per separator or entry at the root and four per returned
entry. -/
private theorem countQueries_rangeQ_le_width (h : SearchInvariant t tr) {m : ℕ}
    (hm : 4 * t - 2 ≤ m) (hmode : (∀ p ∈ tr.toList, p.1 ≤ hi) ∨ 4 * t ≤ m) :
    (rangeQ lo hi tr).countQueries BTree.orderOracle ≤
      2 * tr.width + m * (tr.height - 1) + 4 * (range lo hi tr).length := by
  induction h using SearchInvariant.induction generalizing m with
  | leaf entries h =>
    cases entries with
    | nil => simp [countQueries_rangeQ_leaf_nil]
    | cons p l =>
      have := countQueries_rangeQ_leaf_le lo hi (p :: l)
      simp only [width_leaf, List.length_cons] at this ⊢
      omega
  | node_nil first h ih =>
    have := ih hm (by simpa using hmode)
    have := first_budget_le [] (h.occupied first List.mem_cons_self) hm
    simp only [countQueries_rangeQ_node_nil, range_node_nil, width_node, List.length_nil]
    omega
  | node_cons first s c rest h hlt hge ihFirst ihTail =>
    have hfirst := h.occupied first List.mem_cons_self
    rw [toList_node_cons, List.forall_mem_append] at hmode
    rw [countQueries_rangeQ_node_cons, length_range_node_cons]
    simp only [width_node, List.length_cons]
    by_cases hlo : s ≤ lo <;> by_cases hhi : s ≤ hi
    · have hright := ihTail hm (hmode.imp And.right id)
      rw [width_node] at hright
      have := Nat.mul_le_mul_left m
        (Nat.sub_le_sub_right (height_node_le_height_node_cons first c s rest) 1)
      simp only [hlo, hhi, ↓reduceIte]
      omega
    · simp only [hlo, hhi, ↓reduceIte]
      omega
    · have hleft := ihFirst (m := 4 * t - 2) le_rfl
        (Or.inl fun p hp => ((hlt p hp).trans_le hhi).le)
      have hbudget := first_budget_le ((s, c) :: rest) hfirst (m := 4 * t - 2) le_rfl
      have hlo' : ∀ p ∈ (node c rest).toList, lo ≤ p.1 := fun p hp =>
        ((not_le.1 hlo).trans_le (hge p hp)).le
      rcases hmode with ⟨_, hright⟩ | hwide
      · have := countQueries_rangeQ_add_two_le h.tail (fun p hp => ⟨hlo' p hp, hright p hp⟩)
          h.size_tail_pos
        have := Nat.mul_le_mul_right ((node first ((s, c) :: rest)).height - 1) hm
        simp only [hlo, hhi, ↓reduceIte]
        omega
      · -- No returned entry pays for the separator, so the node left with no separator is
        -- charged as its only child, one level down.
        have hfh := height_first_succ_le (first := first) (rest := (s, c) :: rest)
        let levels := (node first ((s, c) :: rest)).height - 1
        have hscale : 4 * t * levels ≤ m * levels := Nat.mul_le_mul_right levels hwide
        have hsplit : (4 * t - 2) * levels + 2 * levels = 4 * t * levels := by
          rw [← Nat.add_mul, Nat.sub_add_cancel (by have := h.two_le; omega)]
        cases rest with
        | nil =>
          have := countQueries_rangeQ_le_of_forall_lo_le (hi := hi)
            (h.tail.child List.mem_cons_self) (by simpa using hlo')
          have := height_succ_le_of_mem_rest (first := first) (rest := [(s, c)])
            (e := (s, c)) List.mem_cons_self
          simp only [hlo, hhi, ↓reduceIte, countQueries_rangeQ_node_nil, range_node_nil,
            List.length_nil]
          lia
        | cons e rest =>
          have := countQueries_rangeQ_le_of_forall_lo_le (hi := hi) h.tail hlo'
          have := height_node_le_height_node_cons first c s (e :: rest)
          simp only [hlo, hhi, ↓reduceIte, List.length_cons]
          lia
    · have := ihFirst hm (hmode.imp And.left id)
      have := first_budget_le ((s, c) :: rest) hfirst hm
      simp only [hlo, hhi, ↓reduceIte]
      omega

/-! ### The comparison bound -/

/-- A closed-interval query on a well-formed tree makes at most `4 * t * height + 4 * k`
comparisons under the order's oracle, where `k` is the number of entries it returns. A returned
leaf of `n` entries costs `n + 1` comparisons and the separator before it two, which is at most
four per entry; at each level the path toward `lo` costs at most `2 * (2 * t - 1)` more and the
path toward `hi` at most two. -/
theorem countQueries_rangeQ_le (h : IsWF t tr) (lo hi : α) :
    (rangeQ lo hi tr).countQueries BTree.orderOracle ≤
      4 * t * tr.height + 4 * (range lo hi tr).length := by
  have hcost := countQueries_rangeQ_le_width (lo := lo) (hi := hi) h.searchInvariant
    (Nat.sub_le (4 * t) 2) (Or.inr le_rfl)
  have hbudget := add_mul_pred_le (a := 2 * tr.width) (m := 4 * t)
    (by have := h.width_le; omega) tr.height_pos
  exact hcost.trans (Nat.add_le_add_right hbudget _)

end Comparisons

end Cslib.DataStructure.BPlusTree
