/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import Mathlib.Data.Finset.Card
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Foundations.Data.List.ConsecutivePairs
import CslibFrontier.Foundations.Data.List.Counting
import CslibFrontier.Foundations.Data.List.EraseDupsBy

/-!
# Pruning a level along a Hausdorff decomposition

Arvind, Köbler and Mundhenk's procedure `PRUNE` [Arvind, Köbler and Mundhenk, Theorem 3.4]
[ArvindKoblerMundhenk1992], on an abstract list of nodes. Let `N` be a level whose members of a
set `L` are exactly its first `h + 1` nodes, and let `L` have a Hausdorff decomposition on `N`:
there are sets `C 0 ⊇ C 1 ⊇ ⋯` such that a node is in `L` exactly when it is in `C (2 d)` but not
in `C (2 d + 1)` for some `d < D`. If each `C j` with `j < 2 D` reduces conjunctively to a set with
at most `s` members on `N`, the queries `Q j` of a node all lying in it exactly when the node is
in `C j`, then `PRUNE` keeps the node at position `h` (`Cslib.Complexity.BTT.getElem_mem_prune`)
and keeps at most `2 D (s + 2) ^ (2 D)` nodes (`Cslib.Complexity.BTT.length_prune_le`).

`PRUNE` works with positions in `N`. At depth `d` it runs `SEARCH-RIGHT` with the queries
`Q (2 d)` from each start position (`Cslib.Complexity.BTT.searchRightFrom`), and `SEARCH-LEFT`
with the queries `Q (2 d + 1)` from each position that `SEARCH-RIGHT` keeps
(`Cslib.Complexity.BTT.searchLeftFrom`). `SEARCH-LEFT` is `SEARCH-RIGHT` on the positions up to
its start in decreasing order. The positions kept by `SEARCH-LEFT` are the start positions of the
next depth.

Why the node at position `h` is kept, following the source. At depth `d`, some start position
`l ≤ h` begins a run of nodes in `C (2 d)` reaching `h`. Let `r ≥ h` end the longest such run.
`SEARCH-RIGHT` keeps `r`, since the next node, if any, is outside `C (2 d)`
(`Cslib.Complexity.BTT.mem_searchRightFrom`). The nodes after `h` up to `r` are in `C (2 d)` but
not in `L`, so they are in `C (2 d + 1)`. Let `m` start the longest run of nodes in `C (2 d + 1)`
ending at `r`; `SEARCH-LEFT` keeps `m` (`Cslib.Complexity.BTT.mem_searchLeftFrom`). If the node at
`h` is outside `C (2 d + 1)`, then `m = h + 1`, and `h` is collected as `r` when `r = h` or as
`m - 1` otherwise. If it is in `C (2 d + 1)`, then `m ≤ h`, and the nodes from `m` to `h` are in
`L` and in `C (2 d + 1)`, hence in `C (2 d + 2)`: the argument repeats at depth `d + 1` from `m`.
At depth `D` that would put the node at `h` in every `C j`, so outside `L`; the recursion collects
`h` before.

The source's `SEARCH-RIGHT` and `SEARCH-LEFT` stop once more than `s` distinct queries have been
collected, and its `PRUNE` returns the nodes before those that `SEARCH-LEFT` keeps. Here both scans
are `Cslib.Complexity.BTT.searchRight`, which reads the whole list and does not test its
first node against the empty set of queries, so `SEARCH-LEFT` from `r` never keeps `r + 1`. The
positions kept by `SEARCH-RIGHT` are collected as well, which covers the case `r = h`, where the
source's `SEARCH-LEFT` keeps `r + 1`, possibly past the end of the level.

## Main definitions

* `Cslib.Complexity.BTT.hasNewQuery`, `Cslib.Complexity.BTT.searchRight`: the base `SEARCH-RIGHT`
  scan on an arbitrary list.
* `Cslib.Complexity.BTT.queriesAt`: the queries of the node at a position.
* `Cslib.Complexity.BTT.searchRightFrom`, `Cslib.Complexity.BTT.searchLeftFrom`: `SEARCH-RIGHT`
  and `SEARCH-LEFT` on positions.
* `Cslib.Complexity.BTT.prunePositions`, `Cslib.Complexity.BTT.prune`: `PRUNE`, on positions and
  on nodes.

## Main results

* `Cslib.Complexity.BTT.searchRight_sublist`, `Cslib.Complexity.BTT.length_searchRight_le`,
  `Cslib.Complexity.BTT.mem_searchRight`: `SEARCH-RIGHT` keeps at most `s + 2` nodes and retains
  the end of every initial run of nodes whose queries lie in a set of at most `s` members.
* `Cslib.Complexity.BTT.mem_searchRightFrom`, `Cslib.Complexity.BTT.mem_searchLeftFrom`: the
  searches keep the ends of runs of nodes of a set with conjunctive queries (the source's Claims 1
  and 2).
* `Cslib.Complexity.BTT.getElem_mem_prune`: `PRUNE` keeps the last node of the level in `L` (the
  source's Claim 3).
* `Cslib.Complexity.BTT.prune_sublist`, `Cslib.Complexity.BTT.length_prune_le`: `PRUNE` keeps at
  most `2 D (s + 2) ^ (2 D)` nodes of its level, in order.
* `Cslib.Complexity.BTT.computableInPolyTime_prune`: `PRUNE` with a fixed number of depths is
  polynomial-time.

## References

* [V. Arvind, J. Köbler, M. Mundhenk, *On Bounded Truth-Table, Conjunctive, and Randomized
  Reductions to Sparse Sets*][ArvindKoblerMundhenk1992]
-/

@[expose] public section

namespace Cslib.Complexity.BTT

/-! ### `SEARCH-RIGHT` -/

section SearchRight

variable {α κ : Type*} [DecidableEq κ] (Q : α → List κ) (s : ℕ)

/-- The test of `SEARCH-RIGHT` at the node `z` after the nodes `pre`, with the queries `Q` and the
bound `s`: the queries of the nodes `pre` have at most `s` distinct values, and `z` has a query that
is not among them. -/
def hasNewQuery (pre : List α) (z : α) : Bool :=
  decide (((pre.flatMap Q).eraseDupsBy fun u u' => decide (u = u')).length ≤ s) &&
    (Q z).any fun u => decide (u ∉ pre.flatMap Q)

/-- **`SEARCH-RIGHT`** with the queries `Q` and the bound `s`, on a level in increasing order: keep
each node whose successor `z` passes `hasNewQuery` with the nodes up to the node, and keep the
last node. -/
def searchRight (l : List α) : List α :=
  (((l.zip l.tail).zipIdx.filter fun ((_, z), j) => hasNewQuery Q s (l.take (j + 1)) z).map
    fun ((y, _), _) => y) ++ l.drop (l.length - 1)

variable {Q s}

/-- The distinct queries of the nodes `pre` are as many as `hasNewQuery` counts. -/
private theorem length_eraseDupsBy_flatMap (pre : List α) :
    ((pre.flatMap Q).eraseDupsBy fun u u' => decide (u = u')).length =
      (pre.flatMap Q).toFinset.card := by
  rw [← List.toFinset_card_of_nodup (List.nodup_eraseDupsBy_eq _)]
  exact congrArg Finset.card (Finset.ext fun _ => by simp [List.mem_eraseDupsBy_eq])

/-- `SEARCH-RIGHT` keeps a sublist of its level. -/
theorem searchRight_sublist (l : List α) : (searchRight Q s l).Sublist l := by
  have hmap : (l.consecutivePairs.zipIdx.map fun ((y, _), _) => y) =
      l.take (l.length - 1) := by
    rw [← List.dropLast_eq_take, ← List.map_fst_consecutivePairs]
    exact (List.map_map ..).symm.trans (congrArg (List.map Prod.fst) (List.zipIdx_map_fst 0 _))
  conv_rhs => rw [← List.take_append_drop (l.length - 1) l]
  exact (hmap ▸ List.filter_sublist.map _).append (List.Sublist.refl _)

/-- A node passing the test of `SEARCH-RIGHT` raises the number of distinct queries seen: the nodes
up to any later node have more distinct queries. -/
private theorem card_lt_of_hasNewQuery {l : List α} {j j' : ℕ} {z : α} (hz : l[j + 1]? = some z)
    (hnew : hasNewQuery Q s (l.take (j + 1)) z = true) (hjj' : j < j') :
    ((l.take (j + 1)).flatMap Q).toFinset.card < ((l.take (j' + 1)).flatMap Q).toFinset.card := by
  rw [hasNewQuery, Bool.and_eq_true, List.any_eq_true] at hnew
  obtain ⟨-, u, hu, hnotin⟩ := hnew
  refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.2 ⟨u, ?_, ?_⟩)
  · intro x hx
    obtain ⟨y, hy, hxy⟩ := List.mem_flatMap.1 (List.mem_toFinset.1 hx)
    exact List.mem_toFinset.2 (List.mem_flatMap.2
      ⟨y, (List.take_prefix_take_left (Nat.succ_le_succ hjj'.le)).subset hy, hxy⟩)
  · exact List.mem_toFinset.2 (List.mem_flatMap.2 ⟨z, List.mem_of_getElem? (i := j + 1)
      (by simpa [List.getElem?_take, Nat.succ_lt_succ hjj'] using hz), hu⟩)
  · simpa using of_decide_eq_true hnotin

/-- **`SEARCH-RIGHT` keeps at most `s + 2` nodes**: the last one, and at most `s + 1` others,
since each raises the number of distinct queries seen, which is at most `s` when it is kept. -/
theorem length_searchRight_le (l : List α) : (searchRight Q s l).length ≤ s + 2 := by
  set P := (l.zip l.tail).zipIdx
  set F := P.filter fun ((_, z), j) => hasNewQuery Q s (l.take (j + 1)) z
  set c : ℕ → ℕ := fun j => ((l.take (j + 1)).flatMap Q).toFinset.card
  have hP : P.Pairwise fun p q => p.2 < q.2 := by
    have := List.pairwise_lt_range' (s := 0) (n := (l.zip l.tail).length)
    rwa [← List.zipIdx_map_snd 0, List.pairwise_map] at this
  have hmemF {p} (hp : p ∈ F) :
      l[p.2 + 1]? = some p.1.2 ∧ hasNewQuery Q s (l.take (p.2 + 1)) p.1.2 = true :=
    ⟨List.getElem?_tail ▸
      (List.getElem?_zip_eq_some.1 (List.mem_zipIdx_iff_getElem?.1 (List.mem_filter.1 hp).1)).2,
      (List.mem_filter.1 hp).2⟩
  have hsorted : (F.map fun p => c p.2).Pairwise (· < ·) :=
    List.pairwise_map.2 ((hP.sublist List.filter_sublist).imp_of_mem
      fun hp _ hlt => card_lt_of_hasNewQuery (hmemF hp).1 (hmemF hp).2 hlt)
  have hsub : (F.map fun p => c p.2) ⊆ List.range (s + 1) := by
    intro n hn
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hn
    have hnew := (hmemF hp).2
    rw [hasNewQuery, Bool.and_eq_true, decide_eq_true_iff, length_eraseDupsBy_flatMap] at hnew
    exact List.mem_range.2 (Nat.lt_succ_of_le hnew.1)
  have hF := List.Nodup.length_le_of_subset (hsorted.imp ne_of_lt) hsub
  simp only [searchRight, F, P, List.length_append, List.length_map, List.length_drop,
    List.length_range] at hF ⊢
  omega

/-- **`SEARCH-RIGHT` keeps the end of a run of nodes whose queries lie in a small set.** If every
query of the nodes `A` and of `y` lies in a set `K` whose finite subsets have at most `s` members,
and the node after `y`, if any, has a query outside `K`, then `SEARCH-RIGHT` keeps `y`. -/
theorem mem_searchRight {K : Set κ} (hc : ∀ T : Finset κ, (∀ u ∈ T, u ∈ K) → T.card ≤ s)
    {A B : List α} {y : α} (hA : ∀ x ∈ A ++ [y], ∀ u ∈ Q x, u ∈ K)
    (hB : ∀ z ∈ B.head?, ∃ u ∈ Q z, u ∉ K) : y ∈ searchRight Q s (A ++ y :: B) := by
  rw [searchRight, List.mem_append]
  cases B with
  | nil => exact .inr (by simp)
  | cons z B =>
    refine .inl (List.mem_map.2 ⟨((y, z), A.length), List.mem_filter.2 ⟨?_, ?_⟩, rfl⟩)
    · rw [List.mem_zipIdx_iff_getElem?, List.getElem?_zip_eq_some, List.getElem?_tail]
      simp
    · obtain ⟨u, hu, huK⟩ := hB z (by simp)
      have htake : (A ++ y :: z :: B).take (A.length + 1) = A ++ [y] := by
        simp [List.take_append]
      have hW : ∀ u ∈ (A ++ [y]).flatMap Q, u ∈ K := fun u hu => by
        obtain ⟨x, hx, hux⟩ := List.mem_flatMap.1 hu; exact hA x hx u hux
      change hasNewQuery Q s ((A ++ y :: z :: B).take (A.length + 1)) z = true
      rw [htake, hasNewQuery, Bool.and_eq_true, decide_eq_true_iff, length_eraseDupsBy_flatMap,
        List.any_eq_true]
      exact ⟨hc _ fun u hu => hW u (List.mem_toFinset.1 hu),
        u, hu, decide_eq_true fun h => huK (hW u h)⟩

end SearchRight

/-! ### `SEARCH-RIGHT` and `SEARCH-LEFT` on positions -/

section Search

variable {α κ : Type*} [DecidableEq κ]

/-- The queries `Q` of the node at position `i` of `N`; there are none past the end of `N`. -/
def queriesAt (Q : α → List κ) (N : List α) (i : ℕ) : List κ :=
  (N.map Q).getD i []

/-- **`SEARCH-RIGHT` from the position `l`**, with the queries `Q` and the bound `s`: the
positions of `N` kept by `Cslib.Complexity.BTT.searchRight` on the positions from `l` on,
in increasing order. -/
def searchRightFrom (Q : α → List κ) (s : ℕ) (N : List α) (l : ℕ) : List ℕ :=
  searchRight (queriesAt Q N) s ((List.range N.length).drop l)

/-- **`SEARCH-LEFT` from the position `r`**, with the queries `Q` and the bound `s`: the positions
kept by `Cslib.Complexity.BTT.searchRight` on the positions up to `r`, in decreasing
order. -/
def searchLeftFrom (Q : α → List κ) (s : ℕ) (N : List α) (r : ℕ) : List ℕ :=
  searchRight (queriesAt Q N) s (List.range (r + 1)).reverse

variable {Q : α → List κ} {s : ℕ} {N : List α}

/-- Splitting the positions from `a` below `c` at `b`. -/
private theorem range'_split {a b c : ℕ} (hab : a ≤ b) (hbc : b < c) :
    List.range' a (c - a) = List.range' a (b - a) ++ b :: List.range' (b + 1) (c - (b + 1)) := by
  rw [← List.range'_succ, show c - a = (b - a) + (c - (b + 1) + 1) by omega,
    ← List.range'_append_1, show a + (b - a) = b by omega]

omit [DecidableEq κ] in
theorem queriesAt_of_lt {i : ℕ} (hi : i < N.length) : queriesAt Q N i = Q N[i] := by
  simp [queriesAt, List.getElem?_eq_getElem hi]

theorem length_searchRightFrom_le (l : ℕ) : (searchRightFrom Q s N l).length ≤ s + 2 :=
  length_searchRight_le _

theorem length_searchLeftFrom_le (r : ℕ) : (searchLeftFrom Q s N r).length ≤ s + 2 :=
  length_searchRight_le _

variable {C : α → Prop} {K : Set κ}

/-- **`SEARCH-RIGHT` keeps the end of a run** (the source's Claim 1). If the nodes at the positions
from `l` to `r` are in a set `C` whose members are the nodes with all their queries in `K`, which
has at most `s` members, and the node after `r`, if any, is not in `C`, then `SEARCH-RIGHT` from
`l` keeps `r`. -/
theorem mem_searchRightFrom (hC : ∀ y ∈ N, C y ↔ ∀ w ∈ Q y, w ∈ K)
    (hc : ∀ T : Finset κ, (∀ w ∈ T, w ∈ K) → T.card ≤ s) {l r : ℕ} (hlr : l ≤ r)
    (hr : r < N.length) (hrun : ∀ i (hi : i < N.length), l ≤ i → i ≤ r → C N[i])
    (hnext : ∀ hr' : r + 1 < N.length, ¬ C N[r + 1]) :
    r ∈ searchRightFrom Q s N l := by
  rw [searchRightFrom, List.range_eq_range', List.drop_range', Nat.zero_add, Nat.mul_one,
    range'_split hlr hr]
  refine mem_searchRight (K := K) hc (fun x hx w hw => ?_) fun z hz => ?_
  · simp only [List.mem_append, List.mem_range'_1, List.mem_singleton] at hx
    have hxN : x < N.length := by omega
    rw [queriesAt_of_lt hxN] at hw
    exact (hC _ (List.getElem_mem hxN)).1 (hrun x hxN (by omega) (by omega)) w hw
  · obtain ⟨rfl, hz'⟩ : z = r + 1 ∧ r + 1 < N.length := by
      rcases hlen : N.length - (r + 1) with _ | k
      · simp [hlen] at hz
      · rw [hlen, List.range'_succ, List.head?_cons, Option.mem_some_iff] at hz
        omega
    rw [queriesAt_of_lt hz']
    simpa using mt (hC _ (List.getElem_mem hz')).2 (hnext hz')

/-- **`SEARCH-LEFT` keeps the start of a run** (the source's Claim 2). If the nodes at the
positions from `m` to `r` are in a set `C` whose members are the nodes with all their queries in
`K`, which has at most `s` members, and the node before `m`, if any, is not in `C`, then
`SEARCH-LEFT` from `r` keeps `m`. -/
theorem mem_searchLeftFrom (hC : ∀ y ∈ N, C y ↔ ∀ w ∈ Q y, w ∈ K)
    (hc : ∀ T : Finset κ, (∀ w ∈ T, w ∈ K) → T.card ≤ s) {m r : ℕ} (hmr : m ≤ r)
    (hr : r < N.length) (hrun : ∀ i (hi : i < N.length), m ≤ i → i ≤ r → C N[i])
    (hprev : ∀ hm : 0 < m, ¬ C N[m - 1]) :
    m ∈ searchLeftFrom Q s N r := by
  have hsplit : (List.range (r + 1)).reverse =
      (List.range' (m + 1) (r - m)).reverse ++ m :: (List.range m).reverse := by
    have hr := range'_split (Nat.zero_le m) (Nat.lt_add_one_of_le hmr)
    simp only [Nat.sub_zero, Nat.add_sub_add_right, ← List.range_eq_range'] at hr
    rw [hr, List.reverse_append, List.reverse_cons, List.append_assoc, List.singleton_append]
  rw [searchLeftFrom, hsplit]
  refine mem_searchRight (K := K) hc (fun x hx w hw => ?_) fun z hz => ?_
  · simp only [List.mem_append, List.mem_reverse, List.mem_range'_1, List.mem_singleton] at hx
    have hxN : x < N.length := by omega
    rw [queriesAt_of_lt hxN] at hw
    exact (hC _ (List.getElem_mem hxN)).1 (hrun x hxN (by omega) (by omega)) w hw
  · obtain ⟨hm, rfl⟩ : 0 < m ∧ z = m - 1 := by
      rcases m with _ | m
      · simp at hz
      · rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
          List.head?_cons, Option.mem_some_iff] at hz
        omega
    have hzN : m - 1 < N.length := by omega
    rw [queriesAt_of_lt hzN]
    simpa using mt (hC _ (List.getElem_mem hzN)).2 (hprev hm)

end Search

/-! ### `PRUNE` -/

section Prune

variable {α κ : Type*} [DecidableEq κ]

/-- **`PRUNE` on positions**: the positions of `N` collected at the depths `d, …, d + n - 1` from
the start positions `starts`, with the queries `Q` and the bound `s`. At depth `d`, `SEARCH-RIGHT`
with the queries `Q (2 d)` runs from every start position, and `SEARCH-LEFT` with the queries
`Q (2 d + 1)` from every position it keeps. The positions kept by `SEARCH-RIGHT`, the positions
before those kept by `SEARCH-LEFT`, and the positions collected from the latter at the next depths
are collected. -/
def prunePositions (Q : ℕ → α → List κ) (s : ℕ) (N : List α) : ℕ → ℕ → List ℕ → List ℕ
  | 0, _, _ => []
  | n + 1, d, starts =>
    let right := starts.flatMap (searchRightFrom (Q (2 * d)) s N)
    let left := right.flatMap (searchLeftFrom (Q (2 * d + 1)) s N)
    right ++ left.map (· - 1) ++ prunePositions Q s N n (d + 1) left

/-- **`PRUNE`** with the queries `Q`, the bound `s` and `D` depths: the nodes of `N` at the
positions collected from the first position, in their order in `N`. -/
def prune (Q : ℕ → α → List κ) (s D : ℕ) (N : List α) : List α :=
  ((N.zip (List.range N.length)).filter fun p => decide (p.2 ∈ prunePositions Q s N D 0 [0])).map
    Prod.fst

variable {Q : ℕ → α → List κ} {s D : ℕ} {N : List α}

theorem prune_sublist : (prune Q s D N).Sublist N := by
  simpa [prune, List.map_fst_zip] using (List.filter_sublist (l := N.zip (List.range N.length))
    (p := fun p => decide (p.2 ∈ prunePositions Q s N D 0 [0]))).map Prod.fst

/-- A node at a collected position is kept. -/
theorem getElem_mem_prune_of_mem {h : ℕ} (hh : h < N.length)
    (hmem : h ∈ prunePositions Q s N D 0 [0]) : N[h] ∈ prune Q s D N := by
  refine List.mem_map.2 ⟨(N[h], h), List.mem_filter.2 ⟨?_, by simpa using hmem⟩, rfl⟩
  rw [List.mem_iff_getElem]
  exact ⟨h, by simpa using hh, by simp⟩

/-- At most `2 n (s + 2) ^ (2 n)` positions are collected from each start position. -/
theorem length_prunePositions_le (n d : ℕ) (starts : List ℕ) :
    (prunePositions Q s N n d starts).length ≤ 2 * n * starts.length * (s + 2) ^ (2 * n) := by
  induction n generalizing d starts with
  | zero => simp [prunePositions]
  | succ n ih =>
    set right := starts.flatMap (searchRightFrom (Q (2 * d)) s N)
    set left := right.flatMap (searchLeftFrom (Q (2 * d + 1)) s N)
    have hright : right.length ≤ starts.length * (s + 2) :=
      List.length_flatMap_le fun _ _ => length_searchRightFrom_le _
    have hleft : left.length ≤ starts.length * (s + 2) ^ 2 :=
      (List.length_flatMap_le fun _ _ => length_searchLeftFrom_le _).trans
        ((Nat.mul_le_mul_right _ hright).trans_eq (by ring))
    have hrec := ih (d + 1) left
    simp only [prunePositions, List.length_append, List.length_map]
    set P := s + 2
    set X := P ^ (2 * n)
    set Y := starts.length * P ^ 2 * X
    have hX : 1 ≤ X := Nat.one_le_pow _ _ (by omega)
    have h1 : starts.length * P ≤ Y := by
      have : P ≤ P ^ 2 * X := (Nat.le_self_pow (by omega) P).trans (Nat.le_mul_of_pos_right _ hX)
      calc starts.length * P ≤ starts.length * (P ^ 2 * X) := Nat.mul_le_mul_left _ this
        _ = Y := by ring
    have h2 : starts.length * P ^ 2 ≤ Y := Nat.le_mul_of_pos_right _ hX
    have h3 : 2 * n * left.length * X ≤ 2 * n * Y := by
      calc 2 * n * left.length * X ≤ 2 * n * (starts.length * P ^ 2) * X := by gcongr
        _ = 2 * n * Y := by ring
    have hgoal : 2 * (n + 1) * starts.length * P ^ (2 * (n + 1)) = 2 * (n + 1) * Y := by
      rw [Nat.mul_add, mul_one, pow_add]
      ring
    rw [hgoal]
    nlinarith [hright.trans h1, hleft.trans h2, hrec.trans h3]

/-- **`PRUNE` keeps at most `2 D (s + 2) ^ (2 D)` nodes.** -/
theorem length_prune_le : (prune Q s D N).length ≤ 2 * D * (s + 2) ^ (2 * D) := by
  set I := prunePositions Q s N D 0 [0]
  have hnodup : (((N.zip (List.range N.length)).filter fun p => decide (p.2 ∈ I)).map
      Prod.snd).Nodup :=
    List.Nodup.sublist (List.filter_sublist.map _)
      (by simpa [List.map_snd_zip] using List.nodup_range)
  have hsub : (((N.zip (List.range N.length)).filter fun p => decide (p.2 ∈ I)).map
      Prod.snd) ⊆ I := fun i hi => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hi
    simpa using (List.mem_filter.1 hp).2
  rw [prune, List.length_map]
  simpa using (hnodup.length_le_of_subset hsub).trans (length_prunePositions_le D 0 [0])

variable {C : ℕ → α → Prop} {K : ℕ → Set κ} {h : ℕ}

/-- The end of the longest run of positions satisfying `P` from `h`, below `n`. -/
private theorem exists_run_end {P : ℕ → Prop} {h n : ℕ} (hP : P h) (hn : h < n) :
    ∃ r, h ≤ r ∧ r < n ∧ (∀ i, h ≤ i → i ≤ r → P i) ∧ (r + 1 < n → ¬ P (r + 1)) := by
  classical
  have hex : ∃ j, h ≤ j ∧ (n ≤ j + 1 ∨ ¬ P (j + 1)) := ⟨n, by omega, .inl (by omega)⟩
  obtain ⟨hhr, hstop⟩ := Nat.find_spec hex
  have hmin : ∀ j, h ≤ j → j < Nat.find hex → j + 1 < n ∧ P (j + 1) := fun j hj hjr => by
    have := Nat.find_min hex hjr
    push Not at this
    exact this hj
  refine ⟨Nat.find hex, hhr, ?_, fun i hi hir => ?_, fun _ => hstop.resolve_left (by omega)⟩
  · by_contra hrn
    have := hmin (n - 1) (by omega) (by omega)
    omega
  · induction i, hi using Nat.le_induction with
    | base => exact hP
    | succ i hhi _ => exact (hmin i hhi (by omega)).2

/-- The start of the longest run of positions satisfying `P` up to `r`. -/
private theorem exists_run_start {P : ℕ → Prop} {a r : ℕ} (ha : ∀ i, a ≤ i → i ≤ r → P i) :
    ∃ m ≤ a, (∀ i, m ≤ i → i ≤ r → P i) ∧ (0 < m → ¬ P (m - 1)) := by
  classical
  have hex : ∃ m, ∀ i, m ≤ i → i ≤ r → P i := ⟨a, ha⟩
  refine ⟨Nat.find hex, Nat.find_min' hex ha, Nat.find_spec hex, fun hm hP => ?_⟩
  refine Nat.find_min hex (Nat.sub_lt hm one_pos) fun i hi hir => ?_
  exact (Nat.eq_or_lt_of_le hi).elim (· ▸ hP) fun _ => Nat.find_spec hex i (by omega) hir

/-- **`PRUNE` collects the last position of the level in `L`** (the source's Claim 3), from any
start position `l ≤ h` at depth `d` whose run of nodes in `C (2 d)` reaches `h`. -/
private theorem mem_prunePositions (hh : h < N.length)
    (hnest : ∀ j, ∀ y ∈ N, C (j + 1) y → C j y)
    (hleft : ∀ i (hi : i < N.length), i ≤ h ↔ ∃ d < D, C (2 * d) N[i] ∧ ¬ C (2 * d + 1) N[i])
    (hQ : ∀ j < 2 * D, ∀ y ∈ N, C j y ↔ ∀ w ∈ Q j y, w ∈ K j)
    (hc : ∀ j < 2 * D, ∀ T : Finset κ, (∀ w ∈ T, w ∈ K j) → T.card ≤ s) :
    ∀ n d (starts : List ℕ) (l : ℕ), d + n = D → l ∈ starts → l ≤ h →
      (∀ i (hi : i < N.length), l ≤ i → i ≤ h → C (2 * d) N[i]) →
      h ∈ prunePositions Q s N n d starts := by
  have hmono : ∀ y ∈ N, ∀ j j', j ≤ j' → C j' y → C j y := fun y hy _ _ hjj' =>
    antitone_nat_of_succ_le (f := fun j => C j y) (fun j => hnest j y hy) hjj'
  intro n d starts l hd hl hlh hrun
  induction n generalizing d starts l with
  | zero =>
    obtain ⟨d', hd', -, hout⟩ := (hleft h hh).1 le_rfl
    exact absurd (hmono _ (List.getElem_mem hh) _ _ (by omega) (hrun h hh hlh le_rfl)) hout
  | succ n ih =>
    have hdD : d < D := by omega
    /- The longest run of nodes in `C (2 d)` from `l` ends at some `r ≥ h`. -/
    obtain ⟨r, hhr, hrN, hrun', hnext⟩ := exists_run_end
      (P := fun i => ∀ hi : i < N.length, C (2 * d) N[i]) (fun hi => hrun h hi hlh le_rfl) hh
    have hrunr (i : ℕ) (hi : i < N.length) (hli : l ≤ i) (hir : i ≤ r) : C (2 * d) N[i] :=
      (le_or_gt i h).elim (hrun i hi hli) fun hhi => hrun' i hhi.le hir hi
    have hr : r ∈ starts.flatMap (searchRightFrom (Q (2 * d)) s N) :=
      List.mem_flatMap.2 ⟨l, hl, mem_searchRightFrom (hQ _ (by omega)) (hc _ (by omega))
        (hlh.trans hhr) hrN hrunr fun hr' hC => hnext hr' fun _ => hC⟩
    /- The nodes after `h` up to `r` are not in `L`, so they are in `C (2 d + 1)`. -/
    have hodd (i : ℕ) (hi : i < N.length) (hhi : h < i) (hir : i ≤ r) : C (2 * d + 1) N[i] := by
      by_contra hout
      exact absurd ((hleft i hi).2 ⟨d, hdD, hrunr i hi (by omega) hir, hout⟩) (by omega)
    obtain ⟨m, hmh, hrunm, hprev⟩ := exists_run_start
      (P := fun i => ∀ hi : i < N.length, C (2 * d + 1) N[i]) (a := h + 1) (r := r)
      fun i hhi hir hi => hodd i hi (by omega) hir
    have hmem_left : m ≤ r → m ∈ (starts.flatMap (searchRightFrom (Q (2 * d)) s N)).flatMap
        (searchLeftFrom (Q (2 * d + 1)) s N) := fun hmr =>
      List.mem_flatMap.2 ⟨r, hr, mem_searchLeftFrom (hQ _ (by omega)) (hc _ (by omega)) hmr hrN
        (fun i hi hmi hir => hrunm i hmi hir hi)
        fun hm hC => hprev hm fun _ => hC⟩
    simp only [prunePositions, List.mem_append, List.mem_map]
    by_cases hCh : C (2 * d + 1) N[h]
    · /- The run of nodes in `C (2 d + 1)` reaches back to `m ≤ h`; from `m` to `h` the nodes are
      in `L`, so in `C (2 d + 2)`. -/
      have hmh' : m ≤ h := by
        by_contra hmh'
        have hm1 : m - 1 = h := by omega
        exact hprev (by omega) (hm1 ▸ fun _ => hCh)
      refine .inr (ih (d + 1) _ m (by omega) (hmem_left (hmh'.trans hhr)) hmh'
        fun i hi hmi hih => ?_)
      obtain ⟨d', hd', hin, hout⟩ := (hleft i hi).1 hih
      have hodd' := hrunm i hmi (hih.trans hhr) hi
      rcases le_or_gt d' d with hd'd | hdd'
      · exact absurd (hmono _ (List.getElem_mem hi) _ _ (by omega) hodd') hout
      · exact hmono _ (List.getElem_mem hi) _ _ (by omega) hin
    · /- The node at `h` is not in `C (2 d + 1)`, so the run starts at `m = h + 1`. -/
      have hm : m = h + 1 := le_antisymm hmh
        (Nat.succ_le_of_lt (lt_of_not_ge fun hmh' => hCh (hrunm h hmh' hhr hh)))
      exact (Nat.eq_or_lt_of_le hhr).elim (fun h => .inl (.inl (h ▸ hr))) fun _ =>
        .inl (.inr ⟨m, hmem_left (by omega), by omega⟩)

/-- **`PRUNE` keeps the last node of the level in `L`** (the source's Claim 3). Let the sets
`C j` decrease along `N`, and let `L` be `⋃ d < D, C (2 d) \ C (2 d + 1)` on `N`, whose members in
`N` are exactly the nodes at positions `i ≤ h`. If, for each `j < 2 D`, the nodes of `N` in `C j`
are those with all their queries `Q j` in a set `K j` with at most `s` members, then `PRUNE` keeps
the node at position `h`. -/
theorem getElem_mem_prune (hh : h < N.length)
    (hnest : ∀ j, ∀ y ∈ N, C (j + 1) y → C j y)
    (hleft : ∀ i (hi : i < N.length), i ≤ h ↔ ∃ d < D, C (2 * d) N[i] ∧ ¬ C (2 * d + 1) N[i])
    (hQ : ∀ j < 2 * D, ∀ y ∈ N, C j y ↔ ∀ w ∈ Q j y, w ∈ K j)
    (hc : ∀ j < 2 * D, ∀ T : Finset κ, (∀ w ∈ T, w ∈ K j) → T.card ≤ s) :
    N[h] ∈ prune Q s D N := by
  refine getElem_mem_prune_of_mem hh
    (mem_prunePositions hh hnest hleft hQ hc D 0 [0] 0 (by omega) (by simp) (by omega) ?_)
  intro i hi _ hih
  obtain ⟨d, -, hin, -⟩ := (hleft i hi).1 hih
  exact antitone_nat_of_succ_le (f := fun j => C j N[i])
    (fun j => hnest j _ (List.getElem_mem hi)) (Nat.zero_le _) (by simpa using hin)

end Prune

/-! ### Polynomial time -/

open Turing.MultiTapeTM ComputableInPolyTime

section PolyTime

variable {γ α κ : Type} {encIn : γ ↪ List Bool} {encA : α ↪ List Bool} {encK : κ ↪ List Bool}
  [DecidableEq κ]

/-- The test of `SEARCH-RIGHT` is polynomial-time. -/
theorem computableInPolyTime_hasNewQuery {Q : γ → α → List κ} {s : γ → ℕ}
    {pre : γ → List α} {z : γ → α}
    (hQ : ComputableInPolyTime (fun p : γ × α => Q p.1 p.2) (encPair encIn encA) (encList encK))
    (hs : ComputableInPolyTime s encIn encUnary)
    (hpre : ComputableInPolyTime pre encIn (encList encA))
    (hz : ComputableInPolyTime z encIn encA) :
    ComputableInPolyTime (fun x => hasNewQuery (Q x) (s x) (pre x) (z x)) encIn encBool := by
  fun_prop [hasNewQuery]

/-- **`SEARCH-RIGHT` is polynomial-time**, for polynomial-time queries, bound and level. -/
theorem computableInPolyTime_searchRight {Q : γ → α → List κ} {s : γ → ℕ} {l : γ → List α}
    (hQ : ComputableInPolyTime (fun p : γ × α => Q p.1 p.2) (encPair encIn encA) (encList encK))
    (hs : ComputableInPolyTime s encIn encUnary)
    (hl : ComputableInPolyTime l encIn (encList encA)) :
    ComputableInPolyTime (fun x => searchRight (Q x) (s x) (l x)) encIn (encList encA) := by
  have htest : ComputableInPolyTime (fun p : γ × ((α × α) × ℕ) =>
      hasNewQuery (Q p.1) (s p.1) ((l p.1).take (p.2.2 + 1)) p.2.1.2)
      (encPair encIn (encPair (encPair encA encA) encUnary)) encBool :=
    computableInPolyTime_hasNewQuery
      (encIn := encPair encIn (encPair (encPair encA encA) encUnary)) (encA := encA)
      (Q := fun p : γ × ((α × α) × ℕ) => Q p.1) (s := fun p => s p.1)
      (pre := fun p => (l p.1).take (p.2.2 + 1)) (z := fun p => p.2.1.2)
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  fun_prop [searchRight]

omit [DecidableEq κ] in
/-- The queries at a position are polynomial-time. -/
theorem computableInPolyTime_queriesAt {Q : γ → α → List κ} {N : γ → List α}
    (hQ : ComputableInPolyTime (fun p : γ × α => Q p.1 p.2) (encPair encIn encA) (encList encK))
    (hN : ComputableInPolyTime N encIn (encList encA)) :
    ComputableInPolyTime (fun p : γ × ℕ => queriesAt (Q p.1) (N p.1) p.2)
      (encPair encIn encUnary) (encList encK) := by
  fun_prop [queriesAt]

/-- `SEARCH-RIGHT` from a computed position is polynomial-time. -/
theorem computableInPolyTime_searchRightFrom {Q : γ → α → List κ} {s : γ → ℕ} {N : γ → List α}
    {l : γ → ℕ}
    (hQ : ComputableInPolyTime (fun p : γ × α => Q p.1 p.2) (encPair encIn encA) (encList encK))
    (hs : ComputableInPolyTime s encIn encUnary) (hN : ComputableInPolyTime N encIn (encList encA))
    (hl : ComputableInPolyTime l encIn encUnary) :
    ComputableInPolyTime (fun x => searchRightFrom (Q x) (s x) (N x) (l x)) encIn
      (encList encUnary) :=
  computableInPolyTime_searchRight (encA := encUnary)
    (Q := fun x => queriesAt (Q x) (N x)) (computableInPolyTime_queriesAt hQ hN) hs (by fun_prop)

/-- `SEARCH-LEFT` from a computed position is polynomial-time. -/
theorem computableInPolyTime_searchLeftFrom {Q : γ → α → List κ} {s : γ → ℕ} {N : γ → List α}
    {r : γ → ℕ}
    (hQ : ComputableInPolyTime (fun p : γ × α => Q p.1 p.2) (encPair encIn encA) (encList encK))
    (hs : ComputableInPolyTime s encIn encUnary) (hN : ComputableInPolyTime N encIn (encList encA))
    (hr : ComputableInPolyTime r encIn encUnary) :
    ComputableInPolyTime (fun x => searchLeftFrom (Q x) (s x) (N x) (r x)) encIn
      (encList encUnary) :=
  computableInPolyTime_searchRight (encA := encUnary)
    (Q := fun x => queriesAt (Q x) (N x)) (computableInPolyTime_queriesAt hQ hN) hs (by fun_prop)

/-- `PRUNE` on positions with a fixed number `n` of depths from a fixed depth `d` is
polynomial-time, uniformly in the start positions. -/
theorem computableInPolyTime_prunePositions {Q : γ → ℕ → α → List κ} {s : γ → ℕ}
    {N : γ → List α}
    (hQ : ∀ j, ComputableInPolyTime (fun p : γ × α => Q p.1 j p.2) (encPair encIn encA)
      (encList encK))
    (hs : ComputableInPolyTime s encIn encUnary) (hN : ComputableInPolyTime N encIn (encList encA))
    (n d : ℕ) :
    ComputableInPolyTime (fun p : γ × List ℕ => prunePositions (Q p.1) (s p.1) (N p.1) n d p.2)
      (encPair encIn (encList encUnary)) (encList encUnary) := by
  induction n generalizing d with
  | zero => exact const _
  | succ n ih =>
    have hright : ComputableInPolyTime
        (fun p : γ × List ℕ => p.2.flatMap (searchRightFrom (Q p.1 (2 * d)) (s p.1) (N p.1)))
        (encPair encIn (encList encUnary)) (encList encUnary) :=
      flatMapWithInput (snd _ _) (computableInPolyTime_searchRightFrom
        (encIn := encPair (encPair encIn (encList encUnary)) encUnary)
        (Q := fun q => Q q.1.1 (2 * d)) (s := fun q => s q.1.1) (N := fun q => N q.1.1)
        (l := fun q => q.2)
        ((hQ (2 * d)).comp ((((fst _ _).comp (fst _ _)).comp (fst _ encA)).prod (snd _ encA)))
        (by fun_prop) (by fun_prop) (snd _ _))
    have hleft : ComputableInPolyTime
        (fun p : γ × List ℕ => (p.2.flatMap (searchRightFrom (Q p.1 (2 * d)) (s p.1)
          (N p.1))).flatMap (searchLeftFrom (Q p.1 (2 * d + 1)) (s p.1) (N p.1)))
        (encPair encIn (encList encUnary)) (encList encUnary) :=
      flatMapWithInput hright (computableInPolyTime_searchLeftFrom
        (encIn := encPair (encPair encIn (encList encUnary)) encUnary)
        (Q := fun q => Q q.1.1 (2 * d + 1)) (s := fun q => s q.1.1) (N := fun q => N q.1.1)
        (r := fun q => q.2)
        ((hQ (2 * d + 1)).comp ((((fst _ _).comp (fst _ _)).comp (fst _ encA)).prod
          (snd _ encA))) (by fun_prop) (by fun_prop) (snd _ _))
    have hrec := (ih (d + 1)).comp ((fst encIn (encList encUnary)).prod hleft)
    simp only [prunePositions]
    fun_prop

/-- **`PRUNE` with a fixed number `D` of depths is polynomial-time**, for polynomial-time
queries, bound and level. -/
theorem computableInPolyTime_prune {Q : γ → ℕ → α → List κ} {s : γ → ℕ} {N : γ → List α}
    (D : ℕ)
    (hQ : ∀ j, ComputableInPolyTime (fun p : γ × α => Q p.1 j p.2) (encPair encIn encA)
      (encList encK))
    (hs : ComputableInPolyTime s encIn encUnary)
    (hN : ComputableInPolyTime N encIn (encList encA)) :
    ComputableInPolyTime (fun x => prune (Q x) (s x) D (N x)) encIn (encList encA) := by
  have hpos : ComputableInPolyTime (fun x => prunePositions (Q x) (s x) (N x) D 0 [0]) encIn
      (encList encUnary) :=
    (computableInPolyTime_prunePositions hQ hs hN D 0).comp (id'.prod (const _))
  have hfilter := filterWithInput (list := fun x => (N x).zip (List.range (N x).length))
    (test := fun x p => decide (p.2 ∈ prunePositions (Q x) (s x) (N x) D 0 [0])) (by fun_prop)
    (decide_mem (hpos.comp (fst _ _)) ((snd encA encUnary).comp (snd _ _)))
  fun_prop [prune]

end PolyTime

end Cslib.Complexity.BTT
