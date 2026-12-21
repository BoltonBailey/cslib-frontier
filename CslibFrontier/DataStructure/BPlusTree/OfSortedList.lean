/-
Copyright (c) 2026 Jesse Alama. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse Alama
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.BPlusTree.Height
public import CslibFrontier.DataStructure.BPlusTree.Insert
public import CslibFrontier.DataStructure.BPlusTree.Lookup
public import CslibFrontier.DataStructure.MultiWay.OfSortedList
import CslibFrontier.DataStructure.MultiWay.Basic

/-!
# Bulk loading of B+-trees

Bottom-up bulk loading of the B+-trees of `Cslib.DataStructure.BPlusTree`: a tree is built from a
list of entries in one pass, level by level from the bottom.

The bottom level cuts the entries into leaves of `t - 1` to `2 * t - 1` entries. `chunkSizes`
chooses the sizes with one look ahead: a leaf of `2 * t - 1` entries unless that would leave
fewer than `t - 1` for the rest, then one of `t - 1`. At most `2 * t - 1` entries, the empty list
included, form a single root leaf. Each leaf after the first is introduced by a separator, which
is a copy of its first key: no entry moves up between leaves.

A level above the leaves is a first tree followed by `(separator, tree)` branches, all of its
trees of one height. A round cuts the branches of a level into groups of `t - 1` to `2 * t - 1`
branches with one branch between consecutive groups: each group becomes a node one level taller,
and the separator of each branch between groups moves up, its child becoming the first child of
the next node. This instantiates the shared `Cslib.DataStructure.MultiWay` bulk-loading engine
with group sizes `Cslib.DataStructure.MultiWay.groupSizes`. `packM` cuts a level by a list
of sizes, and `buildM` runs rounds until at most `2 * t - 1` branches are left, which become the
root. Below `2` the loader uses minimum degree `2`.

Each operation is defined once over an arbitrary monad `m`, with a node-visit action
`visit : m Unit` that fires once per node built, the leaves included; no comparator is needed,
since the input order is kept. The pure operation is the `Id` instantiation with
`visit := pure ()`. All recursion is structural, on a fuel argument or on a list of sizes, so the
definitions are `@[expose]`d and `decide` evaluates bulk loading on concrete inputs; when the fuel
or the sizes run out, what remains becomes a single leaf or node, which keeps the entries. Costs
are not stated here.

## Main definitions

* `chunkSizes`: the sizes of the leaves.
* `leafBranchesM`, `leafLevelM`: the leaves after the first with their separators, and the bottom
  level.
* `packM`, `buildM`: one round, and all rounds.
* `ofSortedListM`, `ofSortedList`: bulk loading, polymorphic and pure.

## Main results

* `map_ofSortedListM`: a monad morphism commutes with bulk loading.
* `toList_ofSortedList`: bulk loading keeps the entries in order, for every list and every `t`.
* `height_ofSortedList_le`: for `2 ≤ t`, the height is at most `Nat.log t l.length + 1`, for
  every list.
* `isWF_ofSortedList`: on a sorted list and for `2 ≤ t`, the result is well-formed.
* `lookup_ofSortedList`: on a sorted list, lookup is `List.lookup`.

## References

* [R. Bayer and E. McCreight, *Organization and Maintenance of Large Ordered
  Indexes*][BayerMcCreight1972]
* [D. Comer, *The Ubiquitous B-Tree*][Comer1979]
* [T. H. Cormen, C. E. Leiserson, R. L. Rivest and C. Stein, *Introduction to Algorithms*,
  Chapter 18][CLRS2009]

The statements here are not taken from a source.
-/

public section

universe w

namespace Cslib.DataStructure

namespace BPlusTree

/-- The sizes of the leaves when `n` entries are cut into leaves of `t - 1` to `2 * t - 1`
entries, with recursion bounded by `fuel`. A leaf has `2 * t - 1` entries unless that would leave
fewer than `t - 1`, then `t - 1`; at most `2 * t - 1` entries form the last leaf. Out of fuel, the
remaining entries form one leaf. The sizes are in bounds for `2 ≤ t`; below that a size can be
`0`. -/
@[expose] def chunkSizes (t : ℕ) : ℕ → ℕ → List ℕ
  | 0, n => [n]
  | fuel + 1, n =>
    if n ≤ 2 * t - 1 then [n]
    else
      let s := if n < 3 * t - 2 then t - 1 else 2 * t - 1
      s :: chunkSizes t fuel (n - s)

section Polymorphic

variable {α β : Type} {m : Type → Type w} [Monad m]

/-- Cut entries into leaves by a list of sizes, each leaf under a copy of its first key as its
separator. When the sizes run out, the remaining entries form one leaf. A size of `0` gives an
empty leaf under the first remaining key. `visit` fires once per leaf built. -/
@[expose] def leafBranchesM (visit : m Unit) : List ℕ → List (α × β) → m (List (Branch α β))
  | _, [] => pure []
  | [], p :: l => do visit; pure [(p.1, .leaf (p :: l))]
  | s :: ss, p :: l => do
    visit
    let bs ← leafBranchesM visit ss ((p :: l).drop s)
    pure ((p.1, .leaf ((p :: l).take s)) :: bs)

/-- No entries give no leaves. -/
@[simp] theorem leafBranchesM_nil (visit : m Unit) (ss : List ℕ) :
    leafBranchesM visit ss ([] : List (α × β)) = pure [] := by
  -- `leafBranchesM` matches on the sizes as well, so each case unfolds by `rfl`
  cases ss <;> rfl

/-- The bottom level: the first leaf, of the first size, and the later leaves with their
separators. With no sizes, all entries form one leaf. `visit` fires once per leaf built. -/
@[expose] def leafLevelM (visit : m Unit) :
    List ℕ → List (α × β) → m (BPlusTree α β × List (Branch α β))
  | [], l => do visit; pure (.leaf l, [])
  | s :: ss, l => do
    visit
    let bs ← leafBranchesM visit ss (l.drop s)
    pure (.leaf (l.take s), bs)

/-- Cut a level by a list of group sizes: the node over the first group, and the next level's
branches, each a separator moved up with the node over the following group. The last group takes
the remaining branches. `visit` fires once per node built. -/
@[expose] def packM (visit : m Unit) (first : BPlusTree α β) (rest : List (Branch α β))
    (ss : List ℕ) : m (BPlusTree α β × List (Branch α β)) :=
  MultiWay.packLevelM .node Branch.child (fun e c => (e.1, c)) visit first rest ss

/-- With no sizes left, the whole level is one node. -/
@[simp] theorem packM_nil (visit : m Unit) (first : BPlusTree α β) (rest : List (Branch α β)) :
    packM visit first rest [] = (do visit; pure (.node first rest, [])) := rfl

/-- A group of `s` branches becomes a node, and the separator of the branch after it moves up
over the rest. -/
theorem packM_cons (visit : m Unit) (first : BPlusTree α β) (rest : List (Branch α β))
    (s : ℕ) (ss : List ℕ) :
    packM visit first rest (s :: ss) =
      (match rest.drop s with
      | [] => do visit; pure (.node first rest, [])
      | (k, c) :: rest' => do
        visit
        let p ← packM visit c rest' ss
        pure (.node first (rest.take s), (k, p.1) :: p.2)) := by
  simp only [packM, MultiWay.packLevelM]
  rcases rest.drop s with _ | ⟨⟨_, _⟩, _⟩ <;> rfl

/-- Rounds of bulk loading at minimum degree `t`, at most `fuel` of them: a level with no
branches is its first tree, a level with at most `2 * t - 1` branches becomes the root, and a
longer one is cut by `Cslib.DataStructure.MultiWay.groupSizes` into the next level. Out of fuel,
the level becomes one node. -/
@[expose] def buildM (t : ℕ) (visit : m Unit) (fuel : ℕ) (first : BPlusTree α β)
    (rest : List (Branch α β)) : m (BPlusTree α β) :=
  MultiWay.buildLevelM .node Branch.child (fun e c => (e.1, c)) t visit fuel first rest

/-- A level with no branches is its first tree. -/
@[simp] theorem buildM_nil (t : ℕ) (visit : m Unit) (fuel : ℕ) (first : BPlusTree α β) :
    buildM t visit fuel first [] = pure first := by
  cases fuel <;> rfl

/-- A round of bulk loading on a level with branches. -/
theorem buildM_cons (t : ℕ) (visit : m Unit) (fuel : ℕ) (first : BPlusTree α β)
    (e : Branch α β) (es : List (Branch α β)) :
    buildM t visit fuel first (e :: es) =
      (if (e :: es).length ≤ 2 * t - 1 then do visit; pure (.node first (e :: es))
      else
        match fuel with
        | 0 => do visit; pure (.node first (e :: es))
        | fuel + 1 => do
          let p ← packM visit first (e :: es)
            (MultiWay.groupSizes t (e :: es).length (e :: es).length)
          buildM t visit fuel p.1 p.2) := by
  cases fuel <;> rfl

/-- Bulk loading at minimum degree `t`, or `2` when `t` is below `2`: the bottom level cut by
`chunkSizes`, then the rounds of `buildM`, with fuel the number of branches of the bottom
level. -/
@[expose] def ofSortedListM (t : ℕ) (visit : m Unit) (l : List (α × β)) : m (BPlusTree α β) := do
  let p ← leafLevelM visit (chunkSizes (max t 2) l.length l.length) l
  buildM (max t 2) visit p.2.length p.1 p.2

/-- Bulk loading cuts the bottom level and runs the rounds of `buildM`, at minimum degree
`max t 2`. -/
theorem ofSortedListM_def (t : ℕ) (visit : m Unit) (l : List (α × β)) :
    ofSortedListM t visit l = (do
      let p ← leafLevelM visit (chunkSizes (max t 2) l.length l.length) l
      buildM (max t 2) visit p.2.length p.1 p.2) := (rfl)

end Polymorphic

section Transfer

open Cslib (IsMonadHom)

variable {α β : Type} {m n : Type → Type*} [Monad m] [Monad n]
  {f : {γ : Type} → m γ → n γ}

/-- A monad morphism commutes with cutting entries into leaves. -/
private theorem map_leafBranchesM (hf : IsMonadHom m n f) (visit : m Unit) (ss : List ℕ)
    (l : List (α × β)) : f (leafBranchesM visit ss l) = leafBranchesM (f visit) ss l := by
  induction ss generalizing l with
  | nil => cases l <;> simp [leafBranchesM, hf.map_bind, hf.map_pure]
  | cons s ss ih => cases l <;> simp [leafBranchesM, hf.map_bind, hf.map_pure, ih]

/-- A monad morphism commutes with cutting the bottom level. -/
private theorem map_leafLevelM (hf : IsMonadHom m n f) (visit : m Unit) (ss : List ℕ)
    (l : List (α × β)) : f (leafLevelM visit ss l) = leafLevelM (f visit) ss l := by
  cases ss <;> simp [leafLevelM, hf.map_bind, hf.map_pure, map_leafBranchesM hf]

/-- A monad morphism commutes with bulk loading. -/
theorem map_ofSortedListM (hf : IsMonadHom m n f) (t : ℕ) (visit : m Unit)
    (l : List (α × β)) :
    f (ofSortedListM t visit l) = ofSortedListM t (f visit) l := by
  simp only [ofSortedListM, buildM, hf.map_bind, map_leafLevelM hf, hf.map_buildLevelM]

end Transfer

section Pure

variable {α β : Type} {t : ℕ}

/-- Pure bulk loading. -/
@[expose] def ofSortedList (t : ℕ) (l : List (α × β)) : BPlusTree α β :=
  Id.run (ofSortedListM t (pure ()) l)

/-- `ofSortedList` is the `Id` instantiation of `ofSortedListM`. -/
theorem ofSortedList_def (l : List (α × β)) :
    ofSortedList t l = Id.run (ofSortedListM t (pure ()) l) := (rfl)

/-! ### Pure forms of the steps -/

/-- Pure cutting of entries into leaves. -/
private def leafBranches (ss : List ℕ) (l : List (α × β)) : List (Branch α β) :=
  Id.run (leafBranchesM (pure ()) ss l)

/-- Pure cutting of the bottom level. -/
private def leafLevel (ss : List ℕ) (l : List (α × β)) : BPlusTree α β × List (Branch α β) :=
  Id.run (leafLevelM (pure ()) ss l)

private theorem leafBranches_nil (ss : List ℕ) :
    leafBranches ss ([] : List (α × β)) = [] := by
  simp [leafBranches]

private theorem leafBranches_cons_cons (s : ℕ) (ss : List ℕ) (p : α × β) (l : List (α × β)) :
    leafBranches (s :: ss) (p :: l) =
      (p.1, .leaf ((p :: l).take s)) :: leafBranches ss ((p :: l).drop s) := rfl

private theorem leafLevel_cons (s : ℕ) (ss : List ℕ) (l : List (α × β)) :
    leafLevel (s :: ss) l = (.leaf (l.take s), leafBranches ss (l.drop s)) := rfl

private theorem ofSortedList_eq_buildLevel (l : List (α × β)) :
    ofSortedList t l =
      MultiWay.buildLevel .node Branch.child (fun e c => (e.1, c)) (max t 2)
        (leafLevel (chunkSizes (max t 2) l.length l.length) l).2.length
        (leafLevel (chunkSizes (max t 2) l.length l.length) l).1
        (leafLevel (chunkSizes (max t 2) l.length l.length) l).2 := rfl

/-! ### Entries -/

private theorem toList_leafBranches (ss : List ℕ) (l : List (α × β)) :
    ((leafBranches ss l).flatMap fun e => e.child.toList) = l := by
  induction ss generalizing l with
  | nil => cases l <;> simp [leafBranches, leafBranchesM]
  | cons s ss ih =>
    rcases l with _ | ⟨p, l⟩
    · simp [leafBranches_nil]
    · simp only [leafBranches_cons_cons, List.flatMap_cons, ih, Branch.child_mk, toList_leaf,
        List.take_append_drop]

private theorem toList_leafLevel (ss : List ℕ) (l : List (α × β)) :
    (leafLevel ss l).1.toList ++ ((leafLevel ss l).2.flatMap fun e => e.child.toList) = l := by
  cases ss with
  | nil => simp [leafLevel, leafLevelM]
  | cons s ss => rw [leafLevel_cons, toList_leafBranches, toList_leaf, List.take_append_drop]

/-- Bulk loading keeps the entries in order, for every list and every `t`. -/
@[simp] theorem toList_ofSortedList (t : ℕ) (l : List (α × β)) :
    (ofSortedList t l).toList = l :=
  (MultiWay.toList_buildLevel BPlusTree.toList (fun _ : Branch α β => []) (fun _ _ => toList_node)
    (fun _ _ => rfl) (fun _ _ => rfl) ..).trans (toList_leafLevel ..)

/-- Bulk loading keeps the number of entries. -/
@[simp] theorem size_ofSortedList (t : ℕ) (l : List (α × β)) :
    (ofSortedList t l).size = l.length := by
  rw [← length_toList, toList_ofSortedList]

/-! ### Leaf sizes -/

private theorem chunkSizes_of_le {fuel n : ℕ} (h : n ≤ 2 * t - 1) :
    chunkSizes t fuel n = [n] := by
  cases fuel <;> simp only [chunkSizes, h, ↓reduceIte]

private theorem chunkSizes_succ_of_lt {fuel n : ℕ} (h : 2 * t - 1 < n) :
    chunkSizes t (fuel + 1) n =
      (if n < 3 * t - 2 then t - 1 else 2 * t - 1) ::
        chunkSizes t fuel (n - (if n < 3 * t - 2 then t - 1 else 2 * t - 1)) := by
  simp only [chunkSizes, Nat.not_le.2 h, ↓reduceIte]

/-- The leaf sizes add up to the number of entries. -/
private theorem sum_chunkSizes (t fuel n : ℕ) : (chunkSizes t fuel n).sum = n := by
  induction fuel generalizing n with
  | zero => simp [chunkSizes]
  | succ fuel ih =>
    rcases Nat.lt_or_ge (2 * t - 1) n with h | h
    · rw [chunkSizes_succ_of_lt h, List.sum_cons, ih]
      split_ifs <;> omega
    · simp [chunkSizes_of_le h]

/-- At a minimum degree of at least `2`, the leaves of at least `t - 1` entries all have `t - 1`
to `2 * t - 1` entries, given fuel at least the number of entries. -/
private theorem chunkSizes_bounds (ht : 2 ≤ t) {fuel n : ℕ} (hn : t - 1 ≤ n) (hf : n ≤ fuel) :
    ∀ s ∈ chunkSizes t fuel n, t - 1 ≤ s ∧ s ≤ 2 * t - 1 := by
  induction fuel generalizing n with
  | zero => omega
  | succ fuel ih =>
    rcases Nat.lt_or_ge (2 * t - 1) n with h | h
    · rw [chunkSizes_succ_of_lt h]
      exact List.forall_mem_cons.2 ⟨by split_ifs <;> omega,
        ih (by split_ifs <;> omega) (by split_ifs <;> omega)⟩
    · simp only [chunkSizes_of_le h, List.mem_singleton, forall_eq]; omega

/-- At most `2 * t - 1` entries are loaded into a single leaf. -/
private theorem ofSortedList_of_length_le {l : List (α × β)} (ht : 2 ≤ t)
    (h : l.length ≤ 2 * t - 1) : ofSortedList t l = .leaf l := by
  rw [ofSortedList_eq_buildLevel, Nat.max_eq_left ht, chunkSizes_of_le h, leafLevel_cons,
    List.drop_length, leafBranches_nil, List.take_length]
  exact MultiWay.buildLevel_nil ..

/-- Below `2` the loader uses minimum degree `2`. -/
private theorem ofSortedList_max (t : ℕ) (l : List (α × β)) :
    ofSortedList (max t 2) l = ofSortedList t l := by
  simp only [ofSortedList_def, ofSortedListM_def, Nat.max_assoc, Nat.max_self]

/-! ### Shape -/

/-- The separator of a branch is the first key of its child. -/
private def HeadKey (e : Branch α β) : Prop := ∃ v l, e.child.toList = (e.1, v) :: l

/-- The shape of a root at minimum degree `t`: the fields of `IsWF` that do not mention the
order. -/
private structure Shaped (t : ℕ) (tr : BPlusTree α β) : Prop where
  width_le : tr.width ≤ 2 * t - 1
  width_pos : (∀ entries, tr ≠ .leaf entries) → 1 ≤ tr.width
  occupied_of_mem_children : ∀ c ∈ tr.children, Occupied t c
  balanced : Balanced tr

/-- A tree of a level has the shape of a root at a minimum degree of at least `2`. -/
private theorem Good.shaped {h : ℕ} {c : BPlusTree α β} (ht : 2 ≤ t)
    (hf : Good t h c) : Shaped t c :=
  ⟨hf.occupied.width_le, fun _ => by have := hf.occupied.le_width; omega,
    fun _ => hf.occupied.of_mem_children, hf.balanced⟩

/-- At a minimum degree of at least `2`, leaves of `t - 1` to `2 * t - 1` entries whose sizes add
up to the number of entries are trees of the bottom level, each under its first key. -/
private theorem good_leafBranches (ht : 2 ≤ t) {ss : List ℕ} {l : List (α × β)}
    (hss : ∀ s ∈ ss, t - 1 ≤ s ∧ s ≤ 2 * t - 1) (hsum : ss.sum = l.length) :
    ∀ e ∈ leafBranches ss l, Good t 1 e.child ∧ HeadKey e := by
  induction ss generalizing l with
  | nil => rcases l with _ | ⟨_, _⟩ <;> simp [leafBranches_nil] at hsum ⊢
  | cons s ss ih =>
    rcases l with _ | ⟨p, l⟩
    · simp [leafBranches_nil]
    · obtain ⟨h₁, h₂⟩ := hss s List.mem_cons_self
      rw [List.sum_cons] at hsum
      refine List.forall_mem_cons.2 ⟨?_, ih (fun _ hs => hss _ (List.mem_cons_of_mem _ hs))
        (by rw [List.length_drop]; omega)⟩
      obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
      exact ⟨⟨.leaf, rfl, .leaf (by rw [List.length_take]; omega)
        (by rw [List.length_take]; omega)⟩, p.2, l.take s', by simp⟩

/-- At a minimum degree of at least `2`, more than `2 * t - 1` entries are cut into a bottom
level of occupied leaves, each leaf after the first under its first key. -/
private theorem good_leafLevel (ht : 2 ≤ t) {l : List (α × β)}
    (hlt : 2 * t - 1 < l.length) :
    Good t 1 (leafLevel (chunkSizes t l.length l.length) l).1 ∧
      ∀ e ∈ (leafLevel (chunkSizes t l.length l.length) l).2,
        Good t 1 e.child ∧ HeadKey e := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero ((Nat.zero_le _).trans_lt hlt).ne'
  rw [hn, chunkSizes_succ_of_lt (hn ▸ hlt), ← hn, leafLevel_cons]
  set s := if l.length < 3 * t - 2 then t - 1 else 2 * t - 1
  have hs : (t - 1 ≤ s ∧ s ≤ 2 * t - 1) ∧ t - 1 ≤ l.length - s := by
    dsimp only [s]
    split_ifs <;> omega
  have hlen : (l.take s).length = s := by
    rw [List.length_take]
    omega
  exact ⟨⟨.leaf, rfl, .leaf (by omega) (by omega)⟩,
    good_leafBranches (l := l.drop s) ht (chunkSizes_bounds (fuel := n) ht hs.2 (by omega))
      (by rw [sum_chunkSizes, List.length_drop])⟩

/-- Bulk loading builds a tree of root shape at a minimum degree of at least `2`, for every
list, instantiating `MultiWay.buildLevel_invariant` with the height-indexed invariant `Good t`. -/
private theorem shaped_ofSortedList (ht : 2 ≤ t) (l : List (α × β)) :
    Shaped t (ofSortedList t l) := by
  rcases Nat.lt_or_ge (2 * t - 1) l.length with hlt | hle
  · rw [ofSortedList_eq_buildLevel, Nat.max_eq_left ht]
    obtain ⟨hf, hr⟩ := good_leafLevel ht hlt
    exact MultiWay.buildLevel_invariant (P := Good t) (fun _ _ => rfl) good_node
      (fun hg => hg.shaped ht)
      (fun hne hle' hf' hr' =>
        ⟨hle', fun _ => List.length_pos_of_ne_nil hne,
          fun _ => MultiWay.forall_mem_children (child := Branch.child) hf'.occupied
            fun e he => (hr' e he).occupied,
          .node hf'.balanced (fun e he => (hr' e he).balanced)
            fun e he => (hr' e he).height_eq.trans hf'.height_eq.symm⟩)
      ht hf (fun e he => (hr e he).1) le_rfl
  · rw [ofSortedList_of_length_le ht hle]
    exact ⟨hle, fun hne => absurd rfl (hne l), by simp, .leaf⟩

/-- At a minimum degree of at least `2`, bulk loading meets the height bound of well-formed
trees, for every list: the shape does not depend on the keys. -/
theorem height_ofSortedList_le (ht : 2 ≤ t) (l : List (α × β)) :
    (ofSortedList t l).height ≤ Nat.log t l.length + 1 := by
  have hs := shaped_ofSortedList ht l
  simpa using hs.balanced.height_le_log ht hs.width_pos hs.occupied_of_mem_children

/-! ### Separators -/

variable [LinearOrder α]

/-- A node whose children are separated, each branch under the first key of its child, and whose
entries are sorted, is separated. -/
private theorem separated_node {first : BPlusTree α β} {rest : List (Branch α β)}
    (hf : Separated first) (hr : ∀ e ∈ rest, Separated e.child ∧ HeadKey e)
    (hs : (first.toList ++ rest.flatMap fun e => e.child.toList).IsSortedAssoc) :
    Separated (.node first rest) := by
  obtain ⟨-, hrs, hfr⟩ := List.isSortedAssoc_append_iff.1 hs
  refine .node hf (fun e he => (hr e he).1) (fun e he p hp => ?_) ?_ fun e he p hp => ?_
  · obtain ⟨v, l, hl⟩ := (hr e he).2
    have hc : ((e.1, v) :: l).IsSortedAssoc :=
      hl ▸ hrs.sublist (List.flatMap_def .. ▸ List.sublist_flatten_of_mem (List.mem_map_of_mem he))
    rcases List.mem_cons.1 (hl ▸ hp) with rfl | hp
    exacts [le_rfl, ((List.isSortedAssoc_cons_iff.1 hc).1 p hp).le]
  · have hp := (List.pairwise_flatten.1 (List.flatMap_def .. ▸ hrs.pairwise)).2
    refine (List.pairwise_map.1 hp).imp_of_mem fun {a b} _ hb hab p hp => ?_
    obtain ⟨v, _, hl⟩ := (hr b hb).2
    exact hab p hp (b.1, v) (hl ▸ List.mem_cons_self)
  · obtain ⟨v, _, hl⟩ := (hr e he).2
    exact hfr p hp (e.1, v) (List.mem_flatMap.2 ⟨e, he, hl ▸ List.mem_cons_self⟩)

/-- Cutting a level of separated trees with sorted entries, each branch under the first key of
its child, gives such a level. -/
private theorem separated_pack {first : BPlusTree α β} {rest : List (Branch α β)} (ss : List ℕ)
    (hf : Separated first) (hr : ∀ e ∈ rest, Separated e.child ∧ HeadKey e)
    (hs : (first.toList ++ rest.flatMap fun e => e.child.toList).IsSortedAssoc) :
    Separated (MultiWay.packLevel .node Branch.child (fun e c => (e.1, c)) first rest ss).1 ∧
      ∀ e ∈ (MultiWay.packLevel .node Branch.child (fun e c => (e.1, c)) first rest ss).2,
        Separated e.child ∧ HeadKey e := by
  induction ss generalizing first rest with
  | nil => exact ⟨separated_node hf hr hs, fun _ h => absurd h List.not_mem_nil⟩
  | cons s ss ih =>
    rcases hd : rest.drop s with _ | ⟨⟨k, c⟩, rest'⟩
    · exact MultiWay.packLevel_cons_of_drop_eq_nil ss hd ▸
        ⟨separated_node hf hr hs, fun _ h => absurd h List.not_mem_nil⟩
    · have hmem : ∀ e ∈ (k, c) :: rest', e ∈ rest := fun _ he => List.mem_of_mem_drop (hd ▸ he)
      rw [← List.take_append_drop s rest, hd, List.flatMap_append, List.flatMap_cons,
        Branch.child_mk, ← List.append_assoc] at hs
      obtain ⟨hs₁, hs₂, -⟩ := List.isSortedAssoc_append_iff.1 hs
      obtain ⟨hf', hr'⟩ := ih (hr _ (hmem _ List.mem_cons_self)).1
        (fun e he => hr e (hmem e (List.mem_cons_of_mem _ he))) hs₂
      rw [MultiWay.packLevel_cons_of_drop_eq_cons ss hd]
      refine ⟨separated_node hf (fun e he => hr e (List.mem_of_mem_take he)) hs₁,
        List.forall_mem_cons.2 ⟨⟨hf', ?_⟩, hr'⟩⟩
      obtain ⟨v, l, hl⟩ := (hr (k, c) (hmem _ List.mem_cons_self)).2
      obtain ⟨rs', hrs'⟩ := MultiWay.exists_packLevel_fst (mkNode := .node)
        (child := Branch.child) (withChild := fun e c => (e.1, c)) c rest' ss
      exact ⟨v, l ++ rs'.flatMap fun e => e.child.toList,
        by rw [Branch.child_mk, hrs', toList_node, hl]; rfl⟩

/-- A tree of the bottom level is a leaf, hence separated. -/
private theorem Good.separated {c : BPlusTree α β} (h : Good t 1 c) : Separated c :=
  let ⟨_, h⟩ := height_eq_one_iff.1 h.height_eq
  h ▸ .leaf

/-- Bulk loading a sorted list builds a well-formed tree at a minimum degree of at least `2`. -/
theorem isWF_ofSortedList {l : List (α × β)} (ht : 2 ≤ t) (h : l.IsSortedAssoc) :
    IsWF t (ofSortedList t l) :=
  have hs := shaped_ofSortedList ht l
  ⟨ht, hs.width_le, hs.width_pos, hs.occupied_of_mem_children, hs.balanced, by
    rcases Nat.lt_or_ge (2 * t - 1) l.length with hlt | hle
    · rw [ofSortedList_eq_buildLevel, Nat.max_eq_left ht]
      obtain ⟨hf, hr⟩ := good_leafLevel ht hlt
      exact MultiWay.buildLevel_ind
        (P := fun _ fst rs => Separated fst ∧ (∀ e ∈ rs, Separated e.child ∧ HeadKey e) ∧
          (fst.toList ++ rs.flatMap fun e => e.child.toList).IsSortedAssoc)
        (fun _ _ hp => hp.1) (fun _ _ _ _ _ hp => separated_node hp.1 hp.2.1 hp.2.2)
        (fun _ fst rs _ hp =>
          let ⟨hf', hr'⟩ := separated_pack _ hp.1 hp.2.1 hp.2.2
          ⟨hf', hr', (MultiWay.toList_packLevel (withChild := fun e c => (e.1, c))
            BPlusTree.toList (fun _ : Branch α β => []) (fun _ _ => toList_node)
            (fun _ _ => rfl) (fun _ _ => rfl) fst rs _).symm ▸ hp.2.2⟩)
        _ _ _ ⟨hf.separated, fun e he => ⟨(hr e he).1.separated, (hr e he).2⟩,
          by rwa [toList_leafLevel]⟩
    · exact ofSortedList_of_length_le ht hle ▸ .leaf, by rwa [toList_ofSortedList]⟩

/-- Lookup in a bulk-loaded sorted list is lookup in the list, for every `t`. -/
@[simp] theorem lookup_ofSortedList {l : List (α × β)} (h : l.IsSortedAssoc) (k : α) :
    lookup k (ofSortedList t l) = l.lookup k := by
  rw [← ofSortedList_max, lookup_eq (isWF_ofSortedList (le_max_right _ _) h), toList_ofSortedList]

end Pure

end BPlusTree

end Cslib.DataStructure
