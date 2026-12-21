/-
Copyright (c) 2026 Jesse Alama. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse Alama
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.BTree.Height
public import CslibFrontier.DataStructure.BTree.Insert
public import CslibFrontier.DataStructure.MultiWay.OfSortedList
import Mathlib.Data.Finset.Sort

/-!
# Bulk loading of classic B-trees

Bottom-up bulk loading of the B-trees of [BayerMcCreight1972]: a tree is built from a list of
entries in one pass, level by level from the bottom. The shape invariants are those of
[CLRS2009], Chapter 18.

A level is a first tree followed by `(key, value, tree)` triples, all of its trees of one height;
the bottom level is the empty leaf and one triple per entry, each with an empty child. A round
cuts the triples of a level into groups of `t - 1` to `2 * t - 1` triples with one triple between
consecutive groups: each group becomes a node one level taller, and each triple between groups
moves up, its child becoming the first child of the next node. `MultiWay.groupSizes` chooses the
sizes of all groups but the last, with one look ahead: a group of `2 * t - 1` unless that would
leave fewer than `t - 1` triples for the rest, then one of `t - 1`. `packM` cuts a level by a list
of sizes, and `buildM` runs rounds until at most `2 * t - 1` triples are left, which become the
root (instantiating the shared `Cslib.DataStructure.MultiWay` bulk-loading engine). Below `2` the
loader uses minimum degree `2`, so that every node built holds a key.

Each operation is defined once over an arbitrary monad `m`, with a node-visit action
`visit : m Unit` that fires once per node built; no comparator is needed, since the input order
is kept. The pure operations are the `Id` instantiations with `visit := pure ()`. All recursion is
structural, on a fuel argument or on the list of sizes, so the definitions are `@[expose]`d and
`decide` evaluates bulk loading on concrete inputs; when the fuel runs out, the remaining level
becomes a single node, which keeps the entries. Costs are not stated here.

## Main definitions

* `packM`, `buildM`, `ofSortedListM`, `ofSortedList`: one round, all rounds, and bulk loading.

## Main results

* `Cslib.IsMonadHom.map_ofSortedListM`: a monad morphism commutes with bulk loading.
* `toList_ofSortedList`: bulk loading keeps the entries in order, for every list and every `t`.
* `height_ofSortedList_le`: for `2 ≤ t`, the height bound of `IsWF.height_le_log`, for every
  list.
* `isWF_ofSortedList`: on a sorted list, the result is well-formed.
* `exists_isWF_toList_map_snd_eq`: over an infinite key type, every list of values is the value
  list of a well-formed tree of that many entries with distinct keys.
* `lookup_ofSortedList`: on a sorted list, lookup is `List.lookup`.

## References

* [R. Bayer and E. McCreight, *Organization and Maintenance of Large Ordered
  Indexes*][BayerMcCreight1972]
* [T. H. Cormen, C. E. Leiserson, R. L. Rivest and C. Stein, *Introduction to Algorithms*,
  Chapter 18][CLRS2009]

Ported from `cslib-community/EpsilonEridani` at commit `1966ab476`:
[EpsilonEridani/Algorithms/Lean/BTree/OfSortedList.lean](https://github.com/cslib-community/EpsilonEridani/blob/1966ab476f5db00425c83e19857fd38ba01143c4/EpsilonEridani/Algorithms/Lean/BTree/OfSortedList.lean).
-/

public section

universe w

namespace Cslib.DataStructure.BTree

section Polymorphic

variable {α β : Type} {m : Type → Type w} [Monad m]

/-- Cut a level by a list of group sizes: the node over the first group, and the next level's
triples, each a key moved up with the node over the following group. The last group takes the
remaining triples. `visit` fires once per node built. -/
@[expose] def packM (visit : m Unit) (first : BTree α β) (rest : List (Triple α β))
    (ss : List ℕ) : m (BTree α β × List (Triple α β)) :=
  MultiWay.packLevelM .node Triple.child (fun (e : Triple α β) c => (e.1, e.val, c))
    visit first rest ss

/-- With no sizes left, the whole level is one node. -/
@[simp] theorem packM_nil (visit : m Unit) (first : BTree α β)
    (rest : List (Triple α β)) :
    packM visit first rest [] = (do visit; pure (.node first rest, [])) := rfl

/-- A group of `s` triples becomes a node, and the triple after it moves up over the rest. -/
theorem packM_cons (visit : m Unit) (first : BTree α β) (rest : List (Triple α β))
    (s : ℕ) (ss : List ℕ) :
    packM visit first rest (s :: ss) =
      (match rest.drop s with
      | [] => do visit; pure (.node first rest, [])
      | (k, v, c) :: rest' => do
        visit
        let p ← packM visit c rest' ss
        pure (.node first (rest.take s), (k, v, p.1) :: p.2)) := by
  simp only [packM, MultiWay.packLevelM]
  rcases rest.drop s with _ | ⟨⟨_, _, _⟩, _⟩ <;> rfl

/-- Rounds of bulk loading at minimum degree `t`, at most `fuel` of them: a level with no
triples is its first tree, a level with at most `2 * t - 1` triples becomes the root, and a
longer one is cut by `MultiWay.groupSizes` into the next level. Out of fuel, the level becomes one
node. -/
@[expose] def buildM (t : ℕ) (visit : m Unit) (fuel : ℕ) (first : BTree α β)
    (rest : List (Triple α β)) : m (BTree α β) :=
  MultiWay.buildLevelM .node Triple.child (fun (e : Triple α β) c => (e.1, e.val, c))
    t visit fuel first rest

/-- A level with no triples is its first tree. -/
@[simp] theorem buildM_nil (t : ℕ) (visit : m Unit) (fuel : ℕ) (first : BTree α β) :
    buildM t visit fuel first [] = pure first := by
  cases fuel <;> rfl

/-- A round of bulk loading on a level with triples. -/
theorem buildM_cons (t : ℕ) (visit : m Unit) (fuel : ℕ) (first : BTree α β)
    (e : Triple α β) (es : List (Triple α β)) :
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

/-- Bulk loading at minimum degree `t`, or `2` when `t` is below `2`: the rounds of `buildM`
from the bottom level of empty children, with fuel the number of entries. -/
@[expose] def ofSortedListM (t : ℕ) (visit : m Unit) (l : List (α × β)) : m (BTree α β) :=
  buildM (max t 2) visit l.length .leaf (l.map fun p => (p.1, p.2, .leaf))

/-- Bulk loading runs the rounds of `buildM` at minimum degree `max t 2`. -/
theorem ofSortedListM_def (t : ℕ) (visit : m Unit) (l : List (α × β)) :
    ofSortedListM t visit l =
      buildM (max t 2) visit l.length .leaf (l.map fun p => (p.1, p.2, .leaf)) := rfl

/-- Bulk loading the empty list builds the empty tree, without a visit. -/
@[simp] theorem ofSortedListM_nil (t : ℕ) (visit : m Unit) :
    ofSortedListM t visit ([] : List (α × β)) = pure .leaf := rfl

end Polymorphic

section Transfer

open Cslib (IsMonadHom)

variable {α β : Type} {m n : Type → Type*} [Monad m] [Monad n]
  {f : {γ : Type} → m γ → n γ}

/-- A monad morphism commutes with cutting a level. -/
theorem _root_.Cslib.IsMonadHom.map_packM (hf : IsMonadHom m n f) (visit : m Unit)
    (first : BTree α β) (rest : List (Triple α β)) (ss : List ℕ) :
    f (packM visit first rest ss) = packM (f visit) first rest ss :=
  hf.map_packLevelM ..

/-- A monad morphism commutes with the rounds of bulk loading. -/
theorem _root_.Cslib.IsMonadHom.map_buildM (hf : IsMonadHom m n f) (t : ℕ) (visit : m Unit)
    (fuel : ℕ) (first : BTree α β) (rest : List (Triple α β)) :
    f (buildM t visit fuel first rest) = buildM t (f visit) fuel first rest :=
  hf.map_buildLevelM ..

/-- A monad morphism commutes with bulk loading. -/
theorem _root_.Cslib.IsMonadHom.map_ofSortedListM (hf : IsMonadHom m n f) (t : ℕ)
    (visit : m Unit) (l : List (α × β)) :
    f (ofSortedListM t visit l) = ofSortedListM t (f visit) l :=
  hf.map_buildM _ visit _ _ _

end Transfer

section Pure

variable {α β : Type} {t : ℕ}

/-- Pure cutting of a level by a list of group sizes. -/
@[expose] def pack (first : BTree α β) (rest : List (Triple α β)) (ss : List ℕ) :
    BTree α β × List (Triple α β) :=
  Id.run (packM (pure ()) first rest ss)

/-- Pure rounds of bulk loading. -/
@[expose] def build (t fuel : ℕ) (first : BTree α β) (rest : List (Triple α β)) :
    BTree α β :=
  Id.run (buildM t (pure ()) fuel first rest)

/-- Pure bulk loading. -/
@[expose] def ofSortedList (t : ℕ) (l : List (α × β)) : BTree α β :=
  Id.run (ofSortedListM t (pure ()) l)

/-- `pack` is the `Id` instantiation of `packM`. -/
theorem pack_def (first : BTree α β) (rest : List (Triple α β)) (ss : List ℕ) :
    pack first rest ss = Id.run (packM (pure ()) first rest ss) := (rfl)

/-- `build` is the `Id` instantiation of `buildM`. -/
theorem build_def (fuel : ℕ) (first : BTree α β) (rest : List (Triple α β)) :
    build t fuel first rest = Id.run (buildM t (pure ()) fuel first rest) := (rfl)

/-- `ofSortedList` is the `Id` instantiation of `ofSortedListM`. -/
theorem ofSortedList_def (l : List (α × β)) :
    ofSortedList t l = Id.run (ofSortedListM t (pure ()) l) := (rfl)

/-- With no sizes left, the whole level is one node. -/
@[simp] theorem pack_nil (first : BTree α β) (rest : List (Triple α β)) :
    pack first rest [] = (.node first rest, []) := rfl

/-- A level with no triples is its first tree. -/
@[simp] theorem build_nil (fuel : ℕ) (first : BTree α β) : build t fuel first [] = first :=
  MultiWay.buildLevel_nil t fuel first

/-- Bulk loading runs the rounds of `build` at minimum degree `max t 2`. -/
theorem ofSortedList_eq_build (l : List (α × β)) :
    ofSortedList t l = build (max t 2) l.length .leaf (l.map fun p => (p.1, p.2, .leaf)) := rfl

/-- Bulk loading the empty list builds the empty tree. -/
@[simp] theorem ofSortedList_nil : ofSortedList t ([] : List (α × β)) = .leaf := rfl

/-! ### Entries -/

/-- The rounds of bulk loading keep the entries of a level in order. -/
theorem toList_build (fuel : ℕ) (first : BTree α β) (rest : List (Triple α β)) :
    (build t fuel first rest).toList = first.toList ++ toListRest rest := by
  rw [toListRest_eq_flatMap]
  exact MultiWay.toList_buildLevel (mkNode := .node) (child := Triple.child)
    (withChild := fun (e : Triple α β) c => (e.1, e.val, c)) BTree.toList
    (fun e : Triple α β => [(e.1, e.val)])
    (fun _ _ => congrArg (_ ++ ·) toListRest_eq_flatMap) (fun _ _ => rfl) (fun _ _ => rfl)
    t fuel first rest

/-- Bulk loading keeps the entries in order, for every list and every `t`. -/
@[simp] theorem toList_ofSortedList (t : ℕ) (l : List (α × β)) : (ofSortedList t l).toList = l := by
  rw [ofSortedList_eq_build, toList_build, toListRest_map_leaf, toList_leaf, List.nil_append]

/-- Bulk loading keeps the number of entries. -/
@[simp] theorem size_ofSortedList (t : ℕ) (l : List (α × β)) :
    (ofSortedList t l).size = l.length := by
  rw [← length_toList, toList_ofSortedList]

/-- An entry belongs to a bulk-loaded tree exactly when it belongs to the list. Not `@[simp]`:
`simp` proves it from `mem_def` and `toList_ofSortedList`. -/
theorem mem_ofSortedList {l : List (α × β)} {p : α × β} :
    p ∈ ofSortedList t l ↔ p ∈ l := by
  rw [mem_def, toList_ofSortedList]

/-! ### Shape -/

/-- The shape of a root at minimum degree `t`: the fields of `IsWF` but sortedness. -/
private structure Shaped (t : ℕ) (tr : BTree α β) : Prop where
  rootKeys_le : tr.rootKeys ≤ 2 * t - 1
  rootKeys_pos : tr ≠ .leaf → 1 ≤ tr.rootKeys
  occupied_of_mem_children : ∀ c ∈ tr.children, Occupied t c
  balanced : Balanced tr

/-- A good tree has the shape of a root at a minimum degree of at least `2`. -/
private theorem Good.shaped {t h : ℕ} {tr : BTree α β} (ht : 2 ≤ t) (hg : Good t h tr) :
    Shaped t tr :=
  ⟨hg.occupied.rootKeys_le, hg.occupied.one_le_rootKeys ht, fun _ => hg.occupied.of_mem_children,
    hg.balanced⟩

/-- Bulk loading builds a tree of root shape at a minimum degree of at least `2`, instantiating
`MultiWay.buildLevel_invariant` with the height-indexed invariant `Good t`. -/
private theorem shaped_ofSortedList {t : ℕ} (ht : 2 ≤ t) (l : List (α × β)) :
    Shaped t (ofSortedList t l) := by
  rw [ofSortedList_eq_build, Nat.max_eq_left ht]
  refine MultiWay.buildLevel_invariant (P := Good t) (fun _ _ => rfl) good_node
    (fun hg => hg.shaped ht) (fun hne hle hf hr => ?_) ht ⟨.leaf, rfl, .leaf⟩
    (fun e he =>
      let ⟨_, _, hp⟩ := List.mem_map.1 he
      hp ▸ ⟨.leaf, rfl, .leaf⟩)
    (by simp only [List.length_map, le_rfl])
  obtain ⟨hb, -, hco⟩ := node_of_good hf hr
  exact ⟨hle, fun _ => List.length_pos_of_ne_nil hne, hco, hb⟩

/-- At a minimum degree of at least `2`, bulk loading meets the height bound of well-formed
trees, for every list: the shape does not depend on the keys. -/
theorem height_ofSortedList_le {t : ℕ} (ht : 2 ≤ t) (l : List (α × β)) :
    (ofSortedList t l).height ≤ Nat.log t ((l.length + 1) / 2) + 1 := by
  have hs := shaped_ofSortedList ht l
  simpa using hs.balanced.height_le_log ht hs.rootKeys_pos hs.occupied_of_mem_children

/-- At a minimum degree of at least `2`, the root of a bulk-loaded tree holds at most
`2 * t - 1` keys, for every list. -/
theorem rootKeys_ofSortedList_le {t : ℕ} (ht : 2 ≤ t) (l : List (α × β)) :
    (ofSortedList t l).rootKeys ≤ 2 * t - 1 :=
  (shaped_ofSortedList ht l).rootKeys_le

/-- At a minimum degree of at least `2`, the children of the root of a bulk-loaded tree are
occupied, for every list. -/
theorem occupied_of_mem_children_ofSortedList {t : ℕ} (ht : 2 ≤ t) (l : List (α × β))
    {c : BTree α β} (hc : c ∈ (ofSortedList t l).children) : Occupied t c :=
  (shaped_ofSortedList ht l).occupied_of_mem_children c hc

variable [LinearOrder α]

/-- Bulk loading a sorted list builds a well-formed tree at a minimum degree of at least `2`. -/
theorem isWF_ofSortedList {t : ℕ} {l : List (α × β)} (ht : 2 ≤ t) (h : l.IsSortedAssoc) :
    IsWF t (ofSortedList t l) :=
  have hs := shaped_ofSortedList ht l
  { two_le := ht, rootKeys_le := hs.rootKeys_le, rootKeys_pos := hs.rootKeys_pos,
    occupied_of_mem_children := hs.occupied_of_mem_children, balanced := hs.balanced,
    sorted := by rwa [toList_ofSortedList] }

/-- Every list of values `vs` is the value list of a well-formed B-tree of minimum degree `t ≥ 2`
with `vs.length` entries and distinct keys, over an infinite linearly ordered key type: bulk load
`vs` under any `vs.length` keys in increasing order. -/
theorem exists_isWF_toList_map_snd_eq [Infinite α] {t : ℕ} (ht : 2 ≤ t) (vs : List β) :
    ∃ tree : BTree α β, IsWF t tree ∧ tree.size = vs.length ∧
      (tree.toList.map Prod.fst).Nodup ∧ tree.toList.map Prod.snd = vs := by
  obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq α vs.length
  have hlen : (s.sort (· ≤ ·)).length = vs.length := by rw [Finset.length_sort, hs]
  have hfst : ((s.sort (· ≤ ·)).zip vs).map Prod.fst = s.sort (· ≤ ·) := List.map_fst_zip hlen.le
  exact ⟨ofSortedList t ((s.sort (· ≤ ·)).zip vs),
    isWF_ofSortedList ht (List.isSortedAssoc_iff_pairwise.2
      (hfst.symm ▸ (Finset.sortedLT_sort s).pairwise)),
    by rw [size_ofSortedList, List.length_zip, hlen, Nat.min_self],
    (toList_ofSortedList t _).symm ▸ hfst.symm ▸ Finset.sort_nodup s _,
    by rw [toList_ofSortedList, List.map_snd_zip hlen.ge]⟩

/-- Lookup in a bulk-loaded sorted list is lookup in the list. -/
@[simp] theorem lookup_ofSortedList {t : ℕ} {l : List (α × β)} (h : l.IsSortedAssoc) (k : α) :
    lookup k (ofSortedList t l) = l.lookup k := by
  rw [lookup_eq_of_isSortedAssoc (by simpa using h), toList_ofSortedList]

end Pure

end Cslib.DataStructure.BTree
