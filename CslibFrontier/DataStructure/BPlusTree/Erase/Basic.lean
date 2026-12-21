/-
Copyright (c) 2026 Jesse Alama. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse Alama
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.BPlusTree.Insert
import CslibFrontier.DataStructure.MultiWay.Rebalance

/-!
# Erasure from B+-trees

Erasure for the B+-trees of `Cslib.DataStructure.BPlusTree`, bottom-up, with the shape of the
classic `Cslib.DataStructure.BTree.eraseM`: the entry is removed from a leaf, and a leaf or node
left one item short (`underflows`) is repaired by its parent against an adjacent sibling.

The repair merges the two siblings and splits the result again with the insertion splitters when
it has more than `2 * t - 1` items (`mergeSplit`), which covers both borrowing and merging. Two
leaves are concatenated and their separator is dropped; if they split again, the first key of the
new right leaf is copied up. Two nodes are joined around their separator, which is pulled down;
if they split again, a separator moves up. A child is repaired against its right sibling, and
the last child against its left one. A root left without separators collapses into its only
child (`collapse`), so the height falls only there.

Every entry is in a leaf, so there is no interior case: the search descends by the separators to
one leaf and removes the entry there. A separator changes only in `mergeSplit`: a separator equal
to the erased key stays where it is, and need not be a key afterwards, unless a repair drops or
replaces it.

Each operation is defined once over an arbitrary monad `m`, with a comparator
`le : α → α → m Bool` and a node-visit action `visit : m Unit`, and no order instance in scope.
The pure operations are the `Id` instantiations with the comparator `Cslib.SortedAssoc.leI` of a
linear order and `visit := pure ()`. `visit` fires once at each node on the path from the root to
the leaf, and once more for each sibling a repair inspects. At an interior node the separators
are scanned as in `slotM`, one comparison per separator passed and one more where the scan stops.
In the leaf the entry is removed by `Cslib.SortedAssoc.eraseM`. `eraseRestM` takes the child
before the branches together with its erasure as a delayed computation, a function from `Unit`:
the recursion is then structural, so the definitions are `@[expose]`d and `decide` evaluates
erasure on concrete trees, and the erasure of a child is run only where the search descends, in
`Id` as in any other monad. Costs are not stated here.

## Main definitions

* `underflows`, `mergeSplit`, `collapse`: underflow, the sibling repair and the root collapse.
* `rebalanceRightM`, `rebalanceLastM`: the repairs against the right and the left sibling.
* `eraseSubtreeM`, `eraseRestM`, `eraseM`: erasure, polymorphic.
* `erase`: the pure operation.

## Main results

* `map_eraseM`: a monad morphism commutes with erasure.
* `toList_erase`: on a well-formed tree, the entries after erasure are `Cslib.SortedAssoc.erase`
  of the entries.
* `IsWF.erase`: erasure preserves well-formedness.
* `height_erase`: the height stays or falls by one.
* `size_erase`: the size falls by one exactly when the key was present.
* `toList_erase_of_lookup_eq_none`: erasing an absent key keeps the entries.

The model equation needs more than sorted entries, as for insertion: the search trusts each
separator to bound the later children from below, which holds through a key of the child the
separator introduces, so the children must not be empty. Well-formedness provides that.

## References

* [R. Bayer and E. McCreight, *Organization and Maintenance of Large Ordered
  Indexes*][BayerMcCreight1972]
* [D. Comer, *The Ubiquitous B-Tree*][Comer1979]
* [N. Mündler, *A Verified Imperative Implementation of B-Trees*][Mundler2021]

The repair by merging and splitting again follows the functional deletion of [Mundler2021] for
classic B-trees. The statements here are not taken from a source.
-/

public section

universe w

namespace Cslib.DataStructure

namespace BPlusTree

open Cslib.SortedAssoc (leI)

section Structure

variable {α β : Type}

/-- A leaf with fewer than `t - 1` entries, or a node with fewer than `t - 1` separators: a
child that erasure left one item short. -/
@[expose] def underflows (t : ℕ) (tr : BPlusTree α β) : Bool := decide (tr.width < t - 1)

/-- Merge two adjacent siblings, split again by the insertion splitters when the result has more
than `2 * t - 1` items. Two leaves are concatenated and the separator is dropped; two nodes are
joined around the separator. Siblings of a balanced tree are both leaves or both nodes; the
last case is unreachable there. -/
@[expose] def mergeSplit (t : ℕ) : BPlusTree α β → α → BPlusTree α β → InsertResult α β
  | .leaf l, _, .leaf r => .ofLeaf t (l ++ r)
  | .node lf lr, s, .node rf rr => .ofNode t lf (lr ++ (s, rf) :: rr)
  | l, s, r => .split l s r

/-- Drop an empty root: a node without separators is replaced by its only child. -/
@[expose] def collapse : BPlusTree α β → BPlusTree α β
  | .node first [] => first
  | tr => tr

end Structure

section Polymorphic

variable {α β : Type} {m : Type → Type w} [Monad m]

/-- Repair a child `c` followed by its right sibling `r` under the separator `s` and the branches
`rest`: if `c` underflows, inspect `r` (one visit) and merge them. -/
@[expose] def rebalanceRightM (t : ℕ) (visit : m Unit) (c : BPlusTree α β) (s : α)
    (r : BPlusTree α β) (rest : List (Branch α β)) : m (BPlusTree α β × List (Branch α β)) :=
  if underflows t c then do
    visit
    pure ((mergeSplit t c s r).withRest rest)
  else pure (c, (s, r) :: rest)

/-- Repair a last child `c` after its left sibling `prev` under the separator `s`: if `c`
underflows, inspect `prev` (one visit) and merge them. -/
@[expose] def rebalanceLastM (t : ℕ) (visit : m Unit) (prev : BPlusTree α β) (s : α)
    (c : BPlusTree α β) : m (BPlusTree α β × List (Branch α β)) :=
  if underflows t c then do
    visit
    pure ((mergeSplit t prev s c).withRest [])
  else pure (prev, [(s, c)])

/-- Repair against the right sibling visits and merges exactly when the child underflows. -/
theorem rebalanceRightM_def (t : ℕ) (visit : m Unit) (c : BPlusTree α β) (s : α)
    (r : BPlusTree α β) (rest : List (Branch α β)) :
    rebalanceRightM t visit c s r rest =
      if underflows t c then (do visit; pure ((mergeSplit t c s r).withRest rest))
      else pure (c, (s, r) :: rest) := (rfl)

/-- Repair against the left sibling visits and merges exactly when the last child underflows. -/
theorem rebalanceLastM_def (t : ℕ) (visit : m Unit) (prev : BPlusTree α β) (s : α)
    (c : BPlusTree α β) :
    rebalanceLastM t visit prev s c =
      if underflows t c then (do visit; pure ((mergeSplit t prev s c).withRest []))
      else pure (prev, [(s, c)]) := (rfl)

mutual
/-- Erasure from a subtree; the result may underflow by one item. A node is visited once, on
entry. -/
@[expose] def eraseSubtreeM (t : ℕ) (le : α → α → m Bool) (visit : m Unit) (k : α) :
    BPlusTree α β → m (BPlusTree α β)
  | .leaf entries => do
    visit
    return .leaf (← SortedAssoc.eraseM le k entries)
  | .node first rest => do
    visit
    let p ← eraseRestM t le visit k first (fun _ => eraseSubtreeM t le visit k first) rest
    pure (.node p.1 p.2)

/-- Erasure among the branches after the child `prev`, whose erasure is `prevErased ()`, scanning
the separators in order with the comparisons of `slotM`. At a separator above the key, `prev` is
erased from and repaired against its right sibling. Past the last separator, the last child is
erased from and repaired against its left sibling. -/
@[expose] def eraseRestM (t : ℕ) (le : α → α → m Bool) (visit : m Unit) (k : α)
    (prev : BPlusTree α β) (prevErased : Unit → m (BPlusTree α β)) :
    List (Branch α β) → m (BPlusTree α β × List (Branch α β))
  | [] => do return (← prevErased (), [])
  | (s, c) :: rest => do
    if ← le s k then
      match rest with
      | [] => do rebalanceLastM t visit prev s (← eraseSubtreeM t le visit k c)
      | _ :: _ => do
        let p ← eraseRestM t le visit k c (fun _ => eraseSubtreeM t le visit k c) rest
        pure (prev, (s, p.1) :: p.2)
    else
      rebalanceRightM t visit (← prevErased ()) s c rest
end

/-- Remove the entry with key `k`, if any, from a B+-tree of minimum degree `t`, comparing with
`le` and calling `visit` on each node of the search path and on each sibling a repair inspects;
a root left without separators collapses into its only child. -/
@[expose] def eraseM (t : ℕ) (le : α → α → m Bool) (visit : m Unit) (k : α)
    (tr : BPlusTree α β) : m (BPlusTree α β) := do
  return collapse (← eraseSubtreeM t le visit k tr)

/-- Erasure is erasure from the root subtree followed by collapsing an empty root. -/
theorem eraseM_def (t : ℕ) (le : α → α → m Bool) (visit : m Unit) (k : α)
    (tr : BPlusTree α β) :
    eraseM t le visit k tr = (do return collapse (← eraseSubtreeM t le visit k tr)) := (rfl)

/-- A leaf is visited once, and the entry is removed by the scan of its entries. -/
theorem eraseSubtreeM_leaf (t : ℕ) (le : α → α → m Bool) (visit : m Unit) (k : α)
    (entries : List (α × β)) :
    eraseSubtreeM t le visit k (.leaf entries) = (do
      visit
      return .leaf (← SortedAssoc.eraseM le k entries)) := rfl

/-- A node is visited once on entry, then its branches are searched. -/
theorem eraseSubtreeM_node (t : ℕ) (le : α → α → m Bool) (visit : m Unit) (k : α)
    (first : BPlusTree α β) (rest : List (Branch α β)) :
    eraseSubtreeM t le visit k (.node first rest) = (do
      visit
      let p ← eraseRestM t le visit k first (fun _ => eraseSubtreeM t le visit k first) rest
      pure (.node p.1 p.2)) := rfl

/-- Past the last branch, the erasure of the preceding child is the result. -/
theorem eraseRestM_nil (t : ℕ) (le : α → α → m Bool) (visit : m Unit) (k : α)
    (prev : BPlusTree α β) (prevErased : Unit → m (BPlusTree α β)) :
    eraseRestM t le visit k prev prevErased [] = (do return (← prevErased (), [])) := rfl

/-- At a branch: when its separator is above the key, erase from the preceding child and repair
it against this child; otherwise move on, erasing from the last child and repairing it against
its left sibling. -/
theorem eraseRestM_cons (t : ℕ) (le : α → α → m Bool) (visit : m Unit) (k : α)
    (prev : BPlusTree α β) (prevErased : Unit → m (BPlusTree α β)) (s : α) (c : BPlusTree α β)
    (rest : List (Branch α β)) :
    eraseRestM t le visit k prev prevErased ((s, c) :: rest) = (do
      if ← le s k then
        match rest with
        | [] => do rebalanceLastM t visit prev s (← eraseSubtreeM t le visit k c)
        | _ :: _ => do
          let p ← eraseRestM t le visit k c (fun _ => eraseSubtreeM t le visit k c) rest
          pure (prev, (s, p.1) :: p.2)
      else
        rebalanceRightM t visit (← prevErased ()) s c rest) := rfl

end Polymorphic

section Transfer

open Cslib (IsMonadHom)

variable {α β : Type} {m n : Type → Type*} [Monad m] [Monad n]
  {f : {γ : Type} → m γ → n γ}

/-- A monad morphism commutes with the repair against the right sibling. -/
private theorem map_rebalanceRightM (hf : IsMonadHom m n f) (t : ℕ) (visit : m Unit)
    (c : BPlusTree α β) (s : α) (r : BPlusTree α β) (rest : List (Branch α β)) :
    f (rebalanceRightM t visit c s r rest) = rebalanceRightM t (f visit) c s r rest := by
  simp [rebalanceRightM_def, apply_ite f, hf.map_bind, hf.map_pure]

/-- A monad morphism commutes with the repair against the left sibling. -/
private theorem map_rebalanceLastM (hf : IsMonadHom m n f) (t : ℕ) (visit : m Unit)
    (prev : BPlusTree α β) (s : α) (c : BPlusTree α β) :
    f (rebalanceLastM t visit prev s c) = rebalanceLastM t (f visit) prev s c := by
  simp [rebalanceLastM_def, apply_ite f, hf.map_bind, hf.map_pure]

mutual
/-- A monad morphism commutes with erasure from a subtree. -/
private theorem map_eraseSubtreeM (hf : IsMonadHom m n f) (t : ℕ) (le : α → α → m Bool)
    (visit : m Unit) (k : α) (tr : BPlusTree α β) :
    f (eraseSubtreeM t le visit k tr) =
      eraseSubtreeM t (fun a b => f (le a b)) (f visit) k tr := by
  match tr with
  | .leaf entries =>
    simp [eraseSubtreeM_leaf, hf.map_bind, hf.map_pure, SortedAssoc.map_eraseM hf]
  | .node first rest =>
    simp [eraseSubtreeM_node, hf.map_bind, hf.map_pure,
      map_eraseRestM hf t le visit k first _ rest, map_eraseSubtreeM hf t le visit k first]
termination_by sizeOf tr

/-- A monad morphism commutes with erasure among the branches of a node. -/
private theorem map_eraseRestM (hf : IsMonadHom m n f) (t : ℕ) (le : α → α → m Bool)
    (visit : m Unit) (k : α) (prev : BPlusTree α β) (prevErased : Unit → m (BPlusTree α β))
    (rest : List (Branch α β)) :
    f (eraseRestM t le visit k prev prevErased rest) =
      eraseRestM t (fun a b => f (le a b)) (f visit) k prev (fun u => f (prevErased u))
        rest := by
  match rest with
  | [] => simp [eraseRestM_nil, hf.map_bind, hf.map_pure]
  | (s, c) :: rest =>
    simp only [eraseRestM_cons, hf.map_bind, apply_ite f, map_rebalanceRightM hf]
    refine bind_congr fun _ => ite_congr rfl (fun _ => ?_) (fun _ => rfl)
    rcases rest with _ | ⟨e, rest⟩
    · simp [hf.map_bind, map_rebalanceLastM hf, map_eraseSubtreeM hf t le visit k c]
    · simp [hf.map_bind, hf.map_pure, map_eraseSubtreeM hf t le visit k c,
        map_eraseRestM hf t le visit k c _ (e :: rest)]
termination_by sizeOf rest
end

/-- A monad morphism commutes with erasure. -/
theorem map_eraseM (hf : IsMonadHom m n f) (t : ℕ) (le : α → α → m Bool) (visit : m Unit)
    (k : α) (tr : BPlusTree α β) :
    f (eraseM t le visit k tr) = eraseM t (fun a b => f (le a b)) (f visit) k tr := by
  simp [eraseM_def, hf.map_bind, hf.map_pure, map_eraseSubtreeM hf]

end Transfer

section PureStructure

variable {α β : Type} {t : ℕ}

/-- Pure repair of a child against its right sibling. -/
private def rebalanceRight (t : ℕ) (c : BPlusTree α β) (s : α) (r : BPlusTree α β)
    (rest : List (Branch α β)) : BPlusTree α β × List (Branch α β) :=
  Id.run (rebalanceRightM t (pure ()) c s r rest)

/-- Pure repair of a last child against its left sibling. -/
private def rebalanceLast (t : ℕ) (prev : BPlusTree α β) (s : α) (c : BPlusTree α β) :
    BPlusTree α β × List (Branch α β) :=
  Id.run (rebalanceLastM t (pure ()) prev s c)

/-- Pure repair against the right sibling merges only an underflowing child. -/
private theorem rebalanceRight_eq_ite (c : BPlusTree α β) (s : α) (r : BPlusTree α β)
    (rest : List (Branch α β)) :
    rebalanceRight t c s r rest =
      if underflows t c then (mergeSplit t c s r).withRest rest else (c, (s, r) :: rest) := by
  unfold rebalanceRight rebalanceRightM
  -- In `Id`, bind is application and `pure` is the identity, so each branch is the pure branch
  -- by definition.
  split <;> rfl

/-- Pure repair against the left sibling merges only an underflowing last child. -/
private theorem rebalanceLast_eq_ite (prev : BPlusTree α β) (s : α) (c : BPlusTree α β) :
    rebalanceLast t prev s c =
      if underflows t c then (mergeSplit t prev s c).withRest [] else (prev, [(s, c)]) := by
  unfold rebalanceLast rebalanceLastM
  -- as in `rebalanceRight_eq_ite`
  split <;> rfl

/-- Merging keeps the entries of both siblings; the separator is not an entry. -/
@[simp, scoped grind =] theorem toList_mergeSplit (l : BPlusTree α β) (s : α)
    (r : BPlusTree α β) :
    (mergeSplit t l s r).toList = l.toList ++ r.toList := by
  cases l <;> cases r <;> simp [mergeSplit, List.flatMap_append]

/-- Repair against the right sibling keeps the entries. -/
private theorem toList_rebalanceRight (c : BPlusTree α β) (s : α) (r : BPlusTree α β)
    (rest : List (Branch α β)) :
    (rebalanceRight t c s r rest).1.toList ++
        ((rebalanceRight t c s r rest).2.flatMap fun e => e.child.toList) =
      c.toList ++ (r.toList ++ rest.flatMap fun e => e.child.toList) := by
  rw [rebalanceRight_eq_ite]
  split <;> simp [InsertResult.toList_withRest, List.append_assoc]

/-- Repair against the left sibling keeps the entries. -/
private theorem toList_rebalanceLast (prev : BPlusTree α β) (s : α) (c : BPlusTree α β) :
    (rebalanceLast t prev s c).1.toList ++
        ((rebalanceLast t prev s c).2.flatMap fun e => e.child.toList) =
      prev.toList ++ c.toList := by
  rw [rebalanceLast_eq_ite]
  split <;> simp [InsertResult.toList_withRest]

/-- Collapsing an empty root keeps the entries. -/
@[simp, scoped grind =] theorem toList_collapse (tr : BPlusTree α β) :
    (collapse tr).toList = tr.toList := by
  unfold collapse
  split <;> simp

/-! ### Shape -/

/-- A subtree of height `h` that may be one item short: balanced, with occupied children, and
with `t - 2` to `2 * t - 1` entries or separators at its root. -/
private structure Underfull (t h : ℕ) (c : BPlusTree α β) : Prop where
  balanced : Balanced c
  height_eq : c.height = h
  children_occupied : ∀ x ∈ c.children, Occupied t x
  width_le : c.width ≤ 2 * t - 1
  le_width : t - 2 ≤ c.width

/-- The shape of the result `c` of erasing from `tr`: balanced, of the same height, with
occupied children, and at most one item fewer at its root. -/
private structure EraseFits (t : ℕ) (tr c : BPlusTree α β) : Prop where
  balanced : Balanced c
  height_eq : c.height = tr.height
  children_occupied : ∀ x ∈ c.children, Occupied t x
  width_le : c.width ≤ tr.width
  width_le_succ : tr.width ≤ c.width + 1

/-- A repaired child, or a repaired pair of children around a separator, all good. -/
private def Mended (t h : ℕ) : InsertResult α β → Prop
  | .tree c => Good t h c
  | .split l _ r => Good t h l ∧ Good t h r

/-- A good subtree is at most one item short. -/
private theorem Good.underfull {c : BPlusTree α β} {h : ℕ} (hc : Good t h c) :
    Underfull t h c :=
  ⟨hc.balanced, hc.height_eq, fun _ hx => hc.occupied.of_mem_children hx, hc.occupied.width_le,
    by have := hc.occupied.le_width; omega⟩

/-- A subtree that does not underflow is good. -/
private theorem Underfull.good {c : BPlusTree α β} {h : ℕ} (hc : Underfull t h c)
    (hu : underflows t c = false) : Good t h c := by
  have hw : t - 1 ≤ c.width := by simpa [underflows] using hu
  refine ⟨hc.balanced, hc.height_eq, ?_⟩
  cases c with
  | leaf es => exact .leaf hw hc.width_le
  | node f r =>
    obtain ⟨hf, hr⟩ := List.forall_mem_cons.1 hc.children_occupied
    exact .node hw hc.width_le hf (List.forall_mem_map.1 hr)

/-- A subtree one item short that underflows has exactly `t - 2` items at its root. -/
private theorem Underfull.width_eq_of_underflows {c : BPlusTree α β} {h : ℕ}
    (hc : Underfull t h c) (hu : underflows t c = true) : c.width = t - 2 := by
  have := hc.le_width
  have : c.width < t - 1 := by simpa [underflows] using hu
  omega

/-- The children of a subtree one item short are good, one level lower. -/
private theorem Underfull.good_of_mem_children {c x : BPlusTree α β} {h : ℕ}
    (hc : Underfull t (h + 1) c) (hx : x ∈ c.children) : Good t h x :=
  ⟨hc.balanced.of_mem_children hx,
    by have := hc.balanced.height_of_mem_children hx; rw [hc.height_eq] at this; omega,
    hc.children_occupied x hx⟩

/-- Erasure from an occupied subtree leaves it at most one item short. -/
private theorem EraseFits.underfull {tr c : BPlusTree α β} (hf : EraseFits t tr c)
    (ho : Occupied t tr) : Underfull t tr.height c :=
  ⟨hf.balanced, hf.height_eq, hf.children_occupied, hf.width_le.trans ho.width_le,
    by have := ho.le_width; have := hf.width_le_succ; omega⟩

/-- A leaf of `t - 1` to `2 * t - 1 + t` entries, split when it overflows, is good. -/
private theorem mended_ofLeaf {entries : List (α × β)} (hlo : t - 1 ≤ entries.length)
    (hhi : entries.length ≤ 2 * t - 1 + t) : Mended t 1 (InsertResult.ofLeaf t entries) := by
  by_cases hle : entries.length ≤ 2 * t - 1
  · simp only [InsertResult.ofLeaf, hle, ↓reduceIte]
    exact ⟨.leaf, rfl, .leaf hlo hle⟩
  · obtain ⟨l, s, r, heq, hl, hr⟩ :=
      InsertResult.exists_good_split_ofLeaf (t := t) (entries := entries) (by omega) hhi
    exact heq ▸ ⟨hl, hr⟩

/-- A node of `t - 1` to `2 * t - 1 + t + 1` separators over good children, split when it
overflows, is good. -/
private theorem mended_ofNode {first : BPlusTree α β} {rest : List (Branch α β)} {h : ℕ}
    (hf : Good t h first) (hr : ∀ e ∈ rest, Good t h e.child) (hlo : t - 1 ≤ rest.length)
    (hhi : rest.length ≤ 2 * t - 1 + t + 1) :
    Mended t (h + 1) (InsertResult.ofNode t first rest) := by
  by_cases hle : rest.length ≤ 2 * t - 1
  · simp only [InsertResult.ofNode, hle, ↓reduceIte]
    exact good_node hf hr hlo hle
  · obtain ⟨l, s, r, heq, hl, hr'⟩ :=
      InsertResult.exists_good_split_ofNode hf hr (by omega) (by omega)
    exact heq ▸ ⟨hl, hr'⟩

/-- Placing a repaired result among good branches keeps them good, adding at most one. -/
private theorem mended_withRest {x : InsertResult α β} {h : ℕ} (hx : Mended t h x)
    {rest : List (Branch α β)} (hr : ∀ e ∈ rest, Good t h e.child) :
    Good t h (x.withRest rest).1 ∧ (∀ e ∈ (x.withRest rest).2, Good t h e.child) ∧
      rest.length ≤ (x.withRest rest).2.length ∧
      (x.withRest rest).2.length ≤ rest.length + 1 := by
  cases x with
  | tree c => exact ⟨hx, hr, le_rfl, Nat.le_succ _⟩
  | split l s r => exact ⟨hx.1, List.forall_mem_cons.2 ⟨hx.2, hr⟩, Nat.le_succ _, le_rfl⟩

/-- Merging two adjacent subtrees of one height, with `t - 1` to `3 * t - 1` root items between
them, gives good results. -/
private theorem mended_mergeSplit {l r : BPlusTree α β} {h : ℕ} (hl : Underfull t h l)
    (hr : Underfull t h r) (s : α) (hlo : t - 1 ≤ l.width + r.width)
    (hhi : l.width + r.width ≤ 3 * t - 1) : Mended t h (mergeSplit t l s r) := by
  match l, r with
  | .leaf _, .leaf _ =>
    obtain rfl : 1 = h := hl.height_eq
    simp only [width_leaf] at hlo hhi
    exact mended_ofLeaf (by simp; omega) (by simp; omega)
  | .leaf _, .node rf _ =>
    have := (hr.balanced.height_node.symm.trans (hr.height_eq.trans hl.height_eq.symm)).trans
      height_leaf
    exact absurd this (by have := rf.height_pos; omega)
  | .node lf _, .leaf _ =>
    have := (hl.balanced.height_node.symm.trans (hl.height_eq.trans hr.height_eq.symm)).trans
      height_leaf
    exact absurd this (by have := lf.height_pos; omega)
  | .node lf lr, .node rf rr =>
    obtain ⟨h', rfl⟩ : ∃ h', h = h' + 1 :=
      ⟨lf.height, by rw [← hl.height_eq, hl.balanced.height_node]⟩
    obtain ⟨h₁, h₂⟩ := MultiWay.forall_mem_merge (e := (s, rf))
      (fun _ => hl.good_of_mem_children) (fun _ => hr.good_of_mem_children)
    simp only [width_node] at hlo hhi
    exact mended_ofNode h₁ h₂ (by simp; omega) (by simp; omega)

/-- An underflowing child can merge with an occupied sibling on either side. -/
private theorem Underfull.mended_merge_with {c s : BPlusTree α β} {h : ℕ}
    (hc : Underfull t h c) (hs : Good t h s) (hu : underflows t c = true) (sep : α) :
    Mended t h (mergeSplit t c sep s) ∧ Mended t h (mergeSplit t s sep c) := by
  have := hc.width_eq_of_underflows hu
  have := hs.occupied.le_width
  have := hs.occupied.width_le
  exact ⟨mended_mergeSplit hc hs.underfull sep (by omega) (by omega),
    mended_mergeSplit hs.underfull hc sep (by omega) (by omega)⟩

/-- Repair against the right sibling: the results are good, with one branch fewer or none. -/
private theorem good_rebalanceRight {c r : BPlusTree α β} {h : ℕ}
    (hc : Underfull t h c) (hr : Good t h r) (s : α) {rest : List (Branch α β)}
    (hrest : ∀ e ∈ rest, Good t h e.child) :
    Good t h (rebalanceRight t c s r rest).1 ∧
      (∀ e ∈ (rebalanceRight t c s r rest).2, Good t h e.child) ∧
      rest.length ≤ (rebalanceRight t c s r rest).2.length ∧
      (rebalanceRight t c s r rest).2.length ≤ rest.length + 1 := by
  rw [rebalanceRight_eq_ite]
  exact MultiWay.good_rebalance_ite
    (fun hu => mended_withRest (hc.mended_merge_with hr hu s).1 hrest)
    (fun hu => ⟨hc.good hu, hr⟩) hrest

/-- Repair of a last child against its left sibling: the results are good, with at most one
branch. -/
private theorem good_rebalanceLast {prev c : BPlusTree α β} {h : ℕ}
    (hp : Good t h prev) (hc : Underfull t h c) (s : α) :
    Good t h (rebalanceLast t prev s c).1 ∧
      (∀ e ∈ (rebalanceLast t prev s c).2, Good t h e.child) ∧
      (rebalanceLast t prev s c).2.length ≤ 1 := by
  rw [rebalanceLast_eq_ite]
  exact MultiWay.good_rebalanceLast_ite
    (fun hu => mended_withRest (rest := []) (hc.mended_merge_with hp hu s).2 (by simp))
    (fun hu => ⟨hp, hc.good hu⟩)

end PureStructure

section Pure

variable {α β : Type} [LinearOrder α] {t : ℕ} {k : α}

/-- Pure erasure from a subtree. -/
private def eraseSubtree (t : ℕ) (k : α) (tr : BPlusTree α β) : BPlusTree α β :=
  Id.run (eraseSubtreeM t leI (pure ()) k tr)

/-- Pure erasure among the branches after the child `prev`, whose erasure is `prevErased`. -/
private def eraseRest (t : ℕ) (k : α) (prev prevErased : BPlusTree α β)
    (rest : List (Branch α β)) : BPlusTree α β × List (Branch α β) :=
  Id.run (eraseRestM t leI (pure ()) k prev (fun _ => pure prevErased) rest)

/-- Pure erasure. -/
@[expose] def erase (t : ℕ) (k : α) (tr : BPlusTree α β) : BPlusTree α β :=
  Id.run (eraseM t leI (pure ()) k tr)

/-- `erase` is the `Id` instantiation of `eraseM`. -/
theorem erase_def (tr : BPlusTree α β) : erase t k tr = Id.run (eraseM t leI (pure ()) k tr) :=
  (rfl)

/-- Erasure from a leaf removes the entry by the scan of its entries. -/
private theorem eraseSubtree_leaf (entries : List (α × β)) :
    eraseSubtree t k (.leaf entries) = .leaf (Id.run (SortedAssoc.eraseM leI k entries)) := rfl

/-- Erasure from a leaf with sorted entries is the model erasure of its entries. -/
private theorem eraseSubtree_leaf_of_isSortedAssoc {entries : List (α × β)}
    (h : entries.IsSortedAssoc) :
    eraseSubtree t k (.leaf entries) = .leaf (SortedAssoc.erase k entries) := by
  rw [eraseSubtree_leaf, SortedAssoc.idRun_eraseM h]

/-- Erasure from a node is erasure among its branches. -/
private theorem eraseSubtree_node (first : BPlusTree α β) (rest : List (Branch α β)) :
    eraseSubtree t k (.node first rest) =
      .node (eraseRest t k first (eraseSubtree t k first) rest).1
        (eraseRest t k first (eraseSubtree t k first) rest).2 := rfl

/-- Past the last branch, the erasure of the preceding child. -/
@[simp] private theorem eraseRest_nil (prev pe : BPlusTree α β) :
    eraseRest t k prev pe [] = (pe, []) := rfl

/-- Pure erasure at a branch: when its separator is above the key, the erasure of the preceding
child is repaired against this child; otherwise the search moves on, and the last child is erased
from and repaired against its left sibling. -/
private theorem eraseRest_cons (prev pe : BPlusTree α β) (s : α) (c : BPlusTree α β)
    (rest : List (Branch α β)) :
    eraseRest t k prev pe ((s, c) :: rest) =
      if s ≤ k then
        match rest with
        | [] => rebalanceLast t prev s (eraseSubtree t k c)
        | _ :: _ =>
          let p := eraseRest t k c (eraseSubtree t k c) rest
          (prev, (s, p.1) :: p.2)
      else rebalanceRight t pe s c rest := by
  by_cases h : s ≤ k
  · simp only [eraseRest, eraseRestM, leI, h, decide_true, ↓reduceIte, rebalanceLast,
      eraseSubtree]
    -- In `Id`, bind is application and `pure` is the identity, so each branch of the monadic
    -- `match` is the corresponding pure branch by definition.
    cases rest <;> rfl
  · simp only [eraseRest, eraseRestM, leI, h, decide_false, ↓reduceIte, rebalanceRight]
    rfl

/-- Erasure is erasure from the root subtree, then collapsing an empty root. -/
private theorem erase_eq_collapse (tr : BPlusTree α β) :
    erase t k tr = collapse (eraseSubtree t k tr) := rfl

/-! ### The model equation -/

/-- The search among the branches after `prev`, against the model: under `SearchInvariant`,
given that `pe` has the entries of the erasure of `prev`, the result has the entries of the model
erasure. -/
private theorem eraseRest_spec {rest : List (Branch α β)} {prev pe : BPlusTree α β}
    (h : SearchInvariant t (.node prev rest))
    (hc : ∀ e ∈ rest, (eraseSubtree t k e.child).toList = SortedAssoc.erase k e.child.toList)
    (hpe : pe.toList = SortedAssoc.erase k prev.toList) :
    (eraseRest t k prev pe rest).1.toList ++
        ((eraseRest t k prev pe rest).2.flatMap fun e => e.child.toList) =
      SortedAssoc.erase k (BPlusTree.node prev rest).toList := by
  induction rest generalizing prev pe with
  | nil => simp [hpe]
  | cons e rest ih =>
    obtain ⟨s, c⟩ := e
    have hcc := hc (s, c) List.mem_cons_self
    rw [eraseRest_cons, toList_node_cons]
    split_ifs with hk
    · have hpre : SortedAssoc.erase k prev.toList = prev.toList :=
        SortedAssoc.erase_of_forall_ne fun p hp => (lt_of_lt_of_le (h.lt_first_sep hp) hk).ne
      rcases rest with _ | ⟨e, rest⟩
      · simp [toList_rebalanceLast, hpre, hcc]
      · simpa only [List.flatMap_cons, Branch.child_mk, SortedAssoc.erase_append, hpre] using
          congrArg (prev.toList ++ ·)
            (ih h.tail (fun e he => hc e (List.mem_cons_of_mem _ he)) hcc)
    · rw [toList_rebalanceRight, hpe, SortedAssoc.erase_append,
        SortedAssoc.erase_of_forall_ne fun p hp =>
          (lt_of_lt_of_le (lt_of_not_ge hk) (h.first_sep_le hp)).ne',
        toList_node]

/-- Model equation of erasure from a subtree under the search invariant. -/
private theorem toList_eraseSubtree_of (k : α) (tr : BPlusTree α β)
    (h : SearchInvariant t tr) :
    (eraseSubtree t k tr).toList = SortedAssoc.erase k tr.toList := by
  induction tr with
  | leaf entries =>
    rw [eraseSubtree_leaf_of_isSortedAssoc (by simpa only [toList_leaf] using h.sorted),
      toList_leaf, toList_leaf]
  | node first rest ihf ihr =>
    rw [eraseSubtree_node, toList_node]
    exact eraseRest_spec h
      (fun e he => ihr e he (h.child (List.mem_cons_of_mem _ (List.mem_map_of_mem he))))
      (ihf (h.child List.mem_cons_self))

/-! ### The shape and separator convention of the result -/

/-- Shape of the erasure among the branches after a good child `prev`, whose erasure `pe` is at
most one item short: the results are good, with at most one branch fewer. -/
private theorem good_eraseRest {h : ℕ} {rest : List (Branch α β)}
    (hc : ∀ e ∈ rest, Good t h e.child ∧ Underfull t h (eraseSubtree t k e.child))
    {prev pe : BPlusTree α β} (hp : Good t h prev) (hpe : Underfull t h pe) (hne : rest ≠ []) :
    Good t h (eraseRest t k prev pe rest).1 ∧
      (∀ e ∈ (eraseRest t k prev pe rest).2, Good t h e.child) ∧
      (eraseRest t k prev pe rest).2.length ≤ rest.length ∧
      rest.length ≤ (eraseRest t k prev pe rest).2.length + 1 := by
  induction rest generalizing prev pe with
  | nil => exact absurd rfl hne
  | cons e rest ih =>
    obtain ⟨s, c⟩ := e
    obtain ⟨⟨hcg, hcu⟩, hcr⟩ := List.forall_mem_cons.1 hc
    rw [eraseRest_cons]
    split_ifs with hk
    · rcases rest with _ | ⟨e, rest⟩
      · obtain ⟨r₁, r₂, r₃⟩ := good_rebalanceLast hp hcu s
        exact ⟨r₁, r₂, by simpa using r₃, by simp⟩
      · exact MultiWay.cons_erase_bounds hp (ih hcr hcg hcu (List.cons_ne_nil _ _))
    · obtain ⟨r₁, r₂, r₃, r₄⟩ := good_rebalanceRight hpe hcg s fun e he => (hcr e he).1
      exact ⟨r₁, r₂, by simpa using r₄, by simpa using r₃⟩

/-- Joining two runs of linked children around a separator above the keys of the first run and
at most the keys of the child it introduces. -/
private theorem Linked.append {a c : BPlusTree α β} {l₁ l₂ : List (Branch α β)} {s : α}
    (h₁ : Linked a l₁) (h₂ : Linked c l₂)
    (hlt : ∀ p ∈ (BPlusTree.node a l₁).toList, p.1 < s) (hle : ∀ p ∈ c.toList, s ≤ p.1) :
    Linked a (l₁ ++ (s, c) :: l₂) := by
  induction l₁ generalizing a with
  | nil => exact ⟨fun p hp => hlt p (by simpa using hp), hle, h₂⟩
  | cons e l₁ ih =>
    obtain ⟨s', c'⟩ := e
    obtain ⟨g₁, g₂, g₃⟩ := h₁
    exact ⟨g₁, g₂, ih g₃ fun p hp =>
      hlt p (by simpa only [toList_node, List.flatMap_cons] using List.mem_append_right _ hp)⟩

/-- Merging two separated siblings, with the keys of the left one below their separator and
those of the right one at least it, gives a result with the separator convention, when the
entries of the two are sorted and no child of either is empty. -/
private theorem sep_mergeSplit {l r : BPlusTree α β} {s : α} (hl : Separated l)
    (hr : Separated r) (hls : ∀ p ∈ l.toList, p.1 < s) (hrs : ∀ p ∈ r.toList, s ≤ p.1)
    (hs : (l.toList ++ r.toList).IsSortedAssoc) (hln : ∀ c ∈ l.children, c.toList ≠ [])
    (hrn : ∀ c ∈ r.children, c.toList ≠ []) : Sep (mergeSplit t l s r) := by
  match l, r with
  | .leaf _, .leaf _ => exact sep_ofLeaf (by rwa [toList_leaf, toList_leaf] at hs)
  | .leaf _, .node _ _ | .node _ _, .leaf _ => exact ⟨hl, hr, hls, hrs⟩
  | .node lf lr, .node rf rr =>
    obtain ⟨-, hne⟩ := MultiWay.forall_mem_merge (e := (s, rf)) hln hrn
    obtain ⟨-, hsep⟩ := MultiWay.forall_mem_merge (e := (s, rf))
      (List.forall_mem_cons.2 ⟨hl.first, List.forall_mem_map.2 fun _ => hl.of_mem_rest⟩)
      (List.forall_mem_cons.2 ⟨hr.first, List.forall_mem_map.2 fun _ => hr.of_mem_rest⟩)
    exact sep_ofNode (separated_node_of_linked
      (hl.linked.append hr.linked hls fun p hp =>
        hrs p (by rw [toList_node]; exact List.mem_append_left _ hp))
      hl.first hsep hne) hne

/-- A conditional rebalance `if u then (mergeSplit t l s r).withRest rest else (l, (s, r) :: rest)`
preserves the neighbour-separator link, child separation, and entry provenance. -/
private theorem linked_rebalance (ht : 2 ≤ t) {h : ℕ} {u : Bool} {l r : BPlusTree α β} {s : α}
    {rest : List (Branch α β)} (ul : Underfull t h l) (ur : Underfull t h r)
    (hsl : Separated l) (hsr : Separated r) (hrs : ∀ e ∈ rest, Separated e.child)
    (hls : ∀ p ∈ l.toList, p.1 < s) (hrs' : ∀ p ∈ r.toList, s ≤ p.1) (hlr : Linked r rest)
    (hrne : rest ≠ [] → r.toList ≠ []) (hsorted : (l.toList ++ r.toList).IsSortedAssoc) :
    let p := if u then (mergeSplit t l s r).withRest rest else (l, (s, r) :: rest)
    Linked p.1 p.2 ∧ Separated p.1 ∧ (∀ e ∈ p.2, Separated e.child) ∧
      ∀ x ∈ p.1.toList, x ∈ l.toList ∨ x ∈ r.toList := by
  cases u with
  | false =>
    exact ⟨⟨hls, hrs', hlr⟩, hsl, List.forall_mem_cons.2 ⟨hsr, hrs⟩, fun _ hx => Or.inl hx⟩
  | true =>
    have hsep := sep_mergeSplit (t := t) hsl hsr hls hrs' hsorted
      (fun _ hx => (ul.children_occupied _ hx).toList_ne_nil ht)
      (fun _ hx => (ur.children_occupied _ hx).toList_ne_nil ht)
    obtain ⟨l₁, l₂, l₃⟩ := linked_withRest_of_sep hsep hlr hrs fun s₂ c₂ rest' h p hp => by
      subst h
      obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil _ (hrne (List.cons_ne_nil _ _))
      rcases List.mem_append.1 (toList_mergeSplit _ _ _ ▸ hp) with hp | hp
      · exact (lt_of_lt_of_le (hls p hp) (hrs' q hq)).trans (hlr.1 q hq)
      · exact hlr.1 p hp
    exact ⟨l₁, l₂, l₃, fun x hx =>
      List.mem_append.1 (toList_mergeSplit _ _ _ ▸ mem_toList_of_mem_withRest_fst hx)⟩

/-- The erasure among the branches after a good child `prev` keeps the separator convention
between neighbours and keeps every child separated; the entries of the tree in the place of
`prev` come from `prev` or from the branches. -/
private theorem linked_eraseRest (ht : 2 ≤ t) {h : ℕ} {rest : List (Branch α β)}
    (hc : ∀ e ∈ rest, Good t h e.child ∧ Underfull t h (eraseSubtree t k e.child) ∧
      Separated e.child ∧ Separated (eraseSubtree t k e.child) ∧
      (eraseSubtree t k e.child).toList.Sublist e.child.toList)
    {prev pe : BPlusTree α β} (hp : Good t h prev) (hpe : Underfull t h pe)
    (hps : Separated prev) (hpes : Separated pe) (hsub : pe.toList.Sublist prev.toList)
    (hl : Linked prev rest)
    (hs : (prev.toList ++ rest.flatMap fun e => e.child.toList).IsSortedAssoc) :
    Linked (eraseRest t k prev pe rest).1 (eraseRest t k prev pe rest).2 ∧
      Separated (eraseRest t k prev pe rest).1 ∧
      (∀ e ∈ (eraseRest t k prev pe rest).2, Separated e.child) ∧
      ∀ x ∈ (eraseRest t k prev pe rest).1.toList,
        x ∈ prev.toList ∨ x ∈ rest.flatMap fun e => e.child.toList := by
  induction rest generalizing prev pe with
  | nil => exact ⟨trivial, hpes, by simp, fun x hx => Or.inl (hsub.subset hx)⟩
  | cons e rest ih =>
    obtain ⟨s, c⟩ := e
    obtain ⟨h₁, h₂, h₃⟩ := hl
    obtain ⟨⟨gc, uce, sc, sce, subc⟩, hcr⟩ := List.forall_mem_cons.1 hc
    simp only [List.flatMap_cons, Branch.child_mk] at hs ⊢
    rw [eraseRest_cons]
    split_ifs with hk
    · rcases rest with _ | ⟨e, rest⟩
      · dsimp only
        rw [rebalanceLast_eq_ite]
        obtain ⟨l₁, l₂, l₃, l₄⟩ := linked_rebalance (rest := []) ht hp.underfull uce hps sce
          (by simp) h₁ (fun p hp' => h₂ p (subc.subset hp')) trivial nofun
          (hs.sublist ((List.Sublist.refl _).append (subc.trans (List.sublist_append_left _ _))))
        exact ⟨l₁, l₂, l₃, fun x hx =>
          (l₄ x hx).imp id fun hx => List.mem_append_left _ (subc.subset hx)⟩
      · have hs' := (List.isSortedAssoc_append_iff.1 hs).2.1
        obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil _ (gc.toList_ne_nil ht)
        obtain ⟨l₁, l₂, l₃, l₄⟩ := ih hcr gc uce sc sce subc h₃ hs'
        refine ⟨⟨h₁, fun x hx => (l₄ x hx).elim (h₂ x) fun hx =>
          (h₂ q hq).trans ((List.isSortedAssoc_append_iff.1 hs').2.2 q hq x hx).le, l₁⟩,
          hps, List.forall_mem_cons.2 ⟨l₂, l₃⟩, fun _ hx => Or.inl hx⟩
    · rw [rebalanceRight_eq_ite]
      obtain ⟨l₁, l₂, l₃, l₄⟩ := linked_rebalance ht hpe gc.underfull hpes sc
        (fun e he => (hcr e he).2.2.1) (fun p hp' => h₁ p (hsub.subset hp')) h₂ h₃
        (fun _ => gc.toList_ne_nil ht) (hs.sublist (hsub.append (List.sublist_append_left _ _)))
      exact ⟨l₁, l₂, l₃, fun x hx => (l₄ x hx).imp (hsub.subset ·) (List.mem_append_left _ ·)⟩

/-- Shape and separator invariants of erasure from a subtree. -/
private theorem eraseSubtree_fits_sep (k : α) (tr : BPlusTree α β)
    (h : SearchInvariant t tr) (hb : Balanced tr)
    (hpos : (∀ entries, tr ≠ .leaf entries) → 1 ≤ tr.width) :
    EraseFits t tr (eraseSubtree t k tr) ∧ Separated (eraseSubtree t k tr) := by
  induction tr with
  | leaf entries =>
    have hs : entries.IsSortedAssoc := by simpa only [toList_leaf] using h.sorted
    have hlen := SortedAssoc.length_erase (k := k) hs
    rw [eraseSubtree_leaf_of_isSortedAssoc hs]
    refine ⟨?_, .leaf⟩
    split at hlen <;> exact ⟨.leaf, rfl, by simp, by simp; omega, by simp; omega⟩
  | node first rest ihf ihr =>
    obtain ⟨hf, hr⟩ := good_of_balanced_node hb h.occupied
    have hne : rest ≠ [] := fun h => by simpa [h, width_node] using hpos fun _ => nofun
    have hmem : ∀ e ∈ rest, e.child ∈ (BPlusTree.node first rest).children :=
      fun e he => List.mem_cons_of_mem _ (List.mem_map_of_mem he)
    have hfp := ihf (h.child List.mem_cons_self) hf.balanced
      (fun _ => by have := h.two_le; have := hf.occupied.le_width; omega)
    have huf := hfp.1.underfull hf.occupied
    have hch : ∀ e ∈ rest, Underfull t first.height (eraseSubtree t k e.child) ∧
        Separated (eraseSubtree t k e.child) :=
      fun e he =>
        let g := hr e he
        let p := ihr e he (h.child (hmem e he)) g.balanced
          (fun _ => by have := h.two_le; have := g.occupied.le_width; omega)
        ⟨g.height_eq ▸ p.1.underfull g.occupied, p.2⟩
    obtain ⟨r₁, r₂, r₃, r₄⟩ := good_eraseRest (fun e he => ⟨hr e he, (hch e he).1⟩) hf huf hne
    obtain ⟨l₁, l₂, l₃, -⟩ := linked_eraseRest h.two_le
      (fun e he => ⟨hr e he, (hch e he).1, h.separated.of_mem_rest he, (hch e he).2,
        toList_eraseSubtree_of k e.child (h.child (hmem e he)) ▸ List.filter_sublist⟩)
      hf huf h.separated.first hfp.2
      (toList_eraseSubtree_of k first (h.child List.mem_cons_self) ▸ List.filter_sublist)
      h.separated.linked (by simpa only [toList_node] using h.sorted)
    rw [eraseSubtree_node]
    obtain ⟨hb', hh', hco⟩ := node_of_good r₁ r₂
    exact ⟨⟨hb', hh'.trans hb.height_node.symm, hco, r₃, r₄⟩,
      separated_node_of_linked l₁ l₂ l₃ fun e he => (r₂ e he).toList_ne_nil h.two_le⟩

/-! ### Erasure on well-formed trees -/

variable {tr : BPlusTree α β}

/-- Model equation of erasure on well-formed trees. -/
theorem toList_erase (h : IsWF t tr) (k : α) :
    (erase t k tr).toList = SortedAssoc.erase k tr.toList := by
  grind [erase_eq_collapse, toList_eraseSubtree_of, IsWF.searchInvariant]

/-- Erasure preserves well-formedness. -/
theorem IsWF.erase (h : IsWF t tr) (k : α) : IsWF t (erase t k tr) := by
  have ht := h.two_le
  obtain ⟨⟨hb, -, hco, hk₁, -⟩, hp⟩ :=
    eraseSubtree_fits_sep k tr h.searchInvariant h.balanced h.width_pos
  have hs : (BPlusTree.erase t k tr).toList.IsSortedAssoc :=
    toList_erase h k ▸ SortedAssoc.isSortedAssoc_erase h.sorted
  rw [erase_eq_collapse] at hs ⊢
  generalize eraseSubtree t k tr = c at *
  rcases c with es | ⟨f, _ | ⟨e, r⟩⟩ <;> simp only [collapse] at hs ⊢
  · exact ⟨ht, hk₁.trans h.width_le, fun hne => absurd rfl (hne es), by simp, .leaf, .leaf, hs⟩
  · exact (hco f List.mem_cons_self).isWF ht (hb.of_mem_children List.mem_cons_self) hp.first hs
  · exact ⟨ht, hk₁.trans h.width_le, fun _ => by simp, hco, hb, hp, hs⟩

/-- On a well-formed tree, erasure either keeps the height or lowers it by one. -/
theorem height_erase (h : IsWF t tr) (k : α) :
    (erase t k tr).height = tr.height ∨ (erase t k tr).height + 1 = tr.height := by
  obtain ⟨hb, hh, -, -, -⟩ :=
    (eraseSubtree_fits_sep k tr h.searchInvariant h.balanced h.width_pos).1
  rw [erase_eq_collapse]
  generalize eraseSubtree t k tr = c at *
  rcases c with es | ⟨f, _ | ⟨e, r⟩⟩
  exacts [Or.inl hh, Or.inr (hb.height_node.symm.trans hh), Or.inl hh]

/-- Erasure removes one entry when the key is present and none otherwise. -/
theorem size_erase (h : IsWF t tr) (k : α) :
    (erase t k tr).size = if (lookup k tr).isSome then tr.size - 1 else tr.size := by
  rw [← length_toList (tr := erase t k tr), toList_erase h, SortedAssoc.length_erase h.sorted,
    lookup_eq h, length_toList]

/-- Erasing an absent key from a well-formed tree leaves the entries unchanged. -/
theorem toList_erase_of_lookup_eq_none (h : IsWF t tr) {k : α} (hk : lookup k tr = none) :
    (erase t k tr).toList = tr.toList := by
  rw [toList_erase h, SortedAssoc.erase_of_lookup_eq_none (by rwa [← lookup_eq h])]

end Pure

end BPlusTree

end Cslib.DataStructure
