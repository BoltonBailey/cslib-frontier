/-
Copyright (c) 2026 Jesse Alama, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse Alama, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.BPlusTree.NodeAccess.Basic
public import CslibFrontier.DataStructure.BPlusTree.Height
public import CslibFrontier.DataStructure.BPlusTree.MinMax
public import CslibFrontier.DataStructure.BPlusTree.PredSucc

/-!
# Linked-leaf point, extremal, and neighbor queries on B+-trees

Read-only point and order queries (`minR`, `maxR`, `lookupR`, `predR`, `succR`) over the linked-leaf
`PFunctor.FreeM` page-read oracle of `Cslib.DataStructure.BPlusTree.NodeAccess`.

* `minR`, `maxR`, and `lookupR` descend a single root-to-leaf path (`≤ tr.height` page reads,
  hence `≤ Nat.log t tr.size + 1` on `IsWF t tr`).
* `succR` descends once to the leaf for `k` via `locateLeafR`, scans its entries in memory, and
  only when no key strictly above `k` sits in that leaf follows the single `next` leaf pointer
  (`≤ tr.height + 1` page reads, hence `≤ Nat.log t tr.size + 2` on `IsWF t tr`). This realizes
  the linked-leaf `next`/successor advantage noted by [Comer][Comer1979], Section 3, p. 130 (at
  most one additional page read beyond the root-to-leaf search).
* `predR` saves the most recent left sibling while descending. A miss in the target leaf
  costs at most one more descent, for at most `2 * tr.height - 1` reads in all. It uses no
  backward links and allows separator keys absent from the leaves.
* Under **every** store `s` (even cyclic or malformed handle graphs), each query issues at most
  `fuel` page reads.

## Main definitions

* `Cslib.DataStructure.BPlusTree.NodeAccess.lastChild`,
  `Cslib.DataStructure.BPlusTree.NodeAccess.routeChild`: pure within-page child-handle selection.
* `Cslib.DataStructure.BPlusTree.NodeAccess.locateLeafR`: root-to-leaf descent returning a leaf's
  `(entries, next)` contents.
* `Cslib.DataStructure.BPlusTree.NodeAccess.minR`,
  `Cslib.DataStructure.BPlusTree.NodeAccess.maxR`,
  `Cslib.DataStructure.BPlusTree.NodeAccess.lookupR`,
  `Cslib.DataStructure.BPlusTree.NodeAccess.predR`,
  `Cslib.DataStructure.BPlusTree.NodeAccess.succR`: external-memory B+-tree point queries.

## Main results

* `Cslib.DataStructure.BPlusTree.NodeAccess.countQueries_minR_le_fuel`,
  `Cslib.DataStructure.BPlusTree.NodeAccess.countQueries_maxR_le_fuel`,
  `Cslib.DataStructure.BPlusTree.NodeAccess.countQueries_locateLeafR_le_fuel`,
  `Cslib.DataStructure.BPlusTree.NodeAccess.countQueries_lookupR_le_fuel`,
  `Cslib.DataStructure.BPlusTree.NodeAccess.countQueries_predR_le_fuel`,
  `Cslib.DataStructure.BPlusTree.NodeAccess.countQueries_succR_le_fuel`: universal `≤ fuel`
  page-read bounds over arbitrary stores.
* `Cslib.DataStructure.BPlusTree.NodeAccess.eval_minR`,
  `Cslib.DataStructure.BPlusTree.NodeAccess.eval_maxR`,
  `Cslib.DataStructure.BPlusTree.NodeAccess.eval_lookupR`,
  `Cslib.DataStructure.BPlusTree.NodeAccess.eval_predR`,
  `Cslib.DataStructure.BPlusTree.NodeAccess.eval_succR`: exact agreement with `BPlusTree.min?`,
  `BPlusTree.max?`, `BPlusTree.lookup`, `BPlusTree.pred?`, and `BPlusTree.succ?`.
* `Cslib.DataStructure.BPlusTree.NodeAccess.countQueries_minR_le`,
  `Cslib.DataStructure.BPlusTree.NodeAccess.countQueries_maxR_le`,
  `Cslib.DataStructure.BPlusTree.NodeAccess.countQueries_lookupR_le`,
  `Cslib.DataStructure.BPlusTree.NodeAccess.countQueries_predR_le`,
  `Cslib.DataStructure.BPlusTree.NodeAccess.countQueries_succR_le`, and their `*_le_log`
  corollaries: sharp height and `O(log_t N)` page-read bounds.
* `Cslib.DataStructure.BPlusTree.NodeAccess.locateLeafR_spec`: leaf-partition invariant reused by
  linked-leaf range queries (`Cslib.DataStructure.BPlusTree.NodeAccess.rangeR`).

## References

* [D. Comer, *The Ubiquitous B-Tree*][Comer1979], Section 3 ("B-Tree Variants", "B+-Trees",
  Figure 13), pp. 129–130.
* [T. H. Cormen, C. E. Leiserson, R. L. Rivest, and C. Stein, *Introduction to Algorithms*,
  Chapter 18][CLRS2009]

The formal statements and exact page-read bounds here are original to this repository, formalizing
the linked-leaf B+-tree organization of [Comer1979], Section 3, pp. 129–130.
-/

public section

namespace Cslib.DataStructure.BPlusTree.NodeAccess

open PFunctor.FreeM Cslib.DataStructure

/-! ### Extremal queries (`minR`, `maxR`) -/

section Extremal

variable {α β H : Type}

/-- Rightmost child handle of an interior page (`first` if there are no branches). -/
@[expose] def lastChild (first : H) : List (PageBranch α H) → H
  | [] => first
  | b :: bs => lastChild b.child bs

/-- External-memory minimum query: follow `first` child handles to the leftmost leaf. -/
@[expose] def minR : ℕ → H → NodeM α β H (Option (α × β))
  | 0, _ => pure none
  | fuel + 1, h => do
    match ← readNode h with
    | .leaf entries _ => pure entries.head?
    | .node first _ => minR fuel first

/-- External-memory maximum query: follow rightmost child handles (`lastChild`) to the rightmost
leaf. -/
@[expose] def maxR : ℕ → H → NodeM α β H (Option (α × β))
  | 0, _ => pure none
  | fuel + 1, h => do
    match ← readNode h with
    | .leaf entries _ => pure entries.getLast?
    | .node first rest => maxR fuel (lastChild first rest)

theorem countQueries_minR_le_fuel (s : Store α β H) (fuel : ℕ) (root : H) :
    countQueries s (minR fuel root) ≤ fuel :=
  countQueries_descent_le_fuel s minR (fun _ => rfl) (fun _ _ => rfl) fuel root

theorem countQueries_maxR_le_fuel (s : Store α β H) (fuel : ℕ) (root : H) :
    countQueries s (maxR fuel root) ≤ fuel :=
  countQueries_descent_le_fuel s maxR (fun _ => rfl) (fun _ _ => rfl) fuel root

private theorem minR_spec_linked {s : Store α β H} {fuel : ℕ} {h fl : H} {after : Option H}
    {tr : BPlusTree α β} (hd : DenotesLinked s h tr fl after) (hf : tr.height ≤ fuel) :
    eval s (minR fuel h) = BPlusTree.min? tr ∧ countQueries s (minR fuel h) ≤ tr.height := by
  refine descent_spec_of_step minR (fun _ _ => rfl)
    (fun tr _ res q => res = BPlusTree.min? tr ∧ q ≤ tr.height)
    (fun entries _ => ⟨(BPlusTree.min?_leaf entries).symm, le_rfl⟩)
    (fun _ first rest f rs fl after hbr ih => ?_) hd hf
  have ⟨a, hdf⟩ : ∃ a, DenotesLinked s f first fl a := by
    cases hbr using DenotesBranches.induction with
    | nil _ _ _ _ hd' => exact ⟨after, hd'⟩
    | cons _ _ _ _ _ _ _ _ fl_c _ hdf' _ _ => exact ⟨some fl_c, hdf'⟩
  obtain ⟨he, hq⟩ := ih first List.mem_cons_self fl a hdf
  have := BPlusTree.height_first_succ_le (first := first) (rest := rest)
  exact ⟨by simpa only [BPlusTree.min?_node] using he, by omega⟩

/-- `minR` evaluates to `BPlusTree.min?` whenever `Denotes s root tr` and `tr.height ≤ fuel`. -/
theorem eval_minR {s : Store α β H} {fuel : ℕ} {root : H} {tr : BPlusTree α β}
    (hd : Denotes s root tr) (hf : tr.height ≤ fuel) :
    eval s (minR fuel root) = BPlusTree.min? tr :=
  let ⟨_, hdl⟩ := hd
  (minR_spec_linked hdl hf).1

/-- `minR` reads at most `tr.height` pages when `Denotes s root tr` and `tr.height ≤ fuel`. -/
theorem countQueries_minR_le {s : Store α β H} {fuel : ℕ} {root : H} {tr : BPlusTree α β}
    (hd : Denotes s root tr) (hf : tr.height ≤ fuel) :
    countQueries s (minR fuel root) ≤ tr.height :=
  let ⟨_, hdl⟩ := hd
  (minR_spec_linked hdl hf).2

/-- On a well-formed B+-tree, `minR` reads at most `Nat.log t tr.size + 1` pages. -/
theorem countQueries_minR_le_log [LinearOrder α] {t : ℕ} {s : Store α β H} {fuel : ℕ} {root : H}
    {tr : BPlusTree α β} (hwf : BPlusTree.IsWF t tr) (hd : Denotes s root tr)
    (hf : tr.height ≤ fuel) :
    countQueries s (minR fuel root) ≤ Nat.log t tr.size + 1 :=
  (countQueries_minR_le hd hf).trans hwf.height_le_log

private theorem lastChild_denotes {s : Store α β H} {f : H} {first : BPlusTree α β}
    {rs : List (PageBranch α H)} {rest : List (BPlusTree.Branch α β)} {fl : H} {after : Option H}
    (hbr : DenotesBranches s f first rs rest fl after) :
    ∃ c fl_c, c ∈ (BPlusTree.node first rest).children ∧
      DenotesLinked s (lastChild f rs) c fl_c after ∧
      BPlusTree.max? (.node first rest) = BPlusTree.max? c := by
  induction hbr using DenotesBranches.induction with
  | nil f first fl after hd =>
    exact ⟨first, fl, List.mem_cons_self, hd, BPlusTree.max?_node_nil first⟩
  | cons f first k ch c rs rest fl fl_c after _ _ ih =>
    obtain ⟨c', fl', hmem, hd', hmax⟩ := ih
    refine ⟨c', fl', ?_, hd', by rw [BPlusTree.max?_node_cons, hmax]⟩
    simp only [BPlusTree.children_node, List.map_cons, List.mem_cons] at hmem ⊢
    exact Or.inr hmem

private theorem maxR_spec_linked {s : Store α β H} {fuel : ℕ} {h fl : H} {after : Option H}
    {tr : BPlusTree α β} (hd : DenotesLinked s h tr fl after) (hf : tr.height ≤ fuel) :
    eval s (maxR fuel h) = BPlusTree.max? tr ∧ countQueries s (maxR fuel h) ≤ tr.height := by
  refine descent_spec_of_step maxR (fun _ _ => rfl)
    (fun tr _ res q => res = BPlusTree.max? tr ∧ q ≤ tr.height)
    (fun entries _ => ⟨(BPlusTree.max?_leaf entries).symm, le_rfl⟩)
    (fun _ first rest f rs _ _ hbr ih => ?_) hd hf
  obtain ⟨c, fl_c, hmem, hdc, hmax⟩ := lastChild_denotes hbr
  obtain ⟨he, hq⟩ := ih c hmem fl_c _ hdc
  have := BPlusTree.height_succ_le_of_mem_children hmem
  exact ⟨he.trans hmax.symm, by omega⟩

/-- `maxR` evaluates to `BPlusTree.max?` whenever `Denotes s root tr` and `tr.height ≤ fuel`. -/
theorem eval_maxR {s : Store α β H} {fuel : ℕ} {root : H} {tr : BPlusTree α β}
    (hd : Denotes s root tr) (hf : tr.height ≤ fuel) :
    eval s (maxR fuel root) = BPlusTree.max? tr :=
  let ⟨_, hdl⟩ := hd
  (maxR_spec_linked hdl hf).1

/-- `maxR` reads at most `tr.height` pages when `Denotes s root tr` and `tr.height ≤ fuel`. -/
theorem countQueries_maxR_le {s : Store α β H} {fuel : ℕ} {root : H} {tr : BPlusTree α β}
    (hd : Denotes s root tr) (hf : tr.height ≤ fuel) :
    countQueries s (maxR fuel root) ≤ tr.height :=
  let ⟨_, hdl⟩ := hd
  (maxR_spec_linked hdl hf).2

/-- On a well-formed B+-tree, `maxR` reads at most `Nat.log t tr.size + 1` pages. -/
theorem countQueries_maxR_le_log [LinearOrder α] {t : ℕ} {s : Store α β H} {fuel : ℕ} {root : H}
    {tr : BPlusTree α β} (hwf : BPlusTree.IsWF t tr) (hd : Denotes s root tr)
    (hf : tr.height ≤ fuel) :
    countQueries s (maxR fuel root) ≤ Nat.log t tr.size + 1 :=
  (countQueries_maxR_le hd hf).trans hwf.height_le_log

end Extremal

/-! ### Leaf location, lookup, and linked-leaf successor (`locateLeafR`, `lookupR`, `succR`) -/

section OrderedQueries

variable {α β H : Type} [LinearOrder α]

/-- Within-page separator routing: pass separators `sep ≤ k` and return the child handle following
the last such separator (or `first` when none is `≤ k`). -/
@[expose] def routeChild (k : α) (first : H) : List (PageBranch α H) → H
  | [] => first
  | ⟨sep, ch⟩ :: rs => if sep ≤ k then routeChild k ch rs else first

/-- Descend from handle `h` using `routeChild k` until reaching a leaf page, returning its
`(entries, next)` contents (or `none` if `fuel` runs out). -/
@[expose] def locateLeafR : ℕ → α → H → NodeM α β H (Option (List (α × β) × Option H))
  | 0, _, _ => pure none
  | fuel + 1, k, h => do
    match ← readNode h with
    | .leaf entries next => pure (some (entries, next))
    | .node first rest => locateLeafR fuel k (routeChild k first rest)

/-- External-memory point lookup: descends to the leaf for `k` via `locateLeafR` and scans its
entries in memory. -/
@[expose] def lookupR (fuel : ℕ) (k : α) (root : H) : NodeM α β H (Option β) := do
  match ← locateLeafR fuel k root with
  | none => pure none
  | some (entries, _) => pure (Id.run (SortedAssoc.lookupM SortedAssoc.leI k entries))

/-- Linked-leaf strict successor query: descends to the leaf for `k` via `locateLeafR`, checks its
entries in memory, and if no key `> k` lies in that leaf follows the single `next` leaf handle
([Comer1979], Section 3, p. 130). -/
@[expose] def succR (fuel : ℕ) (k : α) (root : H) : NodeM α β H (Option (α × β)) :=
  match fuel with
  | 0 => pure none
  | fuel' + 1 => do
    match ← locateLeafR fuel' k root with
    | none => pure none
    | some (entries, next) =>
      match SortedAssoc.succ? k entries with
      | some p => pure (some p)
      | none =>
        match next with
        | none => pure none
        | some h =>
          match ← readNode h with
          | .leaf entries' _ => pure entries'.head?
          | .node _ _ => pure none

theorem countQueries_locateLeafR_le_fuel (s : Store α β H) (fuel : ℕ) (k : α) (root : H) :
    countQueries s (locateLeafR fuel k root) ≤ fuel :=
  countQueries_descent_le_fuel s (fun f => locateLeafR f k) (fun _ => rfl) (fun _ _ => rfl)
    fuel root

theorem countQueries_lookupR_le_fuel (s : Store α β H) (fuel : ℕ) (k : α) (root : H) :
    countQueries s (lookupR fuel k root) ≤ fuel := by
  have h := countQueries_locateLeafR_le_fuel s fuel k root
  simp only [lookupR, countQueries_bind]
  cases eval s (locateLeafR fuel k root) <;> dsimp only <;> simp only [countQueries_pure] <;> omega

theorem countQueries_succR_le_fuel (s : Store α β H) (fuel : ℕ) (k : α) (root : H) :
    countQueries s (succR fuel k root) ≤ fuel := by
  cases fuel with
  | zero => exact le_rfl
  | succ fuel' =>
    have h := countQueries_locateLeafR_le_fuel s fuel' k root
    simp only [succR, countQueries_bind]
    cases eval s (locateLeafR fuel' k root) with
    | none => dsimp only; simp only [countQueries_pure]; omega
    | some p =>
      dsimp only
      cases SortedAssoc.succ? k p.1 with
      | some _ => dsimp only; simp only [countQueries_pure]; omega
      | none =>
        dsimp only
        cases p.2 with
        | none => dsimp only; simp only [countQueries_pure]; omega
        | some nxt =>
          dsimp only
          simp only [countQueries_bind, countQueries_readNode, eval_readNode]
          cases s nxt <;> dsimp only <;> simp only [countQueries_pure] <;> omega

/-! ### Exact `lookupR` agreement and height bound -/

private theorem routeChild_lookup {s : Store α β H} {k : α} {f : H} {first : BPlusTree α β}
    {rs : List (PageBranch α H)} {rest : List (BPlusTree.Branch α β)} {fl : H} {after : Option H}
    (hbr : DenotesBranches s f first rs rest fl after) :
    ∃ c fl_c after_c, c ∈ (BPlusTree.node first rest).children ∧
      DenotesLinked s (routeChild k f rs) c fl_c after_c ∧
      BPlusTree.lookup k (.node first rest) = BPlusTree.lookup k c := by
  induction hbr using DenotesBranches.induction with
  | nil f first fl after hd =>
    exact ⟨first, fl, after, List.mem_cons_self, hd, BPlusTree.lookup_node_nil k first⟩
  | cons f first sep ch c rs rest fl fl_c after hdf _ ih =>
    simp only [routeChild, BPlusTree.lookup_node_cons]
    by_cases hle : sep ≤ k
    · obtain ⟨c', fl', after', hmem, hd', hlk⟩ := ih
      refine ⟨c', fl', after', ?_, by simpa only [hle, ↓reduceIte] using hd',
        by simpa only [hle, ↓reduceIte] using hlk⟩
      simp only [BPlusTree.children_node, List.map_cons, List.mem_cons] at hmem ⊢
      exact Or.inr hmem
    · exact ⟨first, fl, some fl_c, List.mem_cons_self,
        by simpa only [hle, ↓reduceIte] using hdf, by simp only [hle, ↓reduceIte]⟩

private theorem locateLeafR_lookup_spec {s : Store α β H} {fuel : ℕ} {k : α} {h fl : H}
    {after : Option H} {tr : BPlusTree α β} (hd : DenotesLinked s h tr fl after)
    (hf : tr.height ≤ fuel) :
    (∃ entries nxt, eval s (locateLeafR fuel k h) = some (entries, nxt) ∧
        Id.run (SortedAssoc.lookupM SortedAssoc.leI k entries) = BPlusTree.lookup k tr) ∧
      countQueries s (locateLeafR fuel k h) ≤ tr.height := by
  refine descent_spec_of_step (fun f => locateLeafR f k) (fun _ _ => rfl)
    (fun tr _ res q =>
      (∃ entries nxt, res = some (entries, nxt) ∧
        Id.run (SortedAssoc.lookupM SortedAssoc.leI k entries) = BPlusTree.lookup k tr) ∧
      q ≤ tr.height)
    (fun entries after => ⟨⟨entries, after, rfl, (BPlusTree.lookup_leaf k entries).symm⟩, le_rfl⟩)
    (fun _ first rest f rs _ _ hbr ih => ?_) hd hf
  obtain ⟨c, fl_c, after_c, hmem, hdc, hlk⟩ := routeChild_lookup (k := k) hbr
  obtain ⟨⟨entries, nxt, hev, hlke⟩, hq⟩ := ih c hmem fl_c after_c hdc
  have := BPlusTree.height_succ_le_of_mem_children hmem
  exact ⟨⟨entries, nxt, hev, hlke.trans hlk.symm⟩, by omega⟩

/-- `lookupR` evaluates to `BPlusTree.lookup` whenever `Denotes s root tr` and
`tr.height ≤ fuel`. -/
theorem eval_lookupR {s : Store α β H} {fuel : ℕ} {root : H} {tr : BPlusTree α β}
    (hd : Denotes s root tr) (hf : tr.height ≤ fuel) (k : α) :
    eval s (lookupR fuel k root) = BPlusTree.lookup k tr := by
  obtain ⟨_, hdl⟩ := hd
  obtain ⟨⟨entries, nxt, hev, hlk⟩, _⟩ := locateLeafR_lookup_spec (k := k) hdl hf
  simp only [lookupR, eval_bind, hev, eval_pure, hlk]

/-- `lookupR` reads at most `tr.height` pages when `Denotes s root tr` and `tr.height ≤ fuel`. -/
theorem countQueries_lookupR_le {s : Store α β H} {fuel : ℕ} {root : H} {tr : BPlusTree α β}
    (hd : Denotes s root tr) (hf : tr.height ≤ fuel) (k : α) :
    countQueries s (lookupR fuel k root) ≤ tr.height := by
  obtain ⟨_, hdl⟩ := hd
  obtain ⟨⟨entries, nxt, hev, _⟩, hq⟩ := locateLeafR_lookup_spec (k := k) hdl hf
  simp only [lookupR, countQueries_bind, hev, countQueries_pure, Nat.add_zero]
  exact hq

/-- On a well-formed B+-tree, `lookupR` reads at most `Nat.log t tr.size + 1` pages. -/
theorem countQueries_lookupR_le_log {t : ℕ} {s : Store α β H} {fuel : ℕ} {root : H}
    {tr : BPlusTree α β} (hwf : BPlusTree.IsWF t tr) (hd : Denotes s root tr)
    (hf : tr.height ≤ fuel) (k : α) :
    countQueries s (lookupR fuel k root) ≤ Nat.log t tr.size + 1 :=
  (countQueries_lookupR_le hd hf k).trans hwf.height_le_log

/-! ### Leaf-partition invariant for `routeChild` and `locateLeafR` -/

private theorem routeChild_search {t : ℕ} {s : Store α β H} {k : α} {f : H} {first : BPlusTree α β}
    {rs : List (PageBranch α H)} {rest : List (BPlusTree.Branch α β)} {fl : H} {after : Option H}
    (hbr : DenotesBranches s f first rs rest fl after)
    (hsi : BPlusTree.SearchInvariant t (.node first rest)) :
    ∃ c fl_c after_c pre post,
      c ∈ (BPlusTree.node first rest).children ∧
      DenotesLinked s (routeChild k f rs) c fl_c after_c ∧
      BPlusTree.SearchInvariant t c ∧
      (BPlusTree.node first rest).leaves = pre ++ c.leaves ++ post ∧
      LeafChain s after_c post after ∧
      (∀ p ∈ pre.flatten, p.1 < k) ∧
      (∀ p ∈ post.flatten, k < p.1) ∧
      (∀ l ∈ post, t - 1 ≤ l.length) := by
  induction hbr using DenotesBranches.induction with
  | nil f first fl after hd =>
    refine ⟨first, fl, after, [], [], List.mem_cons_self, hd, hsi.child List.mem_cons_self,
      by simp only [BPlusTree.leaves_node, BPlusTree.leavesRest_nil, List.nil_append,
        List.append_nil],
      rfl, by simp, by simp, by simp⟩
  | cons f first sep ch c rs rest fl fl_c after hdf hdr ih =>
    have hlt : ∀ p ∈ first.toList, p.1 < sep :=
      fun _ hp => hsi.separated.lt_of_mem_first (e := (sep, c)) List.mem_cons_self hp
    have hc_occ := hsi.occupied c (by simp)
    have hge : ∀ p ∈ (BPlusTree.node c rest).toList, sep ≤ p.1 :=
      fun _ hp => hsi.separated.le_of_mem_tail hsi.sorted (hc_occ.size_pos hsi.two_le) hp
    simp only [routeChild]
    by_cases hle : sep ≤ k
    · obtain ⟨c', fl', after', pre', post', hmem, hd', hsi', hlv, hlc, hpre, hpost, hlen⟩ :=
        ih hsi.tail
      refine ⟨c', fl', after', first.leaves ++ pre', post', ?_,
        by simpa only [hle, ↓reduceIte] using hd', hsi', ?_, hlc, ?_, hpost, hlen⟩
      · simp only [BPlusTree.children_node, List.map_cons, List.mem_cons] at hmem ⊢
        exact Or.inr hmem
      · rw [BPlusTree.leaves_node, BPlusTree.leavesRest_cons, ← BPlusTree.leaves_node, hlv,
          List.append_assoc, List.append_assoc, List.append_assoc]
      · exact fun p hp =>
          (List.mem_append.mp (List.flatten_append ▸ hp)).elim
            (fun h => (hlt p h).trans_le hle) (hpre p)
    · refine ⟨first, fl, some fl_c, [], (BPlusTree.node c rest).leaves, List.mem_cons_self,
        by simpa only [hle, ↓reduceIte] using hdf, hsi.child List.mem_cons_self, ?_,
        hdr.leafChain, by simp, ?_, ?_⟩
      · rw [BPlusTree.leaves_node, BPlusTree.leavesRest_cons, ← BPlusTree.leaves_node,
          List.nil_append]
      · exact fun p hp => (not_le.mp hle).trans_le (hge p hp)
      · intro l hl
        simp only [BPlusTree.leaves_node, BPlusTree.leavesRest_eq_flatMap, List.mem_append,
          List.mem_flatMap] at hl
        rcases hl with hl | ⟨e, he, hl⟩
        · exact hc_occ.le_length_of_mem_leaves l hl
        · exact (hsi.occupied e.child (by
            simp only [BPlusTree.children_node, List.map_cons, List.mem_cons, List.mem_map]
            exact Or.inr (Or.inr ⟨e, he, rfl⟩))).le_length_of_mem_leaves l hl

/-- Full leaf-partition specification of `locateLeafR`: under `DenotesLinked` and
`SearchInvariant`, descending for `k` terminates in `≤ tr.height` page reads at a leaf splitting
`tr.leaves = pre ++ entries :: post`, where all keys in `pre` are `< k`, all keys in `post` are
`> k`, `post` forms a `LeafChain` from `nxt` to `after`, and every leaf in `post` has at least
`t - 1` entries. -/
theorem locateLeafR_spec {t : ℕ} {s : Store α β H} {fuel : ℕ} {k : α} {h fl : H}
    {after : Option H} {tr : BPlusTree α β} (hd : DenotesLinked s h tr fl after)
    (hsi : BPlusTree.SearchInvariant t tr) (hf : tr.height ≤ fuel) :
    (∃ entries nxt pre post,
        eval s (locateLeafR fuel k h) = some (entries, nxt) ∧
        tr.leaves = pre ++ entries :: post ∧
        LeafChain s nxt post after ∧
        (∀ p ∈ pre.flatten, p.1 < k) ∧
        (∀ p ∈ post.flatten, k < p.1) ∧
        (∀ l ∈ post, t - 1 ≤ l.length)) ∧
      countQueries s (locateLeafR fuel k h) ≤ tr.height := by
  refine descent_spec_of_step (fun f => locateLeafR f k) (fun _ _ => rfl)
    (fun tr after res q => BPlusTree.SearchInvariant t tr →
      (∃ entries nxt pre post, res = some (entries, nxt) ∧
        tr.leaves = pre ++ entries :: post ∧ LeafChain s nxt post after ∧
        (∀ p ∈ pre.flatten, p.1 < k) ∧ (∀ p ∈ post.flatten, k < p.1) ∧
        (∀ l ∈ post, t - 1 ≤ l.length)) ∧ q ≤ tr.height)
    (fun entries after _ =>
      ⟨⟨entries, after, [], [], rfl, rfl, rfl, by simp, by simp, by simp⟩, le_rfl⟩)
    (fun _ first rest f rs _ _ hbr ih hsi => ?_) hd hf hsi
  obtain ⟨c, fl_c, after_c, pre₁, post₁, hmem, hdc, hsi_c, hlv₁, hlc₁, hpre₁, hpost₁, hlen₁⟩ :=
    routeChild_search (k := k) hbr hsi
  obtain ⟨⟨entries, nxt, pre₂, post₂, hev, hlv₂, hlc₂, hpre₂, hpost₂, hlen₂⟩, hq⟩ :=
    ih c hmem fl_c after_c hdc hsi_c
  have := BPlusTree.height_succ_le_of_mem_children hmem
  refine ⟨⟨entries, nxt, pre₁ ++ pre₂, post₂ ++ post₁, hev, ?_, hlc₂.append hlc₁, ?_, ?_, ?_⟩,
    by omega⟩
  · simp only [hlv₁, hlv₂, List.append_assoc, List.cons_append]
  · exact fun p hp => (List.mem_append.mp (List.flatten_append ▸ hp)).elim (hpre₁ p) (hpre₂ p)
  · exact fun p hp => (List.mem_append.mp (List.flatten_append ▸ hp)).elim (hpost₂ p) (hpost₁ p)
  · exact fun l hl => (List.mem_append.mp hl).elim (hlen₂ l) (hlen₁ l)

/-! ### Exact linked-leaf `succR` agreement and `height + 1` bound -/

private theorem succR_spec {t : ℕ} {s : Store α β H} {fuel : ℕ} {root : H} {tr : BPlusTree α β}
    (hwf : BPlusTree.IsWF t tr) (hd : Denotes s root tr) (hf : tr.height + 1 ≤ fuel) (k : α) :
    eval s (succR fuel k root) = BPlusTree.succ? k tr ∧
      countQueries s (succR fuel k root) ≤ tr.height + 1 := by
  obtain ⟨fl, hdl⟩ := hd
  cases fuel with
  | zero => omega
  | succ fuel' =>
    obtain ⟨⟨entries, nxt, pre, post, hev, hlv, hlc, hpre, hpost, hlen⟩, hq⟩ :=
      locateLeafR_spec (fuel := fuel') (k := k) hdl hwf.searchInvariant (by omega)
    have hto : tr.toList = pre.flatten ++ (entries ++ post.flatten) := by
      simp only [BPlusTree.toList, hlv, List.flatten_append, List.flatten_cons]
    have hsucc_eq : BPlusTree.succ? k tr =
        (SortedAssoc.succ? k entries).or (SortedAssoc.succ? k post.flatten) := by
      rw [BPlusTree.succ?_eq hwf, hto, SortedAssoc.succ?_append, SortedAssoc.succ?_append,
        SortedAssoc.succ?_eq_none_iff.mpr fun p hp => (hpre p hp).le, Option.none_or]
    have hsucc_post : SortedAssoc.succ? k post.flatten = post.flatten.head? := by
      rw [SortedAssoc.succ?_def, List.filter_eq_self.mpr fun p hp => by simpa using hpost p hp]
    simp only [succR, eval_bind, countQueries_bind, hev]
    cases hs : SortedAssoc.succ? k entries with
    | some p =>
      simp only [eval_pure, countQueries_pure, hsucc_eq, hs, Option.some_or]
      exact ⟨trivial, by omega⟩
    | none =>
      cases post with
      | nil =>
        have hnxt : nxt = none := hlc
        simp only [hnxt, eval_pure, countQueries_pure, hsucc_eq, hs, Option.none_or,
          List.flatten_nil, SortedAssoc.succ?_nil]
        exact ⟨trivial, by omega⟩
      | cons entries' rest =>
        cases nxt with
        | none => exact hlc.elim
        | some h' =>
          obtain ⟨_, hsh', _⟩ := hlc
          have hne : entries' ≠ [] := by
            have := hlen entries' List.mem_cons_self
            have := hwf.two_le
            exact List.ne_nil_of_length_pos (by omega)
          rw [hsucc_eq, hs, Option.none_or, hsucc_post, List.flatten_cons,
            List.head?_append_of_ne_nil _ hne]
          simp only [eval_bind, countQueries_bind, eval_readNode, countQueries_readNode, hsh',
            eval_pure, countQueries_pure]
          exact ⟨trivial, by omega⟩

/-- On a well-formed B+-tree, `succR` evaluates to `BPlusTree.succ?` whenever `Denotes s root tr`
and `tr.height + 1 ≤ fuel`. -/
theorem eval_succR {t : ℕ} {s : Store α β H} {fuel : ℕ} {root : H} {tr : BPlusTree α β}
    (hwf : BPlusTree.IsWF t tr) (hd : Denotes s root tr) (hf : tr.height + 1 ≤ fuel) (k : α) :
    eval s (succR fuel k root) = BPlusTree.succ? k tr :=
  (succR_spec hwf hd hf k).1

/-- On a well-formed B+-tree, linked-leaf `succR` reads at most `tr.height + 1` pages (at most
one sibling leaf page beyond the root-to-leaf descent; [Comer1979], Section 3, p. 130). -/
theorem countQueries_succR_le {t : ℕ} {s : Store α β H} {fuel : ℕ} {root : H} {tr : BPlusTree α β}
    (hwf : BPlusTree.IsWF t tr) (hd : Denotes s root tr) (hf : tr.height + 1 ≤ fuel) (k : α) :
    countQueries s (succR fuel k root) ≤ tr.height + 1 :=
  (succR_spec hwf hd hf k).2

/-- On a well-formed B+-tree, linked-leaf `succR` reads at most `Nat.log t tr.size + 2` pages. -/
theorem countQueries_succR_le_log {t : ℕ} {s : Store α β H} {fuel : ℕ} {root : H}
    {tr : BPlusTree α β} (hwf : BPlusTree.IsWF t tr) (hd : Denotes s root tr)
    (hf : tr.height + 1 ≤ fuel) (k : α) :
    countQueries s (succR fuel k root) ≤ Nat.log t tr.size + 2 :=
  (countQueries_succR_le hwf hd hf k).trans (by have := hwf.height_le_log; omega)

/-! ### Strict predecessor without backward links -/

/-- Find the greatest entry strictly below `k`. Each passed separator replaces the saved
fallback handle with the child just before it. Only a miss in the destination leaf spends
the remaining fuel on a rightmost descent from that handle. -/
@[expose] def predR (fuel : ℕ) (k : α) (root : H) : NodeM α β H (Option (α × β)) :=
  go fuel root none
where
  /-- Last child skipped by the same separator scan as `routeChild`, or the inherited handle. -/
  previous (first : H) (prev : Option H) : List (PageBranch α H) → Option H
    | [] => prev
    | ⟨sep, ch⟩ :: rs => if sep ≤ k then previous ch (some first) rs else prev
  /-- Read the saved subtree only after exhausting local candidates. -/
  fallback (n : ℕ) : Option H → NodeM α β H (Option (α × β))
    | none => pure none
    | some h => maxR n h
  /-- Descend with a single saved handle. -/
  go : ℕ → H → Option H → NodeM α β H (Option (α × β))
    | 0, _, _ => pure none
    | n + 1, h, prev => do
      match ← readNode h with
      | .leaf entries _ =>
        match Id.run (SortedAssoc.predM SortedAssoc.leI k entries) with
        | some p => pure (some p)
        | none => fallback n prev
      | .node first rest => go n (routeChild k first rest) (previous first prev rest)

/-- Even on cyclic stores, a page read consumes one unit of fuel. -/
theorem countQueries_predR_le_fuel (s : Store α β H) (fuel : ℕ) (k : α) (root : H) :
    countQueries s (predR fuel k root) ≤ fuel := by
  suffices ∀ prev, countQueries s (predR.go k fuel root prev) ≤ fuel from this none
  induction fuel generalizing root with
  | zero => exact fun _ => le_rfl
  | succ n ih =>
    intro prev
    rw [predR.go, countQueries_bind, countQueries_readNode, eval_readNode, Nat.add_comm]
    apply Nat.succ_le_succ
    cases s root with
    | node first rest => exact ih _ _
    | leaf entries next =>
      dsimp only
      split
      · exact Nat.zero_le _
      · cases prev with
        | none => exact Nat.zero_le _
        | some h => exact countQueries_maxR_le_fuel s n h

/-- Reserve `b` reads for the possible rightmost descent. -/
private def Backup (s : Store α β H) (b : ℕ) (prev : Option H) (p : Option (α × β)) : Prop :=
  ∀ n, b ≤ n → eval s (predR.fallback n prev) = p ∧
    countQueries s (predR.fallback n prev) ≤ b

/-- The saved handle's cost is structural. Only the equation for its value needs occupancy:
the new sibling has a maximum and so it supersedes any older fallback. -/
private theorem previous_spec {b : ℕ} {s : Store α β H} {k : α} {f : H}
    {first : BPlusTree α β} {rs : List (PageBranch α H)} {rest : List (BPlusTree.Branch α β)}
    {fl : H} {after prev : Option H} {p : Option (α × β)}
    (hbr : DenotesBranches s f first rs rest fl after)
    (hb : ∀ c ∈ (BPlusTree.node first rest).children, c.height ≤ b)
    (hp : Backup s b prev p) :
    ∃ c fl' after' p', c ∈ (BPlusTree.node first rest).children ∧
      DenotesLinked s (routeChild k f rs) c fl' after' ∧
      Backup s b (predR.previous k f prev rs) p' ∧
      ∀ {t}, BPlusTree.SearchInvariant t (.node first rest) →
        (BPlusTree.pred? k c).or p' = (BPlusTree.pred? k (.node first rest)).or p := by
  induction hbr using DenotesBranches.induction generalizing prev p with
  | nil f first fl after hd =>
    exact ⟨first, fl, after, p, List.mem_cons_self, hd, hp, by simp⟩
  | cons f first sep ch c rs rest fl fl_c after hdf _ ih =>
    simp only [routeChild, predR.previous, BPlusTree.pred?_node_cons]
    split
    · have hfirst := hb first List.mem_cons_self
      have hmax : Backup s b (some f) (BPlusTree.max? first) := by
        intro n hn
        obtain ⟨he, hq⟩ := maxR_spec_linked hdf (hfirst.trans hn)
        exact ⟨he, hq.trans hfirst⟩
      have hmem : ∀ d ∈ (BPlusTree.node c rest).children,
          d ∈ (BPlusTree.node first ((sep, c) :: rest)).children :=
        fun _ hd => List.mem_cons_of_mem _ hd
      obtain ⟨d, fl', after', p', hd, hdl, hp', he⟩ :=
        ih (fun d hd => hb d (hmem d hd)) hmax
      refine ⟨d, fl', after', p', hmem d hd, hdl, hp', ?_⟩
      intro t hs
      have ho := hs.occupied first List.mem_cons_self
      rw [he hs.tail, Option.or_assoc, ho.max?_eq hs.two_le,
        List.getLast?_eq_getLast_of_ne_nil (ho.toList_ne_nil hs.two_le), Option.some_or]
    · exact ⟨first, fl, some fl_c, p, List.mem_cons_self, hdf, hp, fun _ => rfl⟩

private theorem predR_go_spec {b fuel : ℕ} {s : Store α β H} {k : α} {root fl : H}
    {tr : BPlusTree α β} {after prev : Option H} {p : Option (α × β)}
    (hd : DenotesLinked s root tr fl after)
    (hb : tr.height ≤ b + 1) (hf : tr.height + b ≤ fuel) (hp : Backup s b prev p) :
    (∀ {t}, BPlusTree.SearchInvariant t tr →
      eval s (predR.go k fuel root prev) = (BPlusTree.pred? k tr).or p) ∧
    countQueries s (predR.go k fuel root prev) ≤ tr.height + b := by
  induction fuel generalizing tr root fl after prev p with
  | zero => have := tr.height_pos; lia
  | succ n ih =>
    rw [predR.go, eval_bind, countQueries_bind, countQueries_readNode, eval_readNode]
    cases tr with
    | leaf entries =>
      obtain ⟨h, _⟩ := (denotesLinked_leaf_iff ..).mp hd
      rw [h, BPlusTree.pred?_leaf, BPlusTree.height_leaf]
      have ⟨he, hq⟩ := hp n (by rw [BPlusTree.height_leaf] at hf; lia)
      dsimp only
      cases Id.run (SortedAssoc.predM SortedAssoc.leI k entries) with
      | some _ => exact ⟨fun _ => rfl, Nat.add_le_add_left (Nat.zero_le _) _⟩
      | none => exact ⟨fun _ => he, Nat.add_le_add_left hq _⟩
    | node first rest =>
      obtain ⟨f, rs, h, hbr⟩ := (denotesLinked_node_iff ..).mp hd
      have hchild (c) (hc : c ∈ (BPlusTree.node first rest).children) : c.height ≤ b := by
        have := BPlusTree.height_succ_le_of_mem_children hc
        lia
      obtain ⟨c, fl', after', p', hc, hdc, hp', he⟩ := previous_spec (k := k) hbr hchild hp
      have := BPlusTree.height_succ_le_of_mem_children hc
      obtain ⟨he', hq⟩ := ih hdc (by lia) (by lia) hp'
      rw [h]
      exact ⟨fun hs => (he' (hs.child hc)).trans (he hs), by dsimp only; lia⟩

private theorem predR_spec {fuel : ℕ} {s : Store α β H} {root : H} {tr : BPlusTree α β}
    (hd : Denotes s root tr) (hf : 2 * tr.height - 1 ≤ fuel) (k : α) :
    (∀ {t}, BPlusTree.SearchInvariant t tr → eval s (predR fuel k root) = BPlusTree.pred? k tr) ∧
    countQueries s (predR fuel k root) ≤ 2 * tr.height - 1 := by
  obtain ⟨_, hdl⟩ := hd
  have := tr.height_pos
  obtain ⟨he, hq⟩ := predR_go_spec (k := k) (fuel := fuel) (b := tr.height - 1)
    (prev := none) (p := none) hdl (by lia) (by lia)
    (fun _ _ => ⟨rfl, Nat.zero_le _⟩)
  exact ⟨fun hs => (he hs).trans Option.or_none, hq.trans (by lia)⟩

/-- Strict predecessor agrees with the functional query given enough fuel for both paths. -/
theorem eval_predR {t fuel : ℕ} {s : Store α β H} {root : H} {tr : BPlusTree α β}
    (hwf : BPlusTree.IsWF t tr) (hd : Denotes s root tr)
    (hf : 2 * tr.height - 1 ≤ fuel) (k : α) :
    eval s (predR fuel k root) = BPlusTree.pred? k tr :=
  (predR_spec hd hf k).1 hwf.searchInvariant

/-- A represented tree costs at most one search path plus a rightmost descent below the
root, even when unbalanced, unordered or containing empty child pages. -/
theorem countQueries_predR_le {s : Store α β H} {root : H} {tr : BPlusTree α β}
    (hd : Denotes s root tr) (fuel : ℕ) (k : α) :
    countQueries s (predR fuel k root) ≤ 2 * tr.height - 1 :=
  (le_total fuel (2 * tr.height - 1)).elim
    (fun h => (countQueries_predR_le_fuel s fuel k root).trans h)
    (fun h => (predR_spec hd h k).2)

/-- On a well-formed B+-tree, predecessor reads at most `2 * Nat.log t tr.size + 1` pages. -/
theorem countQueries_predR_le_log {t : ℕ} {s : Store α β H} {root : H}
    {tr : BPlusTree α β} (hwf : BPlusTree.IsWF t tr) (hd : Denotes s root tr)
    (fuel : ℕ) (k : α) :
    countQueries s (predR fuel k root) ≤ 2 * Nat.log t tr.size + 1 :=
  (countQueries_predR_le hd fuel k).trans (by have := hwf.height_le_log; lia)

end OrderedQueries

end Cslib.DataStructure.BPlusTree.NodeAccess
