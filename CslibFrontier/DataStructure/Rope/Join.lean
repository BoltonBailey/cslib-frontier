/-
Copyright (c) 2026 Paulo Matos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Paulo Matos
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Rope.Balance

/-!
# Ropes: join

`Rope.join l r` concatenates two ropes. When one side is more than one level taller, it descends
the facing spine of the taller rope until the heights differ by at most one, makes a node there,
and rebuilds the spine with `Rope.balanceNode` on the way back up. This is the AVL join of
[Blelloch, Ferizovic and Sun][BlellochFerizovicSun2016], Figure 2, without the middle key.
The descents are the helpers `Rope.joinRight` and `Rope.joinLeft`, which are public only because
the exposed `join` calls them.
Join never merges, splits or copies a leaf, so the leaf chunks of the result are those of `l`
followed by those of `r`.

For well-formed inputs the result is well-formed and its height is between
`max l.height r.height` and one more. When one side is `empty`, the result is the other side.

`Rope α` has an `Append` instance given by `join`, so `l ++ r` is `join l r`.

## Main definitions

* `Rope.join`: concatenation of two ropes.

## Main results

* `Rope.toList_join`, `Rope.chunks_join`: join represents the concatenation and keeps the leaf
  chunks, with no hypotheses.
* `Rope.isWF_join`, `Rope.length_join`, `Rope.height_join`: well-formedness, length and the height
  effect of join.
* `Rope.join_eq_mkNode`: join is `mkNode` when the heights differ by at most one.

## References

* [G. E. Blelloch, D. Ferizovic and Y. Sun, *Just Join for Parallel Ordered
  Sets*][BlellochFerizovicSun2016]
-/

public section

universe u

namespace Cslib.DataStructure.Rope

variable {α : Type u}

/-- Join when `l` is the taller side: descend the right spine of `l` while `l` is more than one
level taller than `r`, then rebuild with `balanceNode`. -/
@[expose] def joinRight (l r : Rope α) : Rope α :=
  match l with
  | .node _ h ll lr => if r.height + 1 < h then balanceNode ll (joinRight lr r) else mkNode l r
  | l => mkNode l r

/-- Join when `r` is the taller side: the mirror image of `joinRight`, descending the left spine
of `r`. -/
@[expose] def joinLeft (l r : Rope α) : Rope α :=
  match r with
  | .node _ h rl rr => if l.height + 1 < h then balanceNode (joinLeft l rl) rr else mkNode l r
  | r => mkNode l r

/-- The concatenation of two ropes. An empty side is dropped. Otherwise the taller side's spine is
descended until the heights differ by at most one. -/
@[expose] def join : Rope α → Rope α → Rope α
  | .empty, r => r
  | l, .empty => l
  | l, r =>
    if r.height + 1 < l.height then joinRight l r
    else if l.height + 1 < r.height then joinLeft l r
    else mkNode l r

instance : Append (Rope α) := ⟨join⟩

@[simp] theorem append_eq_join (l r : Rope α) : l ++ r = join l r := rfl

@[simp] theorem join_empty_left (r : Rope α) : join .empty r = r := rfl

@[simp] theorem join_empty_right (l : Rope α) : join l .empty = l := by
  cases l <;> rfl

private theorem join_of_isEmpty_eq_false {l r : Rope α} (hl : l.isEmpty = false)
    (hr : r.isEmpty = false) :
    join l r = if r.height + 1 < l.height then joinRight l r
      else if l.height + 1 < r.height then joinLeft l r else mkNode l r := by
  cases l <;> cases r <;> simp_all [join]

/-- Join makes a plain node when the heights already differ by at most one. -/
theorem join_eq_mkNode {l r : Rope α} (h₁ : l.height ≤ r.height + 1)
    (h₂ : r.height ≤ l.height + 1) : join l r = mkNode l r := by
  cases hl : l.isEmpty
  · cases hr : r.isEmpty
    · rw [join_of_isEmpty_eq_false hl hr]
      simp only [show ¬r.height + 1 < l.height by omega, show ¬l.height + 1 < r.height by omega,
        ↓reduceIte]
    · simp [isEmpty_iff.1 hr]
  · simp [isEmpty_iff.1 hl]

/-! ### The leaf chunks and the list model -/

private theorem chunks_joinRight (l r : Rope α) :
    (joinRight l r).chunks = l.chunks ++ r.chunks := by
  induction l with
  | node n h ll lr _ ih =>
    unfold joinRight
    split <;> simp [ih]
  | _ => simp [joinRight]

private theorem chunks_joinLeft (l r : Rope α) :
    (joinLeft l r).chunks = l.chunks ++ r.chunks := by
  induction r with
  | node n h rl rr ih _ =>
    unfold joinLeft
    split <;> simp [ih]
  | _ => simp [joinLeft]

/-- Join keeps the leaf chunks of its arguments, in order: it never merges, splits or copies a
leaf. -/
@[simp] theorem chunks_join (l r : Rope α) : (join l r).chunks = l.chunks ++ r.chunks := by
  unfold join
  split
  · simp
  · simp
  · split
    · exact chunks_joinRight _ _
    · split
      · exact chunks_joinLeft _ _
      · simp

/-- Join represents the concatenation of its arguments, with no hypotheses. -/
@[simp] theorem toList_join (l r : Rope α) : (join l r).toList = l.toList ++ r.toList := by
  simp [← flatten_chunks]

/-! ### Well-formedness and the height effect -/

variable {B : ℕ}

private theorem joinRight_spec {l r : Rope α} (hl : IsWF B l) (hr : IsWF B r)
    (hr0 : r.isEmpty = false) (hh : r.height ≤ l.height) :
    IsWF B (joinRight l r) ∧ (joinRight l r).isEmpty = false ∧
      l.height ≤ (joinRight l r).height ∧ (joinRight l r).height ≤ l.height + 1 := by
  induction l with
  | empty =>
    simp only [height_empty, Nat.le_zero] at hh
    simpa [joinRight, hr0, hh] using hr
  | leaf xs =>
    simp only [height_leaf, Nat.le_zero] at hh
    refine ⟨isWF_mkNode hl hr (by simp [hh]) (by simp [hh]), by simp [joinRight], ?_⟩
    simp [joinRight, height_mkNode (isEmpty_leaf xs) hr0, hh]
  | node n h ll lr _ ih =>
    obtain ⟨hll, hlr, hll0, hlr0, -, rfl, h₁, h₂⟩ := isWF_node_iff.1 hl
    simp only [height_node] at hh ⊢
    unfold joinRight
    split
    · obtain ⟨wt, et, ht₁, ht₂⟩ := ih hlr (by omega)
      have ⟨g₁, g₂⟩ := height_balanceNode hll wt (by omega) (by omega)
      refine ⟨isWF_balanceNode hll wt (by omega) (by omega), ?_, ?_, by omega⟩
      · simp [hll0]
      · by_cases hd : ll.height + 1 < (joinRight lr r).height
        · omega
        · rw [balanceNode_eq_mkNode (by omega) (by omega), height_mkNode hll0 et]
          omega
    · refine ⟨isWF_mkNode hl hr (by simp; omega) (by simp; omega), by simp, ?_⟩
      rw [height_mkNode rfl hr0, height_node]
      omega

private theorem joinLeft_spec {l r : Rope α} (hl : IsWF B l) (hr : IsWF B r)
    (hl0 : l.isEmpty = false) (hh : l.height ≤ r.height) :
    IsWF B (joinLeft l r) ∧ (joinLeft l r).isEmpty = false ∧
      r.height ≤ (joinLeft l r).height ∧ (joinLeft l r).height ≤ r.height + 1 := by
  induction r with
  | empty =>
    simp only [height_empty, Nat.le_zero] at hh
    simpa [joinLeft, hl0, hh] using hl
  | leaf xs =>
    simp only [height_leaf, Nat.le_zero] at hh
    refine ⟨isWF_mkNode hl hr (by simp [hh]) (by simp [hh]), by simp [joinLeft, hl0], ?_⟩
    simp [joinLeft, height_mkNode hl0 (isEmpty_leaf xs), hh]
  | node n h rl rr ih _ =>
    obtain ⟨hrl, hrr, hrl0, hrr0, -, rfl, h₁, h₂⟩ := isWF_node_iff.1 hr
    simp only [height_node] at hh ⊢
    unfold joinLeft
    split
    · obtain ⟨wt, et, ht₁, ht₂⟩ := ih hrl (by omega)
      have ⟨g₁, g₂⟩ := height_balanceNode wt hrr (by omega) (by omega)
      refine ⟨isWF_balanceNode wt hrr (by omega) (by omega), ?_, ?_, by omega⟩
      · simp [hrr0]
      · by_cases hd : rr.height + 1 < (joinLeft l rl).height
        · omega
        · rw [balanceNode_eq_mkNode (by omega) (by omega), height_mkNode et hrr0]
          omega
    · refine ⟨isWF_mkNode hl hr (by simp; omega) (by simp; omega), by simp [hl0], ?_⟩
      rw [height_mkNode hl0 rfl, height_node]
      omega

private theorem join_spec {l r : Rope α} (hl : IsWF B l) (hr : IsWF B r) :
    IsWF B (join l r) ∧ max l.height r.height ≤ (join l r).height ∧
      (join l r).height ≤ max l.height r.height + 1 := by
  cases hl0 : l.isEmpty
  · cases hr0 : r.isEmpty
    · rw [join_of_isEmpty_eq_false hl0 hr0]
      split
      · obtain ⟨w, -, g₁, g₂⟩ := joinRight_spec hl hr hr0 (by omega)
        exact ⟨w, by omega, by omega⟩
      · split
        · obtain ⟨w, -, g₁, g₂⟩ := joinLeft_spec hl hr hl0 (by omega)
          exact ⟨w, by omega, by omega⟩
        · refine ⟨isWF_mkNode hl hr (by omega) (by omega), ?_⟩
          rw [height_mkNode hl0 hr0]
          omega
    · obtain rfl := isEmpty_iff.1 hr0
      simpa using hl
  · obtain rfl := isEmpty_iff.1 hl0
    simpa using hr

/-- Join of well-formed ropes is well-formed. -/
theorem isWF_join {l r : Rope α} (hl : IsWF B l) (hr : IsWF B r) : IsWF B (join l r) :=
  (join_spec hl hr).1

/-- The height of a join is between `max l.height r.height` and one more. When one side is
`empty`, the result is the other side, so the lower bound is an equality. -/
theorem height_join {l r : Rope α} (hl : IsWF B l) (hr : IsWF B r) :
    max l.height r.height ≤ (join l r).height ∧ (join l r).height ≤ max l.height r.height + 1 :=
  (join_spec hl hr).2

/-- The length of a join is the sum of the lengths. -/
theorem length_join {l r : Rope α} (hl : IsWF B l) (hr : IsWF B r) :
    (join l r).length = l.length + r.length := by
  rw [length_eq_length_toList (isWF_join hl hr).cacheCorrect, toList_join, List.length_append,
    ← length_eq_length_toList hl.cacheCorrect, ← length_eq_length_toList hr.cacheCorrect]

end Cslib.DataStructure.Rope
