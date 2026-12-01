/-
Copyright (c) 2026 Paulo Matos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Paulo Matos
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Rope.Join

/-!
# Ropes: positional split

`Rope.splitAt t i` splits `t` into the ropes for the first `i` elements and the rest. It descends
the one root-to-leaf path that leads to position `i`, cuts at most one leaf, and rebuilds both
sides with `Rope.join` on the way back up. An empty half of the cut leaf is `empty`, so leaves
stay non-empty.

This adapts the split of [Blelloch, Ferizovic and Sun][BlellochFerizovicSun2016], Figure 1 and
Section 4. The paper splits a search tree at a key and also returns whether the key is present.
Here the split is at a position, and it cuts a leaf chunk instead of removing a key.

The outputs represent `t.toList.take i` and `t.toList.drop i`. For a well-formed `t`, both are
well-formed, their lengths are `min i t.length` and `t.length - i`, and neither is taller than `t`.
At the ends the result is the input tree itself: a split at `0` is `(empty, t)`, and a split at
or past the length is `(t, empty)`. These are equalities of trees. The descent and the joins still
run, and no bound on their work is proved here.

## Main definitions

* `Rope.splitAt`: the split at element index `i`.

## Main results

* `Rope.toList_splitAt`: the outputs represent `take` and `drop` of the model.
* `Rope.toList_splitAt_append`: joining the outputs gives back the original list.
* `Rope.isWF_splitAt`, `Rope.length_splitAt`, `Rope.height_splitAt_le`: well-formedness, lengths
  and heights of the outputs.
* `Rope.splitAt_zero`, `Rope.splitAt_of_length_le`: the splits at the ends.

## References

* [G. E. Blelloch, D. Ferizovic and Y. Sun, *Just Join for Parallel Ordered
  Sets*][BlellochFerizovicSun2016]
-/

public section

universe u

namespace Cslib.DataStructure.Rope

variable {α : Type u}

/-- The ropes for the first `i` elements of `t` and for the rest. A cut leaf becomes `take` and
`drop` of its chunk, with an empty half as `empty`. The other side of each node on the path is
joined back on with `join`. -/
@[expose] def splitAt : Rope α → ℕ → Rope α × Rope α
  | .empty, _ => (.empty, .empty)
  | .leaf xs, i =>
    (if i = 0 then .empty else .leaf (xs.take i),
      if xs.length ≤ i then .empty else .leaf (xs.drop i))
  | .node _ _ l r, i =>
    if i < l.length then
      let s := splitAt l i
      (s.1, join s.2 r)
    else
      let s := splitAt r (i - l.length)
      (join l s.1, s.2)

/-! ### The list model -/

/-- The outputs of a split represent `take` and `drop` of the model. -/
theorem toList_splitAt {t : Rope α} (hc : CacheCorrect t) (i : ℕ) :
    (splitAt t i).1.toList = t.toList.take i ∧ (splitAt t i).2.toList = t.toList.drop i := by
  induction t generalizing i with
  | empty => simp [splitAt]
  | leaf xs =>
    constructor
    · by_cases hi : i = 0 <;> simp [splitAt, hi]
    · by_cases hi : xs.length ≤ i <;> simp [splitAt, hi]
  | node n h l r ihl ihr =>
    obtain ⟨hcl, hcr, -, -⟩ := hc
    have hl := length_eq_length_toList hcl
    simp only [splitAt, toList_node]
    split
    · obtain ⟨h₁, h₂⟩ := ihl hcl i
      rw [hl] at *
      refine ⟨?_, ?_⟩
      · simp [h₁, List.take_append_of_le_length (Nat.le_of_lt ‹_›)]
      · simp [h₂, List.drop_append_of_le_length (Nat.le_of_lt ‹_›)]
    · obtain ⟨h₁, h₂⟩ := ihr hcr (i - l.length)
      rw [hl] at *
      refine ⟨?_, ?_⟩
      · simp [h₁, List.take_append, List.take_of_length_le (Nat.le_of_not_lt ‹_›)]
      · simp [h₂, List.drop_append, List.drop_eq_nil_of_le (Nat.le_of_not_lt ‹_›)]

/-- Joining the outputs of a split gives back the original list. -/
theorem toList_splitAt_append {t : Rope α} (hc : CacheCorrect t) (i : ℕ) :
    ((splitAt t i).1 ++ (splitAt t i).2).toList = t.toList := by
  simp [(toList_splitAt hc i).1, (toList_splitAt hc i).2]

/-! ### Well-formedness, lengths and heights -/

variable {B : ℕ}

private theorem splitAt_spec {t : Rope α} (hw : IsWF B t) (i : ℕ) :
    IsWF B (splitAt t i).1 ∧ IsWF B (splitAt t i).2 ∧
      (splitAt t i).1.height ≤ t.height ∧ (splitAt t i).2.height ≤ t.height := by
  induction t generalizing i with
  | empty => simp [splitAt]
  | leaf xs =>
    obtain ⟨h₀, hB⟩ := isWF_leaf_iff.1 hw
    refine ⟨?_, ?_, ?_, ?_⟩
    · by_cases hi : i = 0
      · simp [splitAt, hi]
      · simp only [splitAt, hi, ↓reduceIte, isWF_leaf_iff, List.length_take]
        omega
    · by_cases hi : xs.length ≤ i
      · simp [splitAt, hi]
      · simp only [splitAt, hi, ↓reduceIte, isWF_leaf_iff, List.length_drop]
        omega
    · simp only [splitAt]
      split_ifs <;> simp
    · simp only [splitAt]
      split_ifs <;> simp
  | node n h l r ihl ihr =>
    obtain ⟨hl, hr, -, -, -, rfl, -, -⟩ := isWF_node_iff.1 hw
    simp only [splitAt, height_node]
    split <;> dsimp only
    · obtain ⟨w₁, w₂, g₁, g₂⟩ := ihl hl i
      have := (height_join w₂ hr).2
      exact ⟨w₁, isWF_join w₂ hr, by omega, by omega⟩
    · obtain ⟨w₁, w₂, g₁, g₂⟩ := ihr hr (i - l.length)
      have := (height_join hl w₁).2
      exact ⟨isWF_join hl w₁, w₂, by omega, by omega⟩

/-- Both outputs of a split of a well-formed rope are well-formed. -/
theorem isWF_splitAt {t : Rope α} (hw : IsWF B t) (i : ℕ) :
    IsWF B (splitAt t i).1 ∧ IsWF B (splitAt t i).2 :=
  ⟨(splitAt_spec hw i).1, (splitAt_spec hw i).2.1⟩

/-- Neither output of a split of a well-formed rope is taller than the rope. -/
theorem height_splitAt_le {t : Rope α} (hw : IsWF B t) (i : ℕ) :
    (splitAt t i).1.height ≤ t.height ∧ (splitAt t i).2.height ≤ t.height :=
  (splitAt_spec hw i).2.2

/-- The outputs of a split of a well-formed rope have lengths `min i t.length` and
`t.length - i`. -/
theorem length_splitAt {t : Rope α} (hw : IsWF B t) (i : ℕ) :
    (splitAt t i).1.length = min i t.length ∧ (splitAt t i).2.length = t.length - i := by
  obtain ⟨w₁, w₂⟩ := isWF_splitAt hw i
  obtain ⟨h₁, h₂⟩ := toList_splitAt hw.cacheCorrect i
  rw [length_eq_length_toList w₁.cacheCorrect, length_eq_length_toList w₂.cacheCorrect, h₁, h₂,
    List.length_take, List.length_drop, ← length_eq_length_toList hw.cacheCorrect]
  exact ⟨rfl, rfl⟩

/-! ### The ends -/

private theorem length_pos {t : Rope α} (hc : CacheCorrect t) (hk : Chunked B t)
    (h0 : t.isEmpty = false) : 0 < t.length := by
  induction t with
  | empty => simp at h0
  | leaf xs => exact hk.1
  | node n h l r ihl _ =>
    have := ihl hc.1 hk.1 hk.2.2.1
    simp only [length_node, hc.2.2.1]
    omega

/-- A well-formed node is the plain node over its children. -/
private theorem join_eq_of_isWF_node {n h : ℕ} {l r : Rope α} (hw : IsWF B (node n h l r)) :
    join l r = node n h l r := by
  obtain ⟨-, -, hl0, hr0, rfl, rfl, h₁, h₂⟩ := isWF_node_iff.1 hw
  rw [join_eq_mkNode h₁ h₂, mkNode_of_isEmpty_eq_false hl0 hr0]

/-- A split of a well-formed rope at `0` is `(empty, t)`, with `t` the input tree itself. -/
theorem splitAt_zero {t : Rope α} (hw : IsWF B t) : splitAt t 0 = (.empty, t) := by
  induction t with
  | empty => rfl
  | leaf xs => simp [splitAt, (isWF_leaf_iff.1 hw).1.ne']
  | node n h l r ihl _ =>
    obtain ⟨hl, -, hl0, -⟩ := isWF_node_iff.1 hw
    simp [splitAt, length_pos hl.cacheCorrect hl.chunked hl0, ihl hl, join_eq_of_isWF_node hw]

/-- A split of a well-formed rope at or past its length is `(t, empty)`, with `t` the input tree
itself. -/
theorem splitAt_of_length_le {t : Rope α} (hw : IsWF B t) {i : ℕ} (hi : t.length ≤ i) :
    splitAt t i = (t, .empty) := by
  induction t generalizing i with
  | empty => rfl
  | leaf xs =>
    have := (isWF_leaf_iff.1 hw).1
    simp only [length_leaf] at hi
    simp [splitAt, hi, List.take_of_length_le, show i ≠ 0 by omega]
  | node n h l r _ ihr =>
    obtain ⟨-, hr, -, -, rfl, -, -, -⟩ := isWF_node_iff.1 hw
    simp only [length_node] at hi
    simp [splitAt, show ¬i < l.length by omega, ihr hr (show r.length ≤ i - l.length by omega),
      join_eq_of_isWF_node hw]

end Cslib.DataStructure.Rope
