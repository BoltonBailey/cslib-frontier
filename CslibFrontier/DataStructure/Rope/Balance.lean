/-
Copyright (c) 2026 Paulo Matos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Paulo Matos
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Rope.Basic
public import CslibFrontier.Foundations.Data.Nat.Fib

/-!
# Ropes: local balance and the height bound

`Rope.balanceNode l r` joins two well-formed ropes whose heights differ by at most two into one
well-formed rope, using a single or a double rotation when one side is two levels taller. It is
the constructor that join uses on its way back up the spine, following the AVL join of
[Blelloch, Ferizovic and Sun][BlellochFerizovicSun2016], Figure 2. The result represents
`l.toList ++ r.toList`, and its height is between `max l.height r.height` and one more.

A well-formed rope of height `h` has at least `Nat.fib (h + 2)` leaves, since its sibling heights
differ by at most one and its internal nodes have non-empty children. Each leaf holds at least one
element, so the height is at most `2 * Nat.log 2 length`. No `+ 1` is needed, because `empty` and
a leaf both have height `0`.

## Main definitions

* `Rope.balanceNode`: a node over `l` and `r` that rotates when their heights differ by two.
* `Rope.balanceL`, `Rope.balanceR`: the rotations for a left or right child that is two levels
  taller.

## Main results

* `Rope.toList_balanceNode`, `Rope.chunks_balanceNode`, `Rope.isWF_balanceNode`,
  `Rope.height_balanceNode`: the list model, the leaf chunks, well-formedness and the height effect
  of `balanceNode`.
* `Rope.balanceNode_eq_mkNode`: `balanceNode` is `mkNode` when the heights differ by at most one.
* `Rope.leaves_le_length`: a chunked rope has at most as many leaves as elements.
* `Rope.fib_height_le_leaves`: the Fibonacci lower bound on the number of leaves of a non-empty
  well-formed rope.
* `Rope.height_le_two_mul_log`: a well-formed rope has height at most `2 * Nat.log 2 length`.

## References

* [G. E. Blelloch, D. Ferizovic and Y. Sun, *Just Join for Parallel Ordered
  Sets*][BlellochFerizovicSun2016]
-/

public section

universe u

namespace Cslib.DataStructure.Rope

open Cslib.ForMathlib.Nat (fib_max_add_three_le le_two_mul_log_of_fib_le)

variable {α : Type u}

/-! ### Rotations -/

/-- A node over `l` and `r` when `l` is two levels taller than `r`. A single right rotation is
used when the outer grandchild `ll` is at least as tall as the inner one `lr`, and otherwise a
double rotation through `lr`. -/
@[expose] def balanceL (l r : Rope α) : Rope α :=
  match l with
  | .node _ _ ll lr@(.node _ _ lrl lrr) =>
    if lr.height ≤ ll.height then mkNode ll (mkNode lr r)
    else mkNode (mkNode ll lrl) (mkNode lrr r)
  | .node _ _ ll lr => mkNode ll (mkNode lr r)
  | l => mkNode l r

/-- A node over `l` and `r` when `r` is two levels taller than `l`: the mirror image of
`balanceL`. -/
@[expose] def balanceR (l r : Rope α) : Rope α :=
  match r with
  | .node _ _ rl@(.node _ _ rll rlr) rr =>
    if rl.height ≤ rr.height then mkNode (mkNode l rl) rr
    else mkNode (mkNode l rll) (mkNode rlr rr)
  | .node _ _ rl rr => mkNode (mkNode l rl) rr
  | r => mkNode l r

/-- A node over `l` and `r` that restores balance when their cached heights differ by two, and
drops an empty side. It reads only cached heights of the children and grandchildren. -/
@[expose] def balanceNode : Rope α → Rope α → Rope α
  | .empty, r => r
  | l, .empty => l
  | l, r =>
    if r.height + 1 < l.height then balanceL l r
    else if l.height + 1 < r.height then balanceR l r
    else mkNode l r

@[simp] theorem balanceNode_empty_left (r : Rope α) : balanceNode .empty r = r := rfl

@[simp] theorem balanceNode_empty_right (l : Rope α) : balanceNode l .empty = l := by
  cases l <;> rfl

private theorem balanceNode_of_isEmpty_eq_false {l r : Rope α} (hl : l.isEmpty = false)
    (hr : r.isEmpty = false) :
    balanceNode l r = if r.height + 1 < l.height then balanceL l r
      else if l.height + 1 < r.height then balanceR l r else mkNode l r := by
  cases l <;> cases r <;> simp_all [balanceNode]

/-- `balanceNode` makes a plain node when the heights already differ by at most one. -/
theorem balanceNode_eq_mkNode {l r : Rope α} (h₁ : l.height ≤ r.height + 1)
    (h₂ : r.height ≤ l.height + 1) : balanceNode l r = mkNode l r := by
  cases hl : l.isEmpty
  · cases hr : r.isEmpty
    · rw [balanceNode_of_isEmpty_eq_false hl hr]
      simp only [show ¬r.height + 1 < l.height by omega, show ¬l.height + 1 < r.height by omega,
        ↓reduceIte]
    · simp [isEmpty_iff.1 hr]
  · simp [isEmpty_iff.1 hl]

@[simp] theorem isEmpty_balanceNode (l r : Rope α) :
    (balanceNode l r).isEmpty = (l.isEmpty && r.isEmpty) := by
  cases l <;> cases r <;> simp only [balanceNode, balanceL, balanceR] <;> (repeat' split) <;>
    simp_all

/-! ### The list model and the leaf chunks -/

private theorem chunks_balanceL (l r : Rope α) : (balanceL l r).chunks = l.chunks ++ r.chunks := by
  unfold balanceL
  split <;> (try split) <;> simp

private theorem chunks_balanceR (l r : Rope α) : (balanceR l r).chunks = l.chunks ++ r.chunks := by
  unfold balanceR
  split <;> (try split) <;> simp

/-- `balanceNode` keeps the leaf chunks of its arguments, in order. -/
@[simp] theorem chunks_balanceNode (l r : Rope α) :
    (balanceNode l r).chunks = l.chunks ++ r.chunks := by
  unfold balanceNode
  split
  · simp
  · simp
  · split
    · exact chunks_balanceL _ _
    · split
      · exact chunks_balanceR _ _
      · simp

/-- `balanceNode` represents the concatenation of its arguments, with no hypotheses. -/
@[simp] theorem toList_balanceNode (l r : Rope α) :
    (balanceNode l r).toList = l.toList ++ r.toList := by
  simp [← flatten_chunks]

/-! ### Well-formedness and the height effect -/

variable {B : ℕ}

/-- `mkNode` over two non-empty well-formed children whose heights differ by at most one. -/
private theorem mkNode_spec {l r : Rope α} (hl : IsWF B l) (hr : IsWF B r)
    (hl0 : l.isEmpty = false) (hr0 : r.isEmpty = false)
    (h₁ : l.height ≤ r.height + 1) (h₂ : r.height ≤ l.height + 1) :
    IsWF B (mkNode l r) ∧ (mkNode l r).isEmpty = false ∧
      (mkNode l r).height = max l.height r.height + 1 :=
  ⟨isWF_mkNode hl hr h₁ h₂, by simp [hl0], height_mkNode hl0 hr0⟩

private theorem balanceL_spec {l r : Rope α} (hl : IsWF B l) (hr : IsWF B r)
    (hr0 : r.isEmpty = false) (hh : l.height = r.height + 2) :
    IsWF B (balanceL l r) ∧ l.height ≤ (balanceL l r).height ∧
      (balanceL l r).height ≤ l.height + 1 := by
  rcases l with _ | _ | ⟨n, h, ll, lr⟩
  · simp at hh
  · simp at hh
  obtain ⟨hll, hlr, hll0, hlr0, -, rfl, h₁, h₂⟩ := isWF_node_iff.1 hl
  simp only [height_node] at hh ⊢
  have single (hs : lr.height ≤ ll.height) : IsWF B (mkNode ll (mkNode lr r)) ∧
      max ll.height lr.height + 1 ≤ (mkNode ll (mkNode lr r)).height ∧
      (mkNode ll (mkNode lr r)).height ≤ max ll.height lr.height + 1 + 1 := by
    obtain ⟨wb, eb, hgb⟩ := mkNode_spec hlr hr hlr0 hr0 (by omega) (by omega)
    obtain ⟨w, -, hg⟩ := mkNode_spec hll wb hll0 eb (by omega) (by omega)
    exact ⟨w, by omega, by omega⟩
  rcases lr with _ | _ | ⟨m, k, lrl, lrr⟩
  · simp at hlr0
  · exact single (Nat.zero_le _)
  obtain ⟨hlrl, hlrr, hlrl0, hlrr0, -, rfl, h₃, h₄⟩ := isWF_node_iff.1 hlr
  simp only [balanceL]
  split
  · exact single ‹_›
  · simp only [height_node] at *
    obtain ⟨wa, ea, hga⟩ := mkNode_spec hll hlrl hll0 hlrl0 (by omega) (by omega)
    obtain ⟨wb, eb, hgb⟩ := mkNode_spec hlrr hr hlrr0 hr0 (by omega) (by omega)
    obtain ⟨w, -, hg⟩ := mkNode_spec wa wb ea eb (by omega) (by omega)
    exact ⟨w, by omega, by omega⟩

private def mirror : Rope α → Rope α
  | .empty => .empty
  | .leaf xs => .leaf xs
  | .node n h l r => .node n h (mirror r) (mirror l)

private theorem height_mirror (t : Rope α) : (mirror t).height = t.height := by cases t <;> rfl

private theorem isEmpty_mirror (t : Rope α) : (mirror t).isEmpty = t.isEmpty := by
  cases t <;> rfl

private theorem mirror_mirror (t : Rope α) : mirror (mirror t) = t := by
  induction t <;> simp_all [mirror]

private theorem isWF_mirror {t : Rope α} (hw : IsWF B t) : IsWF B (mirror t) := by
  induction t with
  | empty | leaf _ => exact hw
  | node n h l r ihl ihr =>
    obtain ⟨hl, hr, hl0, hr0, rfl, rfl, h₁, h₂⟩ := isWF_node_iff.1 hw
    have hlen (u : Rope α) : (mirror u).length = u.length := by cases u <;> rfl
    exact isWF_node_iff.2 ⟨ihr hr, ihl hl, by rw [isEmpty_mirror, hr0],
      by rw [isEmpty_mirror, hl0], by simp only [hlen, Nat.add_comm],
      by simp only [height_mirror, max_comm], by rw [height_mirror, height_mirror]; exact h₂,
      by rw [height_mirror, height_mirror]; exact h₁⟩

private theorem mirror_mkNode (l r : Rope α) :
    mirror (mkNode l r) = mkNode (mirror r) (mirror l) := by
  cases l <;> cases r <;> simp [mirror, mkNode, Nat.add_comm, max_comm]

private theorem balanceR_eq_mirror (l r : Rope α) :
    balanceR l r = mirror (balanceL (mirror r) (mirror l)) := by
  rcases r with _ | _ | ⟨_, _, rl, rr⟩
  · simp [balanceL, balanceR, mirror, mirror_mirror]
  · simp [balanceL, balanceR, mirror, mirror_mkNode, mirror_mirror]
  · rcases rl with _ | _ | ⟨_, _, rll, rlr⟩
    · simp [balanceL, balanceR, mirror, mirror_mkNode, mirror_mirror]
    · simp [balanceL, balanceR, mirror, mirror_mkNode, mirror_mirror]
    · simp only [balanceL, balanceR, mirror, height_node, height_mirror]
      split_ifs with h <;> simp [h, mirror, mirror_mkNode, mirror_mirror]

private theorem balanceR_spec {l r : Rope α} (hl : IsWF B l) (hr : IsWF B r)
    (hl0 : l.isEmpty = false) (hh : r.height = l.height + 2) :
    IsWF B (balanceR l r) ∧ r.height ≤ (balanceR l r).height ∧
      (balanceR l r).height ≤ r.height + 1 := by
  rw [balanceR_eq_mirror]
  obtain ⟨w, h₁, h₂⟩ := balanceL_spec (isWF_mirror hr) (isWF_mirror hl)
    (by rw [isEmpty_mirror, hl0]) (by rw [height_mirror, height_mirror, hh])
  rw [height_mirror] at h₁ h₂ ⊢
  exact ⟨isWF_mirror w, h₁, h₂⟩

private theorem balanceNode_spec {l r : Rope α} (hl : IsWF B l) (hr : IsWF B r)
    (h₁ : l.height ≤ r.height + 2) (h₂ : r.height ≤ l.height + 2) :
    IsWF B (balanceNode l r) ∧ max l.height r.height ≤ (balanceNode l r).height ∧
      (balanceNode l r).height ≤ max l.height r.height + 1 := by
  cases hl0 : l.isEmpty
  · cases hr0 : r.isEmpty
    · rw [balanceNode_of_isEmpty_eq_false hl0 hr0]
      split
      · have := balanceL_spec hl hr hr0 (by omega)
        exact ⟨this.1, by omega, by omega⟩
      · split
        · have := balanceR_spec hl hr hl0 (by omega)
          exact ⟨this.1, by omega, by omega⟩
        · obtain ⟨w, -, hg⟩ := mkNode_spec hl hr hl0 hr0 (by omega) (by omega)
          exact ⟨w, by omega, by omega⟩
    · obtain rfl := isEmpty_iff.1 hr0
      simpa using hl
  · obtain rfl := isEmpty_iff.1 hl0
    simpa using hr

/-- `balanceNode` over well-formed ropes whose heights differ by at most two is well-formed. -/
theorem isWF_balanceNode {l r : Rope α} (hl : IsWF B l) (hr : IsWF B r)
    (h₁ : l.height ≤ r.height + 2) (h₂ : r.height ≤ l.height + 2) :
    IsWF B (balanceNode l r) :=
  (balanceNode_spec hl hr h₁ h₂).1

/-- The height of `balanceNode` is between `max l.height r.height` and one more. When one side is
`empty`, the result is the other side, so the lower bound is an equality. -/
theorem height_balanceNode {l r : Rope α} (hl : IsWF B l) (hr : IsWF B r)
    (h₁ : l.height ≤ r.height + 2) (h₂ : r.height ≤ l.height + 2) :
    max l.height r.height ≤ (balanceNode l r).height ∧
      (balanceNode l r).height ≤ max l.height r.height + 1 :=
  (balanceNode_spec hl hr h₁ h₂).2

/-! ### The height bound -/

/-- A chunked rope has at most as many leaves as elements. -/
theorem leaves_le_length {t : Rope α} (hc : CacheCorrect t) (hk : Chunked B t) :
    t.leaves ≤ t.length := by
  induction t with
  | empty => simp [leaves]
  | leaf xs => exact hk.1
  | node n h l r ihl ihr =>
    have := ihl hc.1 hk.1
    have := ihr hc.2.1 hk.2.1
    simp only [leaves, length_node, hc.2.2.1]
    omega

/-- A non-empty well-formed rope of height `h` has at least `Nat.fib (h + 2)` leaves. -/
theorem fib_height_le_leaves {t : Rope α} (hw : IsWF B t) (hne : t.isEmpty = false) :
    Nat.fib (t.height + 2) ≤ t.leaves := by
  induction t with
  | empty => simp at hne
  | leaf xs => simp [leaves]
  | node n h l r ihl ihr =>
    obtain ⟨hl, hr, hl0, hr0, -, rfl, h₁, h₂⟩ := isWF_node_iff.1 hw
    have := fib_max_add_three_le h₁ h₂
    have := ihl hl hl0
    have := ihr hr hr0
    change Nat.fib (max l.height r.height + 3) ≤ l.leaves + r.leaves
    omega

/-- A well-formed rope has height at most `2 * Nat.log 2 length`. -/
theorem height_le_two_mul_log {t : Rope α} (hw : IsWF B t) :
    t.height ≤ 2 * Nat.log 2 t.length := by
  cases h : t.isEmpty
  · exact le_two_mul_log_of_fib_le
      ((fib_height_le_leaves hw h).trans (leaves_le_length hw.cacheCorrect hw.chunked))
  · simp [isEmpty_iff.1 h]

end Cslib.DataStructure.Rope
