/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Polyhedra.Hirsch.Hitting

/-!
# Hierarchical world blocks, spines, and single-scale potentials

Partitions the layers of a `World` into contiguous blocks of width `width` (`block`), marks
block-boundary layers (`Blank`), and extracts base-`base` sub-block digits (`digit`). Proves that
vertices away from boundaries stay in the same block under single steps (`same_step`), yield
zero-turn spine walks to a boundary or non-live vertex (`spine`), and recover child blocks from
parent block and digit (`index_inj`). Introduces the single-scale probabilistic potential
`Cslib.Polyhedra.Hirsch.Layer.World.Potential`.

## Main definitions

* `Cslib.Polyhedra.Hirsch.Layer.World.Blank`, `Cslib.Polyhedra.Hirsch.Layer.World.block`,
  `Cslib.Polyhedra.Hirsch.Layer.World.digit`: width-`width` boundary predicate, quotient block
  index `w.layer x / width`, and base-`base` block digit.
* `Cslib.Polyhedra.Hirsch.Layer.World.Potential`: single-scale family of `p`-dense outcome sets on
  non-blank vertices paired with `D`-turn avoidance walks from blank vertices to the parent block
  boundary.

## Main results

* `Cslib.Polyhedra.Hirsch.Layer.World.blank_mono`, `Cslib.Polyhedra.Hirsch.Layer.World.boundary`,
  `Cslib.Polyhedra.Hirsch.Layer.World.blank_micro`: divisibility monotonicity of `Blank`,
  non-liveness on width-`n` boundaries, and non-blankness of micro-layers.
* `Cslib.Polyhedra.Hirsch.Layer.World.parent`, `Cslib.Polyhedra.Hirsch.Layer.World.same_step`,
  `Cslib.Polyhedra.Hirsch.Layer.World.index_inj`: block-hierarchy identities and injectivity of
  `(parent block, digit)`.
* `Cslib.Polyhedra.Hirsch.Layer.World.spine`, `Cslib.Polyhedra.Hirsch.Layer.World.Walk.endpoint`:
  zero-turn in-block spine walks and extraction of a walk's terminal vertex.

## Implementation notes

Ported from `OAI.Geometry.Hirsch.Grid` of [OpenAI2026Hirsch] (source revision `3344da5`).

## References

* [OpenAI2026Hirsch]
-/

@[expose] public section

noncomputable section

namespace Cslib.Polyhedra.Hirsch.Layer.World

variable {X : Type*} {n : ℕ} (w : World X n)

/-- Vertex `x` is blank at scale `width` if its layer is `0` or `-1` modulo `width` (a block
boundary layer). -/
def Blank (width : ℕ) (x : X) := width ∣ w.layer x ∨ width ∣ w.layer x + 1

/-- Index `w.layer x / width` of the width-`width` block containing vertex `x`. -/
def block (width : ℕ) (x : X) := w.layer x / width

/-- Blankness is inherited by coarser divisors: if `a ∣ b` and `x` is `b`-blank, then `x` is
`a`-blank. -/
theorem blank_mono {a b : ℕ} (hab : a ∣ b) {x : X} (hx : w.Blank b x) : w.Blank a x :=
  hx.imp hab.trans hab.trans

/-- Every vertex that is blank at the full world width `n` is non-live. -/
theorem boundary {x : X} (hx : w.Blank n x) : ¬ w.live x := by
  intro hl
  have h₁ := w.west x hl
  have h₂ := w.east x hl
  have h₃ := w.bound (w.step x true)
  rcases hx with hx | hx <;> have := Nat.le_of_dvd (by omega) hx <;> omega

/-- No vertex on a micro-layer `micro s j` is `(k + 2)`-blank. -/
theorem blank_micro {L k : ℕ} {s : Fin L} {j : Fin k} {x : X} (hx : w.layer x = micro s j) :
    ¬w.Blank (k + 2) x := by
  unfold Blank
  rw [hx, micro]
  simp only [add_assoc, Nat.dvd_iff_mod_eq_zero, Nat.mul_add_mod_self_right]
  rw [Nat.mod_eq_of_lt (by omega : 1 + j.val < k + 2),
    Nat.mod_eq_of_lt (by omega : 1 + (j.val + 1) < k + 2)]
  omega

/-- The parent block index at scale `width * base` is the width-`width` block index divided by
`base`. -/
theorem parent (width base : ℕ) (x : X) :
    w.block (width * base) x = w.block width x / base := (Nat.div_div_eq_div_mul ..).symm

/-- Stepping in either direction from a live, non-blank vertex stays within the same width-`width`
block. -/
theorem same_step {width : ℕ} {x : X} (hl : w.live x) (hn : ¬w.Blank width x) (d : Bool) :
    w.block width (w.step x d) = w.block width x := by
  have hs : ∀ a : ℕ, ¬ width ∣ a + 1 → (a + 1) / width = a / width := by
    intro a ha
    exact Nat.succ_div_of_not_dvd ha
  cases d
  · unfold block
    have hw := w.west x hl
    rw [← hw]
    exact (hs _ (fun h => hn (Or.inl (hw ▸ h)))).symm
  · unfold block
    rw [w.east x hl]
    exact hs _ (fun h => hn (Or.inr h))

/-- Every vertex admits a zero-turn spine walk in direction `d` staying within its width-`width`
block until reaching a non-live or width-`width` blank vertex. -/
theorem spine (width : ℕ) (d : Bool) : ∀ x,
    w.Walk (fun y => w.block width y = w.block width x)
      (fun y => ¬w.live y ∨ w.Blank width y) x d 0 := by
  apply w.induct
  intro x ih
  by_cases hl : w.live x
  swap
  · exact .done rfl (.inl hl)
  by_cases hb : w.Blank width x
  · exact .done rfl (.inr hb)
  have ht := ih hl d
  rw [w.same_step hl hb d] at ht
  exact .go rfl hl (by simp [turn]) ht

/-- Any walk `w.Walk ok stop x d k` terminates at some vertex `y` satisfying `ok y ∧ stop y` via a
walk stopping specifically at `y`. -/
theorem Walk.endpoint {w : World X n} {ok stop : X → Prop} {x d k} (hw : w.Walk ok stop x d k) :
    ∃ y, ok y ∧ stop y ∧ w.Walk ok (· = y) x d k := by
  induction hw with
  | done hg hl => exact ⟨_, hg, hl,.done hg rfl⟩
  | go hg hl hb _ ih =>
    obtain ⟨y, hy, hs, ht⟩ := ih
    exact ⟨y, hy, hs,.go hg hl hb ht⟩

/-- Position `w.block width x % base` of `x`'s width-`width` block inside its parent
width-`(width * base)` block. -/
def digit (width base : ℕ) [NeZero base] (x : X) : Fin base :=
  ⟨w.block width x % base, Nat.mod_lt _ (NeZero.pos base)⟩

/-- Equal parent blocks and equal base-`base` digits imply equal width-`width` blocks. -/
theorem index_inj {width base : ℕ} [NeZero base] {x y : X}
    (hp : w.block (width * base) x = w.block (width * base) y)
    (hd : w.digit width base x = w.digit width base y) : w.block width x = w.block width y := by
  rw [parent, parent] at hp
  have hm : w.block width x % base = w.block width y % base := congrArg Fin.val hd
  exact (Nat.mod_add_div _ _).symm.trans (by rw [hp, hm, Nat.mod_add_div])

/-- Single-scale probabilistic potential on `w` at width `width` and branching factor `base`:
non-blank vertices carry `p`-dense subsets of `Ω`, while every blank vertex and outcome `a : Ω`
admits a `D`-turn walk inside the parent block reaching a non-live or parent-blank vertex while
confining `a`-hits to a single other width-`width` block `j ≠ w.block width x`. -/
structure Potential {Ω : Type*} [Fintype Ω] (p : Law Ω) (chance D width base : ℕ) where
  /-- Subset of outcomes in `Ω` assigned to each vertex. -/
  sets : X → Set Ω
  /-- Every non-blank vertex has a subset of `p`-probability at least `chance⁻¹`. -/
  dense : ∀ x, ¬w.Blank width x → (chance : ℝ)⁻¹ ≤ p.prob (· ∈ sets x)
  /-- From any width-`width` blank vertex `x` and outcome `a : Ω`, there is a `D`-turn walk inside
  the parent block to a non-live or parent-blank vertex on which `a ∈ sets y` forces `y` into a
  single width-`width` block `j ≠ w.block width x`. -/
  path : ∀ x, w.Blank width x → ∀ a : Ω, ∃ j ≠ w.block width x,
    w.Walk (fun y => w.block (width * base) y = w.block (width * base) x ∧
      (a ∈ sets y → w.block width y = j))
      (fun y => ¬w.live y ∨ w.Blank (width * base) y) x false D

end Cslib.Polyhedra.Hirsch.Layer.World
