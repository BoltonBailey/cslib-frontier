/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Polyhedra.Hirsch.ModuleRows
import CslibFrontier.Foundations.Geometry.Polyhedra.Hirsch.Extension

/-!
# From restricted blocking-system vertices to forest descent

Connects extreme points of the red-perturbed restricted blocking system `plan.block.restriction`
to `Scene.descent` in [OpenAI2026Hirsch]. Given a feasible point `x` of `Plan.Feasible t a`, the
module extracts a `Scene` (`Feasible.scene`) whose `Stationary` directions annihilate every active
row of `plan.Rows`, and combines this with `Blocking.extend_vertex` to prove `Plan.descent` for
every extreme point of the restricted system.

## Main definitions

* `Cslib.Polyhedra.Hirsch.Layer.Plan.Feasible`: feasibility of `x` for the red-perturbed right-hand
  side `plan.raised t a` together with root-size bounds on the red perturbations `a`.

## Main results

* `Cslib.Polyhedra.Hirsch.Layer.Plan.descent`: every extreme point of
  `plan.block.restriction usable (plan.raised t a)` induces a `Forest.Descent` for bank `t.2`
  avoiding the nodes with an active bank-`t.2` red row.

## Implementation notes

Ported from `OAI.Geometry.Hirsch.ModuleVertex` of [OpenAI2026Hirsch] (source revision `3344da5`).

## References

* [OpenAI2026Hirsch]
-/

public section

noncomputable section

open Set

namespace Cslib.Polyhedra.Hirsch.Layer.Plan

open Forest

variable {I : Type*} {L V h B N C : ℕ} {code : Bundles L V}
  {tree : Forest I (Fin V) h} {ep : Episodes N} {plan : Plan tree code ep B C}
  {t : Probe N B} {x : Space I B V} {a : Red I B V → ℝ}

/-- Feasibility of a point `x` for `plan.raised t a` with red perturbations `a` bounded between `0`
and the root node's `plan.size`. -/
structure Feasible (plan : Plan tree code ep B C) (t : Probe N B) (a : Red I B V → ℝ)
    (x : Space I B V) : Prop where
  /-- Each red perturbation `a (i, pos, d)` lies in
  `[0, plan.size (tree.node i (tree.depth i))]`. -/
  raise : ∀ i pos d, 0 ≤ a (i, pos, d) ∧ a (i, pos, d) ≤ plan.size (tree.node i (tree.depth i))
  /-- Point `x` satisfies every row inequality `plan.raised t a row ≤ plan.coeff row x`. -/
  rows : ∀ row, plan.raised t a row ≤ plan.coeff row x

namespace Feasible

variable (hf : plan.Feasible t a x)

include hf

/-- Restricting `hf` to node `i`'s panel rows yields `(plan.panel i).Feasible (plan.time t) x`. -/
private theorem panel (i : I) : (plan.panel i).Feasible (plan.time t) x := fun r => hf.rows
    (.inl ⟨i, r⟩)

/-- The diagonal pair rows (`b = d`) enforce nonnegativity `0 ≤ plan.value t x i pos k b`. -/
private theorem floor (i : I) (pos : Position V) (k : ℕ) (hk : k ≤ tree.depth i) (b : Fin B) :
    0 ≤ plan.value t x i pos k b := by
  have hh := hf.rows (plan.pair i pos ⟨k, by omega⟩ t b b)
  simpa [pair, raised, rhs, coeff, value, plan.line_touch] using hh

/-- Off-diagonal pair rows (`b ≠ d`) enforce `plan.gap i pos k ≤ value ... b + value ... d`. -/
private theorem pairs (i : I) (pos : Position V) (k : ℕ) (hk : k ≤ tree.depth i) (b d : Fin B)
    (hne : b ≠ d) :
    plan.gap i pos k ≤ plan.value t x i pos k b + plan.value t x i pos k d := by
  have hh := hf.rows (plan.pair i pos ⟨k, by omega⟩ t b d)
  simp only [pair, raised, rhs, coeff, hne, ↓reduceIte, Line.add_apply, Line.smul_apply,
    Line.const_apply,
    plan.line_touch, LinearMap.add_apply] at hh
  unfold value
  linarith

/-- Constructs the `Network.Track` at `(i, pos)` from a feasible plan point `hf`. -/
private def track (i : I) (pos : Position V) : (plan.net t x).Track i B where
  val := plan.value t x i pos
  gap := plan.gap i pos
  red d := a (i, pos, d)
  raised d := (hf.raise i pos d).2
  floor := hf.floor i pos
  pair := hf.pairs i pos
  gapLow _ hk := plan.gap_low i pos hk
  step := plan.value_step t x i pos
  stepGap k _ := by simp [gap, eps, net]

/-- Constructs the forest-wide `Scene (plan.net t x) t.2` from a feasible plan point `hf`. -/
private def scene : Scene (plan.net t x) t.2 where
  data i hi := plan.data i hi t
  z i l := W i l x - plan.shift i t / 2 - if hi : tree.depth i <
    h then (plan.data i hi t).shift else 0
  p := plan.price t x
  out := hf.track
  feasible i hi := by
    simp only [hi, ↓reduceDIte]
    exact (plan.internal i hi t x (hf.panel i)).1
  cost i hi := by simp [net, hi]
  raised i pos d := by
    refine ⟨(hf.raise i pos d).1, ?_⟩
    change a (i, pos, d) ≤ plan.value t x i pos (tree.depth i) d
    rw [value_root]
    exact hf.rows (plan.red i pos d)
  first i hi l d hd := by
    simp only [hi, ↓reduceDIte, track, plan.value_internal t x i hi]
    exact (plan.internal i hi t x (hf.panel i)).2.1 l d hd
  second i hi l d hd := by
    simp only [net, hi, ↓reduceDIte, track, plan.value_internal t x i hi]
    exact (plan.internal i hi t x (hf.panel i)).2.2.1 l d hd
  firstGap i hi l := by simp [track, gap, hi, net]
  secondGap i hi l := by simp [track, gap, hi, net]
  leaf i hi pos d hd := by
    simp only [track, gap, hi, ↓reduceIte, plan.value_leaf t x i hi]
    exact (plan.leaf i hi t x (hf.panel i)).1 pos d hd

/-- Any direction `Quiet` at node `i` in `hf.scene` satisfies `(plan.panel i).Stops`. -/
private theorem stops {dir : Space I B V} {i : I} (hs : hf.scene.Quiet dir i) :
    (plan.panel i).Stops (plan.time t) x dir := by
  rcases hs with hs | ⟨hi, w, v, f, g, hm, rfl, hp⟩ | ⟨hi, f, rfl⟩
  · exact (plan.panel i).silent hs
  · apply (plan.internal i hi t x (hf.panel i)).2.2.2
    · simpa only [scene, track, plan.value_internal t x i hi] using hp
    · simp only [scene, hi, ↓reduceDIte] at hm
      exact hm
  · apply (plan.leaf i hi t x (hf.panel i)).2
    intro pos
    simpa [plan.value_leaf t x i hi] using hf.floor i pos 0 (by omega) t.2

/-- Any `Stationary` direction of `hf.scene` annihilates every active row of `plan.Rows`. -/
private theorem kills {dir : Space I B V} (hs : hf.scene.Stationary dir) (r : plan.Rows)
    (he : plan.coeff r x = plan.raised t a r) : plan.coeff r dir = 0 := by
  have safe : ∀ i pos k, k ≤ tree.depth i → ∀ d, output tree plan.eps i pos d k dir ≠ 0 →
      (hf.track i pos).Safe k d := hs.2
  rcases r with ⟨i, r⟩ | ⟨i, pos, b⟩ | ⟨i, pos, k, s, b, d⟩
  · exact hf.stops (hs.1 i) r he
  · by_contra hn
    have hh := (hf.track i pos).safe_floor le_rfl (safe i pos _ le_rfl b hn)
    simp only [track, ↓reduceIte, value_root] at hh
    exact hh he
  · have hk : k.val ≤ tree.depth i := by omega
    have hl := plan.line_below i k s t
    by_cases hd : b = d
    · simp only [coeff, raised, rhs, hd, ↓reduceIte] at he ⊢
      by_contra hn
      have hh := (hf.track i pos).safe_floor hk (safe i pos _ hk d hn)
      have hzero : plan.value t x i pos k d = 0 :=
        le_antisymm (by unfold value; linarith) (hf.floor _ _ _ hk _)
      apply hh
      change plan.value t x i pos k d = _
      rw [hzero]
      split
      · rename_i hr
        have ha := hf.scene.raised i pos d
        change 0 ≤ a (i, pos, d) ∧ a (i, pos, d) ≤ plan.value t x i pos (tree.depth i) d at ha
        rw [hr] at hzero
        exact le_antisymm ha.1 (ha.2.trans_eq hzero)
      · rfl
    · simp only [coeff, raised, rhs, hd, ↓reduceIte, Line.add_apply, Line.smul_apply,
      Line.const_apply,
        LinearMap.add_apply] at he ⊢
      have bound : plan.value t x i pos k b + plan.value t x i pos k d ≤ plan.gap i pos k := by
        unfold value
        linarith
      have hb : output tree plan.eps i pos b k dir = 0 := by
        by_contra hn
        exact bound.not_gt ((safe i pos _ hk b hn).2.2 d hd)
      have hd' : output tree plan.eps i pos d k dir = 0 := by
        by_contra hn
        rw [add_comm] at bound
        exact bound.not_gt ((safe i pos _ hk d hn).2.2 b (Ne.symm hd))
      rw [hb, hd', add_zero]

end Feasible

/-- Every extreme point `pt` of `plan.block.restriction usable (plan.raised t a)` induces a
`tree.Descent` for bank `t.2` avoiding nodes with an active bank-`t.2` red row. -/
theorem descent [Finite I] [NeZero V] (plan : Plan tree code ep B C)
    (ha : ∀ i pos d, 0 ≤ a (i, pos, d) ∧ a (i, pos, d) ≤ plan.size (tree.node i (tree.depth i)))
    (usable : Set (Port I B V)) :
    let sys := plan.block.restriction usable (plan.raised t a)
    ∀ pt ∈ sys.body.extremePoints ℝ,
      tree.Descent usable t.2 {i | ∃ pos, plan.red i pos t.2 ∈ Subtype.val '' sys.active pt} := by
  intro sys pt hp
  obtain ⟨x, hx, he, hd⟩ := plan.block.extend_vertex hp
  let hf : plan.Feasible t a x := ⟨ha, hx⟩
  have extreme : hf.scene.Extreme usable := fun dir hs ht => hd dir hs (hf.kills ht)
  have hits : {i | ∃ pos, plan.red i pos t.2 ∈ Subtype.val '' sys.active pt} = hf.scene.hits := by
    rw [← he]
    ext i
    simp only [Scene.hits, Feasible.scene, Network.Track.Hit, Feasible.track, value_root,
      mem_ofPred_eq]
    rfl
  rw [hits]
  exact hf.scene.descent extreme

end Cslib.Polyhedra.Hirsch.Layer.Plan
