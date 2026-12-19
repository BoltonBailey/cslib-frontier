/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Polyhedra.Hirsch.Locality

/-!
# Finite-radius neighborhoods, local views, and rank-descent scores

Provides graph-theoretic primitives for deterministic edge-labeled transition systems
`Layer.Edges X L := X → L → X`: radius-`k` reachable balls (`Edges.ball`) with cardinality bound
`Edges.bound`, finite-depth tree views (`Edges.View`, `Edges.view`), symbol tallies
(`Edges.tally`), and a cumulative intersection score (`Edges.score`) that strictly decreases along
an edge whenever the source symbol does not reappear within radius `m` of the target.

## Main definitions

* `Layer.Edges`: deterministic `L`-labeled directed graph on `X`.
* `Edges.ball`, `Edges.bound`: radius-`k` forward-reachable vertex set and its `(card L + 1) ^ k`
  size bound.
* `Edges.View`, `Edges.view`: finite-depth tree encoding of vertex labels around a node.
* `Edges.tally`, `Edges.score`: set of symbols visible in a radius-`k` ball and its summed
  intersection count with a reference symbol set `S`.

## Main results

* `Edges.root`, `Edges.sub`, `Edges.grow`, `Edges.card`, `Edges.decreasing`: containment,
  monotonicity, cardinality bound, and rank monotonicity for `Edges.ball`.
* `Edges.trunc`, `Edges.targets`: truncation and child-view extraction from equality of `view`.
* `Edges.score_falls`: strict drop of `Edges.score` across an edge whose source symbol is absent
  from the target's radius-`m` tally.

## Implementation notes

Ported from `OAI.Geometry.Hirsch.Neighborhood` of [OpenAI2026Hirsch] (source revision `3344da5`).

## References

* [OpenAI2026Hirsch]
-/

@[expose] public section

noncomputable section


namespace Cslib.Polyhedra.Hirsch.Layer

open Classical in
/-- Deterministic `L`-labeled transition graph `X → L → X`. -/
abbrev Edges (X L : Type*) := X → L → X

namespace Edges

universe u

variable {X : Type*} {L A : Type u} [Fintype L] (f : Edges X L)

open Classical in
/-- Set of vertices reachable from `i` in at most `k` steps along `f`. -/
def ball : ℕ → X → Finset X
  | 0, i => {i}
  | k + 1, i => insert i (Finset.univ.biUnion fun l => ball k (f i l))

open Classical in
/-- Every vertex `i` belongs to its own radius-`k` ball `f.ball k i`. -/
theorem root (k : ℕ) (i : X) : i ∈ f.ball k i := by cases k <;> simp [ball]

open Classical in
/-- The radius-`k` ball around any neighbor `f i a` is contained in `f.ball (k + 1) i`. -/
theorem sub (k : ℕ) (i : X) (a : L) : f.ball k (f i a) ⊆ f.ball (k + 1) i := by
  intro j hj
  exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, hj⟩)

open Classical in
/-- Reachable balls are monotone in the radius: `k ≤ m` implies `f.ball k i ⊆ f.ball m i`. -/
theorem grow (i : X) {k m : ℕ} (hm : k ≤ m) : f.ball k i ⊆ f.ball m i := by
  induction k generalizing m i with
  | zero => simpa [ball] using f.root m i
  | succ k ih =>
    cases m with
    | zero => omega
    | succ m =>
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact f.root _ _
      · obtain ⟨a, _, ha⟩ := Finset.mem_biUnion.mp hj
        exact f.sub _ _ a (ih _ (by omega) ha)

open Classical in
/-- Upper bound `(Fintype.card L + 1) ^ k` on the cardinality of a radius-`k` ball. -/
def bound (L : Type*) [Fintype L] (k : ℕ) := (Fintype.card L + 1) ^ k

open Classical in
/-- The radius-`k` ball `f.ball k i` contains at most `bound L k` vertices. -/
theorem card (k : ℕ) (i : X) : (f.ball k i).card ≤ bound L k := by
  induction k generalizing i with
  | zero => simp [ball, bound]
  | succ k ih =>
    unfold ball
    apply (Finset.card_insert_le ..).trans
    have h := Finset.sum_le_sum (s := Finset.univ) (fun a _ => ih (f i a))
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
    have hh := Finset.card_biUnion_le.trans h
    have pos : 0 < bound L k := by unfold bound; positivity
    rw [show bound L (k + 1) = Fintype.card L * bound L k + bound L k by
      simp [bound, pow_succ', add_mul]]
    exact Nat.add_le_add hh pos

open Classical in
/-- If every edge of `f` is non-increasing with respect to `rank`, then every vertex in
`f.ball k i` has rank at most `rank i`. -/
theorem decreasing (rank : X → ℕ) (hr : ∀ i a, rank (f i a) ≤ rank i) (k : ℕ) (i : X) :
    ∀ j ∈ f.ball k i, rank j ≤ rank i := by
  induction k generalizing i with
  | zero => simp [ball]
  | succ k ih =>
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · rfl
    · obtain ⟨a, _, ha⟩ := Finset.mem_biUnion.mp hj
      exact (ih _ _ ha).trans (hr _ a)

open Classical in
/-- Type of depth-`k` rooted `L`-branching labeled trees with node labels in `A`. -/
def View (L A : Type u) : ℕ → Type u
  | 0 => A
  | k + 1 => View L A k × (L → View L A k)

open Classical in
instance viewFinite [Fintype A] (k : ℕ) : Fintype (View L A k) := by
  induction k with
  | zero => exact inferInstanceAs (Fintype A)
  | succ k ih =>
    letI := ih
    exact inferInstanceAs (Fintype (View L A k × (L → View L A k)))

open Classical in
/-- Depth-`k` labeled neighborhood tree of `i` under edge map `f` and vertex labeling `a`. -/
def view (a : X → A) : ∀ k, X → View L A k
  | 0, i => a i
  | k + 1, i => (view a k i, fun l => view a k (f i l))

open Classical in
omit [Fintype L] in
/-- Agreement of depth-`m` views implies agreement of depth-`k` views for every `k ≤ m`. -/
theorem trunc (a : X → A) {k m : ℕ} (h : k ≤ m) {i j : X} (he : f.view a m i = f.view a m j) :
    f.view a k i = f.view a k j := by
  induction m, h using Nat.le_induction with
  | base => exact he
  | succ m _ ih => exact ih (congrArg Prod.fst he)

open Classical in
omit [Fintype L] in
/-- Equal depth-`(k + 1)` views at `i` and `j` yield equal depth-`k` views at `f i l` and
`f j l` for every label `l`. -/
theorem targets (a : X → A) {k : ℕ} {i j : X} (he : f.view a (k + 1) i = f.view a (k + 1) j)
    (l : L) :
    f.view a k (f i l) = f.view a k (f j l) := congrFun (congrArg Prod.snd he) l

open Classical in
/-- Finite set of vertex labels `a j` occurring inside the radius-`k` ball around `i`. -/
def tally (a : X → A) (k : ℕ) (i : X) := (f.ball k i).image a

open Classical in
/-- Sum over radii `k ≤ m` of the number of labels in `S` visible inside `f.ball k i`. -/
def score (a : X → A) (S : Finset A) (m : ℕ) (i : X) :=
  ∑ k ∈ Finset.range (m + 1), ((f.tally a k i) ∩ S).card

open Classical in
/-- When `S.card ≤ m`, `a i ∈ S`, and `a i` does not appear in the radius-`m` tally around
`f i l`, the score strictly drops from `i` to `f i l`. -/
theorem score_falls (a : X → A) (S : Finset A) {m : ℕ} (hs : S.card ≤ m) {i : X} {l : L}
    (hi : a i ∈ S) (hn : a i ∉ f.tally a m (f i l)) :
    f.score a S m (f i l) < f.score a S m i := by
  let c := fun i k => ((f.tally a k i) ∩ S).card
  have step : ∀ k ∈ Finset.range m, c (f i l) k + 1 ≤ c i (k + 1) := by
    intro k hk
    have sub := Finset.image_mono a (f.sub k i l)
    have notin : a i ∉ f.tally a k (f i l) :=
      fun h => hn (Finset.image_mono a (f.grow _ (Finset.mem_range.mp hk).le) h)
    apply Finset.card_lt_card
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨Finset.inter_subset_inter sub Finset.Subset.rfl, fun he => ?_⟩
    have hh : a i ∈ f.tally a (k + 1) i ∩ S :=
      Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ (f.root _ _), hi⟩
    exact notin (Finset.mem_inter.mp (he.symm ▸ hh)).1
  have hh := Finset.sum_le_sum step
  have pos : 0 < c i 0 := Finset.card_pos.mpr
    ⟨a i, Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ (f.root _ _), hi⟩⟩
  have last : c (f i l) m ≤ m := (Finset.card_le_card Finset.inter_subset_right).trans hs
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    Nat.cast_id, mul_one] at hh
  change (∑ k ∈ Finset.range (m + 1), c (f i l) k) < ∑ k ∈ Finset.range (m + 1), c i k
  rw [Finset.sum_range_succ, Finset.sum_range_succ']
  omega

end Edges
end Cslib.Polyhedra.Hirsch.Layer
