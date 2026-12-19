/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.ShortestPaths.Potential
public import CslibFrontier.Algorithms.ShortestPaths.Semiring
public import Mathlib.Algebra.Tropical.Basic
public import Mathlib.Algebra.Order.Monoid.Unbundled.WithTop

/-!
# Simple temporal networks and path consistency

A simple temporal network (STN) constrains the times `t : V → G` of its time-points by
inequalities `t j ≤ t i + w`. It is given here by its distance matrix `D : V → V → WithTop G`:
the entry `D i j = w` is the constraint `t j ≤ t i + w`, and `⊤` constrains nothing. Its
*distance graph* (`distanceGraph`) has an arc `i → j` of weight `w` for each finite entry, and a
schedule of the network is a feasible potential of that graph
(`isFeasiblePotential_distanceGraph_iff`).

Path consistency closes the matrix under the triangle inequality by Floyd–Warshall rounds
(`relax`), one through each pivot of a list in turn (`close`). Before the round through a pivot
`k`, the run stops if the current entry `D k k` is negative. The run certifies its answer either
way:

* a stop at `k` comes with a closed walk at `k` of negative weight in the original distance
  graph (`exists_isWalk_walkWeight_neg_of_close_eq_inl`);
* a closed matrix satisfies the triangle inequality through every pivot
  (`le_add_of_close_eq_inr`) and lies below the original (`le_of_close_eq_inr`).

The name follows [DechterMeiriPearl1991], Theorem 5.2 (p. 77): applying the path-consistency
algorithm PC-1 to an STP is identical to applying Floyd–Warshall to its distance graph.

The proof has no paths in it beyond single arcs and their concatenation. While `D k k` is not
negative, a round through `k` leaves row and column `k` alone, so each new entry is the old one or
a sum of two old ones. From that the triangle inequality through `k` follows, and the ones already
established survive.

## Main definitions

* `Cslib.Algorithms.TemporalNetworks.distanceGraph`: the distance graph of a distance matrix.
* `Cslib.Algorithms.TemporalNetworks.relax`: one Floyd–Warshall round through a time-point; the
  semiring round `fwStep` over `MinTropical (WithTop G)` (`relax_eq_fwStep`).
* `Cslib.Algorithms.TemporalNetworks.close`: path consistency, stopping at a negative diagonal
  entry.

## Main results

* `Cslib.Algorithms.TemporalNetworks.exists_isWalk_walkWeight_neg_of_close_eq_inl`: a stop is a
  negative closed walk.
* `Cslib.Algorithms.TemporalNetworks.le_add_of_close_eq_inr`,
  `Cslib.Algorithms.TemporalNetworks.le_of_close_eq_inr`: a closed matrix satisfies the triangle
  inequality through every pivot and lies below the original.

## References

* [Dechter, Meiri and Pearl, *Temporal constraint networks*][DechterMeiriPearl1991], Section 3:
  the consistency test in the paragraph before Fig. 4 (p. 72); Section 5: Theorem 5.2 (p. 77).
-/

public section

namespace Cslib.Algorithms.TemporalNetworks

open Cslib.Algorithms.ShortestPaths

variable {V G : Type*} [AddCommMonoid G] [LinearOrder G]

/-! ### Distance matrices and their graphs -/

/-- The distance graph of a distance matrix: an arc `i → j` of weight `w` for each finite entry
`D i j = w`, read as the constraint `t j ≤ t i + w`. -/
@[expose] def distanceGraph (D : V → V → WithTop G) :
    ArcGraph V {e : V × V // D e.1 e.2 ≠ ⊤} G where
  src e := e.val.1
  dst e := e.val.2
  weight e := (D e.val.1 e.val.2).untop e.property

/-- A schedule of a network is a feasible potential of its distance graph: times that meet every
entry. -/
theorem isFeasiblePotential_distanceGraph_iff {D : V → V → WithTop G} {s : V → G} :
    (distanceGraph D).IsFeasiblePotential (fun _ => True) s ↔
      ∀ i j, (s j : WithTop G) ≤ s i + D i j := by
  constructor
  · intro hs i j
    cases hD : D i j with
    | top => simp
    | coe w =>
      have := hs ⟨(i, j), by simp [hD]⟩ trivial
      simp only [distanceGraph, hD, WithTop.untop_coe] at this
      exact_mod_cast this
  · intro hs e _
    obtain ⟨⟨i, j⟩, he⟩ := e
    obtain ⟨w, hw⟩ := WithTop.ne_top_iff_exists.mp he
    have := hs i j
    simp only [distanceGraph, ← hw, WithTop.untop_coe] at this ⊢
    exact_mod_cast this

/-! ### Path consistency -/

/-- One Floyd–Warshall round through `k`: every entry becomes the shorter of itself and the walk
through `k`.

This is `fwStep` over `MinTropical (WithTop G)` (`relax_eq_fwStep`), kept on `WithTop G` itself:
the stop rule compares a diagonal entry with `0` and its proofs add inequalities in `G`. Stated
over `MinTropical`, the same rule reads `D k k < 1`, with `+` as `min` and `*` as addition. -/
@[expose] def relax (D : V → V → WithTop G) (k : V) : V → V → WithTop G :=
  fun i j => min (D i j) (D i k + D k j)

/-- A round is the semiring Floyd–Warshall round over the min-tropical semiring. -/
theorem relax_eq_fwStep (D : V → V → WithTop G) (k : V) :
    relax D k = fun i j =>
      MinTropical.untrop (fwStep (fun i j => MinTropical.trop (D i j)) k i j) := by
  funext i j
  simp [relax, fwStep, MinTropical.untrop_add]

/-- Path consistency: Floyd–Warshall rounds through the pivots in order, stopping before the round
through the first pivot whose current diagonal entry is negative. Pivots may come in any order
and may repeat. -/
@[expose] def close : (V → V → WithTop G) → List V → V ⊕ (V → V → WithTop G)
  | D, [] => .inr D
  | D, k :: ks => if D k k < 0 then .inl k else close (relax D k) ks

/-! ### What a round keeps -/

/-- Every finite entry is at least the weight of some walk of `D₀`'s distance graph. -/
private def Sound (D₀ D : V → V → WithTop G) : Prop :=
  ∀ i j (w : G), D i j = w → ∃ arcs, (distanceGraph D₀).IsWalk (fun _ => True) i j arcs ∧
    (distanceGraph D₀).walkWeight arcs ≤ w

/-- The triangle inequality through `k`. -/
private def Through (D : V → V → WithTop G) (k : V) : Prop :=
  ∀ i j, D i j ≤ D i k + D k j

private theorem sound_self (D : V → V → WithTop G) : Sound D D := by
  intro i j w h
  refine ⟨[⟨(i, j), by simp [h]⟩], ⟨rfl, trivial, rfl⟩, ?_⟩
  simp [distanceGraph, ArcGraph.walkWeight, h]

variable [IsOrderedAddMonoid G]

private theorem sound_relax {D₀ D : V → V → WithTop G} (h : Sound D₀ D) (k : V) :
    Sound D₀ (relax D k) := by
  intro i j w hw
  rcases min_choice (D i j) (D i k + D k j) with e | e
  · exact h i j w (by rw [← e]; exact hw)
  · simp only [TemporalNetworks.relax, e] at hw
    obtain ⟨a, b, ha, hb, hab⟩ := WithTop.add_eq_coe.mp hw
    obtain ⟨as, has, haw⟩ := h i k a ha.symm
    obtain ⟨bs, hbs, hbw⟩ := h k j b hb.symm
    refine ⟨as ++ bs, has.append hbs, ?_⟩
    rw [ArcGraph.walkWeight_append, ← hab]
    exact add_le_add haw hbw

private theorem relax_row {D : V → V → WithTop G} {k : V} (hk : 0 ≤ D k k) (j : V) :
    relax D k k j = D k j :=
  min_eq_left (le_add_of_nonneg_left hk)

private theorem relax_col {D : V → V → WithTop G} {k : V} (hk : 0 ≤ D k k) (i : V) :
    relax D k i k = D i k :=
  min_eq_left (le_add_of_nonneg_right hk)

private theorem through_relax {D : V → V → WithTop G} {k : V} (hk : 0 ≤ D k k) :
    Through (relax D k) k := by
  intro i j
  rw [relax_col hk, relax_row hk]
  exact min_le_right _ _

private theorem through_relax_of {D : V → V → WithTop G} {k k' : V} (hk : 0 ≤ D k k)
    (h : Through D k') : Through (relax D k) k' := by
  intro i j
  have hij : relax D k i j ≤ D i j := min_le_left _ _
  have hvia : relax D k i j ≤ D i k + D k j := min_le_right _ _
  rcases min_choice (D i k') (D i k + D k k') with e1 | e1 <;>
    rcases min_choice (D k' j) (D k' k + D k j) with e2 | e2 <;>
    simp only [TemporalNetworks.relax] at e1 e2 ⊢ <;> rw [e1, e2]
  · exact hij.trans (h i j)
  · calc _ ≤ D i k + D k j := hvia
      _ ≤ D i k' + D k' k + D k j := add_le_add_left (h i k) _
      _ = _ := add_assoc _ _ _
  · calc _ ≤ D i k + D k j := hvia
      _ ≤ D i k + (D k k' + D k' j) := add_le_add_right (h k j) _
      _ = _ := (add_assoc _ _ _).symm
  · calc _ ≤ D i k + D k j := hvia
      _ ≤ D i k + (D k k + D k j) := add_le_add_right (le_add_of_nonneg_left hk) _
      _ ≤ D i k + (D k k' + D k' k + D k j) := add_le_add_right (add_le_add_left (h k k) _) _
      _ = _ := by simp only [add_assoc]

private theorem close_spec (D₀ : V → V → WithTop G) :
    ∀ (ks : List V) (D : V → V → WithTop G) (done : List V),
      Sound D₀ D → (∀ i j, D i j ≤ D₀ i j) → (∀ k ∈ done, Through D k) →
        match close D ks with
        | .inl k => ∃ arcs, (distanceGraph D₀).IsWalk (fun _ => True) k k arcs ∧
            (distanceGraph D₀).walkWeight arcs < 0
        | .inr D' => (∀ i j, D' i j ≤ D₀ i j) ∧ ∀ k ∈ done ++ ks, Through D' k
  | [], D, done, _, hle, hdone => by simpa [close] using ⟨hle, hdone⟩
  | k :: ks, D, done, hs, hle, hdone => by
    by_cases hneg : D k k < 0
    · simp only [close, hneg, ↓reduceIte]
      obtain ⟨w, hw⟩ := WithTop.ne_top_iff_exists.mp (lt_of_lt_of_le hneg le_top).ne
      obtain ⟨arcs, harcs, hweight⟩ := hs k k w hw.symm
      refine ⟨arcs, harcs, hweight.trans_lt ?_⟩
      rw [← hw] at hneg
      exact_mod_cast hneg
    · have hk : 0 ≤ D k k := not_lt.mp hneg
      have := close_spec D₀ ks (relax D k) (done ++ [k]) (sound_relax hs k)
        (fun i j => (min_le_left _ _).trans (hle i j)) (by
          intro k' hk'
          rcases List.mem_append.mp hk' with hk' | hk'
          · exact through_relax_of hk (hdone k' hk')
          · rw [List.mem_singleton.mp hk']
            exact through_relax hk)
      simp only [close, hneg, ↓reduceIte]
      simpa using this

/-! ### The certificates -/

/-- **A stop is a certificate**: when path consistency stops at `k`, the original distance graph
has a closed walk at `k` of negative weight. -/
theorem exists_isWalk_walkWeight_neg_of_close_eq_inl {D : V → V → WithTop G} {ks : List V} {k : V}
    (h : close D ks = .inl k) :
    ∃ arcs, (distanceGraph D).IsWalk (fun _ => True) k k arcs ∧
      (distanceGraph D).walkWeight arcs < 0 := by
  have := close_spec D ks D [] (sound_self D) (fun _ _ => le_rfl) (by simp)
  rw [h] at this
  exact this

/-- **A closed matrix** satisfies the triangle inequality through every pivot. -/
theorem le_add_of_close_eq_inr {D D' : V → V → WithTop G} {ks : List V}
    (h : close D ks = .inr D') {k : V} (hk : k ∈ ks) (i j : V) : D' i j ≤ D' i k + D' k j := by
  have := close_spec D ks D [] (sound_self D) (fun _ _ => le_rfl) (by simp)
  rw [h] at this
  exact this.2 k (by simpa using hk) i j

/-- **A closed matrix** lies below the original. -/
theorem le_of_close_eq_inr {D D' : V → V → WithTop G} {ks : List V}
    (h : close D ks = .inr D') (i j : V) : D' i j ≤ D i j := by
  have := close_spec D ks D [] (sound_self D) (fun _ _ => le_rfl) (by simp)
  rw [h] at this
  exact this.1 i j

/-! A negative self-loop stops the run at once; two constraints that agree close the matrix, and
two that contradict each other stop it at the second pivot, once the round through the
first has found the cycle. Without that second pivot the run closes the matrix of the same
inconsistent network, which is why the headline asks for every time-point among the pivots. -/

private def selfLoop : Fin 2 → Fin 2 → WithTop ℤ := fun i j => if i = 0 ∧ j = 0 then ((-1 : ℤ) :
    WithTop ℤ) else ⊤

private example : (close selfLoop [0, 1]).isLeft = true := by decide

private def agree : Fin 2 → Fin 2 → WithTop ℤ := fun i j =>
  if i = 0 ∧ j = 1 then 5 else if i = 1 ∧ j = 0 then ((-3 : ℤ) : WithTop ℤ) else ⊤

private example : (close agree [0, 1]).isRight = true := by decide

private def contradict : Fin 2 → Fin 2 → WithTop ℤ := fun i j =>
  if i = 0 ∧ j = 1 then 2 else if i = 1 ∧ j = 0 then ((-3 : ℤ) : WithTop ℤ) else ⊤

private example : (close contradict [0, 1]).getLeft? = some 1 := by decide

private example : (close contradict [0]).isRight = true := by decide

end Cslib.Algorithms.TemporalNetworks
