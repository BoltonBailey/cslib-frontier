/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.ShortestPaths.DistanceMatrix
public import Mathlib.Order.Bounds.Defs
import CslibFrontier.Algorithms.ShortestPaths.Closure
import Mathlib.Data.Set.Finite.Lemmas

/-!
# Shortest distances and feasible potentials

A feasible potential of a weighted graph is a function `s` on its vertices with `s j ≤ s i + w` for
every arc `i → j` of weight `w`. This file relates these to the shortest distances `d` of the graph.

## Main results

* A finite graph has shortest distances if and only if it has a feasible potential
  (`exists_isShortestDistanceMatrix_iff`). Then the feasible potentials are the functions with
  `s j ≤ s i + d i j` for all `i` and `j` (`IsShortestDistanceMatrix.isFeasiblePotential_iff`).
* A function on some of the vertices that meets the distances between them extends to a feasible
  potential (`IsDistanceMatrix.exists_isFeasiblePotential_eqOn`).
* So the differences `s j - s i` are all `a` with `-d j i ≤ a ≤ d i j`
  (`IsDistanceMatrix.exists_isFeasiblePotential_apply_eq_iff`). In particular the distance from `i`
  to `j` is the greatest difference (`IsShortestDistanceMatrix.isGreatest_sub`), and every matrix
  whose entries all feasible potentials meet lies above `d` (`IsDistanceMatrix.le_of_forall`).
* If one of two graphs has shortest distances and `G` is nontrivial, then the graphs have the same
  feasible potentials if and only if they have the same shortest distances
  (`isFeasiblePotential_iff_iff_isShortestDistanceMatrix`).

The extension adds one vertex at a time. The values allowed for it lie between a largest lower bound
and a smallest upper bound, and the triangle inequality puts the first below the second.

## Relation to the source

`exists_isShortestDistanceMatrix_iff` corresponds to [Schrijver2003], Theorem 8.2, where the
condition is that no directed circuit has negative length. For potentials that form is
`ArcGraph.exists_isFeasiblePotential_iff_not_exists_negSimpleCycle`. For shortest distances, with
closed walks, it is `exists_isShortestDistanceMatrix_iff_walkWeight_nonneg`.
`IsShortestDistanceMatrix.isGreatest_sub` is after Theorem 8.3 (both p. 108). There, a potential has
to meet only the arcs that lie on a walk from `s` to `t`; here it meets all arcs. The statement of
Theorem 8.3 does not repeat the assumption of the chapter (p. 107) that no directed circuit has
negative length, which is needed for a potential to exist. Here it follows from the existence of
shortest distances. Weights lie in any linearly ordered commutative group rather than the reals; for
the first theorem a cancellative monoid is enough.

## References

* [A. Schrijver, *Combinatorial Optimization: Polyhedra and Efficiency*][Schrijver2003],
  Section 8.2.
-/

public section

namespace Cslib.Algorithms.ShortestPaths

variable {V G : Type*}

/-! ### Potentials of a matrix -/

section Monoid

variable [AddCommMonoid G] [LinearOrder G]

/-- **Shortest distances exist exactly when a feasible potential does.** -/
theorem exists_isShortestDistanceMatrix_iff [IsOrderedCancelAddMonoid G] [Finite V]
    {D : V → V → WithTop G} : (∃ d, IsShortestDistanceMatrix D d) ↔
      ∃ s, (distanceGraph D).IsFeasiblePotential (fun _ => True) s := by
  classical
  have := Fintype.ofFinite V
  rw [exists_isShortestDistanceMatrix_iff_walkWeight_nonneg]
  refine ⟨fun h => (ArcGraph.exists_isFeasiblePotential_iff_not_exists_negSimpleCycle
    (vs := Finset.univ.toList) (arcs := Finset.univ.toList) (by simp) (by simp) (by simp)).mpr ?_,
    fun ⟨s, hs⟩ _ _ hp => hs.walkWeight_nonneg hp⟩
  rintro ⟨_ | ⟨a, c⟩, hc, hlt⟩
  · exact hc.elim
  · exact (h _ _ hc.1).not_gt hlt

/-- Walks keep the feasible potentials: a matrix below `D` whose finite entries are weights of walks
has the same ones. -/
theorem IsRealizedByWalks.isFeasiblePotential_iff [IsOrderedAddMonoid G] {D d : V → V → WithTop G}
    (hw : IsRealizedByWalks D d) (hle : ∀ i j, d i j ≤ D i j) {s : V → G} :
    (distanceGraph D).IsFeasiblePotential (fun _ => True) s ↔
      (distanceGraph d).IsFeasiblePotential (fun _ => True) s := by
  refine ⟨fun hs => isFeasiblePotential_distanceGraph_iff.mpr fun i j => ?_, fun hs =>
    isFeasiblePotential_distanceGraph_iff.mpr fun i j =>
      (isFeasiblePotential_distanceGraph_iff.mp hs i j).trans (add_le_add_right (hle i j) _)⟩
  cases h : d i j with
  | top => simp
  | coe w =>
    obtain ⟨p, hp, rfl⟩ := hw i j w h
    exact_mod_cast hs.le_add_walkWeight hp

/-- The feasible potentials of a graph are those that meet its shortest distances. -/
theorem IsShortestDistanceMatrix.isFeasiblePotential_iff [IsOrderedAddMonoid G]
    {D d : V → V → WithTop G} (hd : IsShortestDistanceMatrix D d) {s : V → G} :
    (distanceGraph D).IsFeasiblePotential (fun _ => True) s ↔
      (distanceGraph d).IsFeasiblePotential (fun _ => True) s :=
  hd.walk.isFeasiblePotential_iff hd.le

end Monoid

/-! ### Extending partial potentials -/

variable [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G] {D d : V → V → WithTop G} {i j : V}

/-- One more vertex: a value for `k` that meets every entry between `k` and `A`. -/
private theorem exists_value {D : V → V → WithTop G} (hD : ∀ i j k, D i j ≤ D i k + D k j)
    {A : Set V} (hA : A.Finite) {s : V → G}
    (hs : ∀ i ∈ A, ∀ j ∈ A, (s j : WithTop G) ≤ s i + D i j) (k : V) :
    ∃ v : G, (∀ i ∈ A, (v : WithTop G) ≤ s i + D i k) ∧
      ∀ j ∈ A, (s j : WithTop G) ≤ v + D k j := by
  rcases A.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, by simp, by simp⟩
  obtain ⟨i₀, hi₀, hmin⟩ := Set.exists_min_image A (fun i => (s i : WithTop G) + D i k) hA hne
  cases hv : (s i₀ : WithTop G) + D i₀ k with
  | coe v =>
    refine ⟨v, fun i hi => hv ▸ hmin i hi, fun j hj => ?_⟩
    rw [← hv, add_assoc]
    exact (hs i₀ hi₀ j hj).trans (add_le_add_right (hD i₀ j k) _)
  | top =>
    obtain ⟨j₀, -, hmax⟩ := Set.exists_max_image A (fun j => s j - (D k j).untopD 0) hA hne
    refine ⟨s j₀ - (D k j₀).untopD 0, fun i hi => ?_, fun j hj => ?_⟩
    · have : (s i : WithTop G) + D i k = ⊤ := top_le_iff.mp (hv ▸ hmin i hi)
      exact this ▸ le_top
    · have := hmax j hj
      cases hw : D k j with
      | top => simp
      | coe w =>
        rw [hw, WithTop.untopD_coe] at this
        exact_mod_cast sub_le_iff_le_add.mp this

/-- **Partial potentials extend**: values `t` on a set `S` of vertices that meet the distances
within `S` extend to a feasible potential. The values of `t` outside `S` are ignored, and `S` may be
empty. -/
theorem IsDistanceMatrix.exists_isFeasiblePotential_eqOn [Finite V] (hd : IsDistanceMatrix d)
    {S : Set V} {t : V → G} (ht : ∀ i ∈ S, ∀ j ∈ S, (t j : WithTop G) ≤ t i + d i j) :
    ∃ s, (distanceGraph d).IsFeasiblePotential (fun _ => True) s ∧ Set.EqOn s t S := by
  classical
  have := Fintype.ofFinite V
  suffices ∀ U : Finset V, ∃ s : V → G, Set.EqOn s t S ∧
      ∀ i ∈ S ∪ U, ∀ j ∈ S ∪ U, (s j : WithTop G) ≤ s i + d i j by
    obtain ⟨s, hst, hs⟩ := this Finset.univ
    exact ⟨s, isFeasiblePotential_distanceGraph_iff.mpr
      fun i j => hs i (by simp) j (by simp), hst⟩
  intro U
  induction U using Finset.induction_on with
  | empty => exact ⟨t, fun _ _ => rfl, by simpa using ht⟩
  | insert k U _ ih =>
    obtain ⟨s, hst, hs⟩ := ih
    rw [Finset.coe_insert, Set.union_insert]
    by_cases hk : k ∈ S ∪ U
    · exact ⟨s, hst, by rwa [Set.insert_eq_of_mem hk]⟩
    obtain ⟨v, hin, hout⟩ := exists_value hd.tri (Set.toFinite _) hs k
    have hne : ∀ i ∈ S ∪ (U : Set V), i ≠ k := fun i hi e => hk (e ▸ hi)
    refine ⟨Function.update s k v, fun i hi => ?_, ?_⟩
    · rw [Function.update_of_ne (hne i (.inl hi)), hst hi]
    · rintro i (rfl | hi) j (rfl | hj)
      · simp [hd.self]
      · simpa [hne j hj] using hout j hj
      · simpa [hne i hi] using hin i hi
      · simpa [hne i hi, hne j hj] using hs i hi j hj

/-! ### The distances are tight -/

/-- **The differences of feasible potentials**: with any value `a` at `i`, some feasible potential
has the value `a + b` at `j` exactly when `-d j i ≤ b ≤ d i j`. -/
theorem IsDistanceMatrix.exists_isFeasiblePotential_apply_eq_iff [Finite V]
    (hd : IsDistanceMatrix d) (a b : G) :
    (∃ s, (distanceGraph d).IsFeasiblePotential (fun _ => True) s ∧ s i = a ∧ s j = a + b) ↔
      (b : WithTop G) ≤ d i j ∧ ((-b : G) : WithTop G) ≤ d j i := by
  constructor
  · rintro ⟨s, hs, hi, hj⟩
    rw [isFeasiblePotential_distanceGraph_iff] at hs
    have h₁ := hs i j
    have h₂ := hs j i
    rw [hi, hj] at h₁ h₂
    refine ⟨WithTop.le_of_add_le_add_left (WithTop.coe_ne_top (a := a)) (by exact_mod_cast h₁),
      WithTop.le_of_add_le_add_left (WithTop.coe_ne_top (a := a + b)) ?_⟩
    rwa [← WithTop.coe_add, add_neg_cancel_right]
  · rintro ⟨h₁, h₂⟩
    rcases eq_or_ne i j with rfl | hij
    · rw [hd.self] at h₁ h₂
      obtain rfl : b = 0 := le_antisymm (by exact_mod_cast h₁)
        (neg_nonpos.mp (by exact_mod_cast h₂))
      obtain ⟨s, hs, hst⟩ := hd.exists_isFeasiblePotential_eqOn (S := {i}) (t := fun _ => a)
        (by simp [hd.self])
      exact ⟨s, hs, hst rfl, by simpa using hst rfl⟩
    classical
    obtain ⟨s, hs, hst⟩ := hd.exists_isFeasiblePotential_eqOn (S := {i, j})
      (t := fun v => if v = i then a else a + b) (by
        rintro x (rfl | rfl) y (rfl | rfl)
        · simp [hd.self]
        · simpa [hij.symm] using add_le_add_right h₁ (a : WithTop G)
        · have := add_le_add_right h₂ ((a + b : G) : WithTop G)
          rw [← WithTop.coe_add, add_neg_cancel_right] at this
          simpa [hij.symm] using this
        · simp [hd.self])
    refine ⟨s, hs, ?_, ?_⟩
    · simpa using hst (Set.mem_insert i {j})
    · simpa [hij.symm] using hst (Set.mem_insert_of_mem i rfl)

/-- Any `b` within a distance is reached: some feasible potential is at least `b` greater at `j`
than at `i`. For the distance `⊤` that is every `b`. -/
theorem IsDistanceMatrix.exists_isFeasiblePotential_add_le [Finite V] (hd : IsDistanceMatrix d)
    {b : G} (hb : (b : WithTop G) ≤ d i j) :
    ∃ s, (distanceGraph d).IsFeasiblePotential (fun _ => True) s ∧ s i + b ≤ s j := by
  obtain ⟨a, hba, ha⟩ : ∃ a, b ≤ a ∧ (a : WithTop G) ≤ d i j ∧ ((-a : G) : WithTop G) ≤ d j i := by
    cases hw : d j i with
    | top => exact ⟨b, le_rfl, hb, le_top⟩
    | coe w =>
      refine ⟨max b (-w), le_max_left _ _, ?_, by exact_mod_cast neg_le.mp (le_max_right b (-w))⟩
      rw [WithTop.coe_max]
      refine max_le hb (WithTop.le_of_add_le_add_right (WithTop.coe_ne_top (a := w)) ?_)
      rw [← WithTop.coe_add, neg_add_cancel, WithTop.coe_zero, ← hw, ← hd.self i]
      exact hd.tri i i j
  obtain ⟨s, hs, hi, hj⟩ := (hd.exists_isFeasiblePotential_apply_eq_iff 0 a).mpr ha
  exact ⟨s, hs, by simpa [hi, hj] using hba⟩

/-- A finite distance is attained. -/
theorem IsDistanceMatrix.exists_isFeasiblePotential_eq_add [Finite V] (hd : IsDistanceMatrix d)
    {w : G} (hw : d i j = w) :
    ∃ s, (distanceGraph d).IsFeasiblePotential (fun _ => True) s ∧ s j = s i + w := by
  obtain ⟨s, hs, hle⟩ := hd.exists_isFeasiblePotential_add_le hw.ge
  refine ⟨s, hs, le_antisymm ?_ hle⟩
  have := isFeasiblePotential_distanceGraph_iff.mp hs i j
  rw [hw] at this
  exact_mod_cast this

/-- **The distance is the greatest difference of a feasible potential** (after [Schrijver2003],
Theorem 8.3). -/
theorem IsShortestDistanceMatrix.isGreatest_sub [Finite V] (hd : IsShortestDistanceMatrix D d)
    {w : G} (hw : d i j = w) :
    IsGreatest ((fun s => s j - s i) ''
      {s : V → G | (distanceGraph D).IsFeasiblePotential (fun _ => True) s}) w := by
  constructor
  · obtain ⟨s, hs, h⟩ := hd.exists_isFeasiblePotential_eq_add hw
    exact ⟨s, hd.isFeasiblePotential_iff.mpr hs, by simp [h]⟩
  · rintro _ ⟨s, hs, rfl⟩
    have := isFeasiblePotential_distanceGraph_iff.mp (hd.isFeasiblePotential_iff.mp hs) i j
    rw [hw] at this
    exact sub_le_iff_le_add'.mpr (by exact_mod_cast this)

/-- **Distances are the least bounds**: they lie below every matrix `M` that all feasible potentials
meet. `G` must be nontrivial for the distance `⊤`: if `0` is the only value, then an entry `0`
constrains no more than `⊤`. -/
theorem IsDistanceMatrix.le_of_forall [Finite V] [Nontrivial G] {M : V → V → WithTop G}
    (hd : IsDistanceMatrix d) (hM : ∀ s, (distanceGraph d).IsFeasiblePotential (fun _ => True) s →
      (distanceGraph M).IsFeasiblePotential (fun _ => True) s) (i j : V) : d i j ≤ M i j := by
  by_contra! hlt
  obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp (hlt.trans_le le_top).ne
  rw [← hm] at hlt
  obtain ⟨b, hmb, hb⟩ : ∃ b : G, m < b ∧ (b : WithTop G) ≤ d i j := by
    cases hw : d i j with
    | top => exact (exists_gt m).imp fun b hb => ⟨hb, le_top⟩
    | coe w => exact ⟨w, by rw [hw] at hlt; exact_mod_cast hlt, le_rfl⟩
  obtain ⟨s, hs, hle⟩ := hd.exists_isFeasiblePotential_add_le hb
  have := isFeasiblePotential_distanceGraph_iff.mp (hM s hs) i j
  rw [← hm] at this
  norm_cast at this
  exact absurd (le_of_add_le_add_left (hle.trans this)) (not_le.mpr hmb)

/-- **Graphs have the same feasible potentials if and only if they have the same shortest
distances.** This is for graphs with a feasible potential: `D` has one, because it has shortest
distances. -/
theorem isFeasiblePotential_iff_iff_isShortestDistanceMatrix [Finite V] [Nontrivial G]
    {B : V → V → WithTop G} (hd : IsShortestDistanceMatrix D d) :
    (∀ s, (distanceGraph B).IsFeasiblePotential (fun _ => True) s ↔
      (distanceGraph D).IsFeasiblePotential (fun _ => True) s) ↔ IsShortestDistanceMatrix B d := by
  refine ⟨fun h => ?_, fun h s => h.isFeasiblePotential_iff.trans hd.isFeasiblePotential_iff.symm⟩
  obtain ⟨s, hs⟩ := exists_isShortestDistanceMatrix_iff.mp ⟨d, hd⟩
  obtain ⟨e, he⟩ := exists_isShortestDistanceMatrix_iff.mpr ⟨s, (h s).mpr hs⟩
  have h' : ∀ s, (distanceGraph e).IsFeasiblePotential (fun _ => True) s ↔
      (distanceGraph d).IsFeasiblePotential (fun _ => True) s := fun s =>
    he.isFeasiblePotential_iff.symm.trans ((h s).trans hd.isFeasiblePotential_iff)
  obtain rfl : e = d := funext₂ fun i j => le_antisymm
    (he.toIsDistanceMatrix.le_of_forall (fun s => (h' s).mp) i j)
    (hd.toIsDistanceMatrix.le_of_forall (fun s => (h' s).mpr) i j)
  exact he

end Cslib.Algorithms.ShortestPaths
