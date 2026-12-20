/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.SplayTree.Geometry.CoarseProfile
public import CslibFrontier.DataStructure.SplayTree.Geometry.Grid

/-!
# Snapshot point counting and unit-width families

This module accounts for all points in a positive-row history `G` over `X` (assuming `n ≤ X.length`)
by decomposing points into original accesses, first positive contacts per key, strictly visible
points, and tied marks
(`card_grid_le_length_add_keyCount_add_representatives_add_tiedMarks`, specializing to
`card_grid_le_twice_length_add_representatives` when no tied marks occur), and bounds all
strictly visible points by `X.length + twoDirectionProfile X 1 G`
(`card_representatives_le_length_add_twoDirectionProfile_one`).

## Main definitions

* `Cslib.DataStructure.SplayTree.Geometry.tiedMarks`: nonoriginal points of `G` with a positive
  previous contact that are not strictly visible.

## Main results

* `Cslib.DataStructure.SplayTree.Geometry.mem_tiedMarks`: membership characterization of
  `tiedMarks`.
* `card_grid_le_length_add_keyCount_add_representatives_add_tiedMarks`:
  grid-size accounting bound separating first nonoriginal contacts, strictly visible points, and
  tied marks.
* `Cslib.DataStructure.SplayTree.Geometry.card_grid_le_twice_length_add_representatives`:
  grid-size accounting bound in terms of `X.length` and strictly visible points.
* `card_representatives_le_length_add_twoDirectionProfile_one`:
  all strictly visible points are bounded by `X.length + twoDirectionProfile X 1 G`.
-/

public section

namespace Cslib.DataStructure.SplayTree.Geometry

/-! ### Positive-row snapshot point counting -/

open scoped Classical in
/-- Nonoriginal points of `G` with a positive previous date that fail `IsStrictlyVisible X G`. -/
noncomputable def tiedMarks {n : ℕ} (X : List (Fin n)) (G : History n) : Finset (Point n) :=
  G.filter fun p =>
    p ∉ initialGrid X ∧ 0 < colHeightBelow G p.1 p.2 ∧ ¬ IsStrictlyVisible X G p

/-- Membership characterization for `tiedMarks`. -/
theorem mem_tiedMarks {n : ℕ} {X : List (Fin n)} {G : History n} {p : Point n} :
    p ∈ tiedMarks X G ↔
      p ∈ G ∧ p ∉ initialGrid X ∧ 0 < colHeightBelow G p.1 p.2 ∧ ¬ IsStrictlyVisible X G p := by
  classical
  exact Finset.mem_filter

/-- Count strictly visible and tied marks separately after allowing each key its first nonoriginal
mark in a positive-row history `G`. -/
theorem card_grid_le_length_add_keyCount_add_representatives_add_tiedMarks {n : ℕ}
    {X : List (Fin n)} {G : History n} (hpos : ∀ p ∈ G, 0 < p.2) :
    G.card ≤ X.length + n + (strictlyVisible X G).card + (tiedMarks X G).card := by
  classical
  let F := G.filter fun p => p ∉ initialGrid X ∧ colHeightBelow G p.1 p.2 = 0
  have hF : F.card ≤ n := by
    simpa only [Finset.card_univ, Fintype.card_fin] using Finset.card_le_card_of_injOn Prod.fst
      (s := F) (t := (Finset.univ : Finset (Fin n))) (fun _ _ => Finset.mem_univ _)
      fun p hp q hq hk =>
        colPred_injOn G ⟨(Finset.mem_filter.mp hp).1, hpos p (Finset.mem_filter.mp hp).1⟩
          ⟨(Finset.mem_filter.mp hq).1, hpos q (Finset.mem_filter.mp hq).1⟩
          (Prod.ext hk ((Finset.mem_filter.mp hp).2.2.trans (Finset.mem_filter.mp hq).2.2.symm))
  have hsub : G ⊆ initialGrid X ∪ F ∪ strictlyVisible X G ∪ tiedMarks X G := fun p hp => by
    simp only [Finset.mem_union, Finset.mem_filter, F, mem_strictlyVisible, mem_tiedMarks]
    have := colHeightBelow_nonneg G p.1 p.2
    grind
  exact (Finset.card_le_card hsub).trans <| (Finset.card_union_le _ _).trans <|
    Nat.add_le_add_right ((Finset.card_union_le _ _).trans <|
      Nat.add_le_add_right ((Finset.card_union_le _ _).trans <|
        card_initialGrid X ▸ Nat.add_le_add_left hF _) _) _

/-- A positive-row history with `n ≤ X.length` in which every nonoriginal point with a positive
previous contact is strictly visible has size at most
`2 * X.length + (strictlyVisible X G).card`. -/
theorem card_grid_le_twice_length_add_representatives {n : ℕ}
    {X : List (Fin n)} {G : History n} (hpos : ∀ p ∈ G, 0 < p.2) (hlen : n ≤ X.length)
    (hstrict : ∀ p ∈ G, p ∉ initialGrid X → 0 < colHeightBelow G p.1 p.2 →
      IsStrictlyVisible X G p) :
    G.card ≤ 2 * X.length + (strictlyVisible X G).card := by
  have hempty : tiedMarks X G = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun p hp =>
    (mem_tiedMarks.mp hp).2.2.2 (hstrict p (mem_tiedMarks.mp hp).1 (mem_tiedMarks.mp hp).2.1
      (mem_tiedMarks.mp hp).2.2.1)
  have hcard := card_grid_le_length_add_keyCount_add_representatives_add_tiedMarks (X := X) hpos
  rw [hempty, Finset.card_empty] at hcard
  omega

/-! ### Initial unit-width representative families -/

open scoped Classical in
/-- Strictly visible points whose previous point in `G` is nonoriginal. -/
private noncomputable def nonoriginalSourceRepresentatives {n : ℕ} (X : List (Fin n))
    (G : History n) : Finset (Point n) :=
  (strictlyVisible X G).filter fun p => colPred G p ∉ initialGrid X

open scoped Classical in
/-- Strictly visible points with nonoriginal sources lying strictly right of their raw access. -/
private noncomputable def initialCoarseFamily {n : ℕ} (X : List (Fin n)) (G : History n) :
    Finset (Point n) :=
  (nonoriginalSourceRepresentatives X G).filter fun p => accessColAt X p < p.1

private theorem source_eq_of_unit_vertex_eq {n : ℕ} {X : List (Fin n)} {G : History n}
    {p q : Point n} (hp : p ∈ strictlyVisible X G) (hq : q ∈ strictlyVisible X G)
    (hv : sourceVertex X 1 G p = sourceVertex X 1 G q) :
    colHeightBelow G p.1 p.2 = colHeightBelow G q.1 q.2 := by
  have hp0 := (strictlyVisible_strictRecord hp).2.1
  have hq0 := (strictlyVisible_strictRecord hq).2.1
  have hband : uniformTimeBand 1 (colHeightBelow G p.1 p.2) =
      uniformTimeBand 1 (colHeightBelow G q.1 q.2) := congrArg Prod.fst hv
  simp only [uniformTimeBand, Nat.div_one] at hband
  omega

private theorem initialCoarseFamily_admissible {n : ℕ} (X : List (Fin n)) (G : History n) :
    IsCoarseRightwardFamily X 1 G (initialCoarseFamily X G) := by
  classical
  have hmem {p} (hp : p ∈ initialCoarseFamily X G) :
      p ∈ strictlyVisible X G ∧ colPred G p ∉ initialGrid X ∧ accessColAt X p < p.1 :=
    ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1,
      (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2, (Finset.mem_filter.mp hp).2⟩
  have hcol_inj {p q} (hp : p ∈ initialCoarseFamily X G) (hq : q ∈ initialCoarseFamily X G)
      (hv : sourceVertex X 1 G p = sourceVertex X 1 G q)
      (hk : uniformKeyBand 1 p.1 = uniformKeyBand 1 q.1) : p = q :=
    colPred_injOn G ⟨strictlyVisible_subset X G (hmem hp).1, strictlyVisible_row_pos (hmem hp).1⟩
      ⟨strictlyVisible_subset X G (hmem hq).1, strictlyVisible_row_pos (hmem hq).1⟩
      (Prod.ext (Fin.ext (by simpa only [uniformKeyBand, Nat.div_one] using hk) : p.1 = q.1)
        (source_eq_of_unit_vertex_eq (hmem hp).1 (hmem hq).1 hv))
  refine ⟨by decide, fun _ hp => (hmem hp).1, fun _ hp => (hmem hp).2.2, ?_, ?_, ?_,
    fun _ hp _ hq => hcol_inj hp hq⟩
  · intro p hp hocc
    obtain ⟨q, hq, heq⟩ := Finset.mem_image.mp hocc
    have := (row_bounds_of_mem_initialGrid hq).1
    have := (strictlyVisible_strictRecord (hmem hp).1).2.1
    simp only [sourceCell, sourceBand, uniformKeyBand, uniformTimeBand, Nat.div_one,
      Prod.mk.injEq] at heq
    exact (hmem hp).2.1
      ((Prod.ext (Fin.ext heq.1) (by omega : q.2 = colHeightBelow G p.1 p.2) :
        q = colPred G p) ▸ hq)
  · intro p hp
    have := (strictlyVisible_strictRecord (hmem hp).1).2.1
    have := colHeightBelow_lt_of_all_lt (G := G) (u := p.1) (strictlyVisible_row_pos (hmem hp).1)
    simp only [sourceBand, uniformTimeBand, Nat.div_one]
    omega
  · intro p hp q hq hpq hv
    have hsource := source_eq_of_unit_vertex_eq (hmem hp).1 (hmem hq).1 hv
    rcases lt_or_gt_of_ne
        (fun hcol => hpq (hcol_inj hp hq hv (congrArg (uniformKeyBand 1) hcol))) with
      hlt | hgt
    · exact .inl (right_representatives_separated hlt
        (hsource ▸ (colHeightBelow_mem_of_pos
          (strictlyVisible_strictRecord (hmem hp).1).2.1).1) rfl
        (strictlyVisible_strictRecord (hmem hq).1)).le
    · exact .inr (right_representatives_separated hgt
        (hsource.symm ▸ (colHeightBelow_mem_of_pos
          (strictlyVisible_strictRecord (hmem hq).1).2.1).1) rfl
        (strictlyVisible_strictRecord (hmem hp).1)).le

/-- All strictly visible points are bounded by `X.length + twoDirectionProfile X 1 G`. -/
theorem card_representatives_le_length_add_twoDirectionProfile_one {n : ℕ}
    (X : List (Fin n)) (G : History n) :
    (strictlyVisible X G).card ≤ X.length + twoDirectionProfile X 1 G := by
  classical
  have hO : ((strictlyVisible X G).filter fun p => colPred G p ∈ initialGrid X).card ≤ X.length :=
    (Finset.card_le_card_of_injOn (colPred G) (fun _ hp => (Finset.mem_filter.mp hp).2)
      fun _ hp _ hq => colPred_injOn G
        ⟨strictlyVisible_subset X G (Finset.mem_filter.mp hp).1,
          strictlyVisible_row_pos (Finset.mem_filter.mp hp).1⟩
        ⟨strictlyVisible_subset X G (Finset.mem_filter.mp hq).1,
          strictlyVisible_row_pos (Finset.mem_filter.mp hq).1⟩).trans_eq (card_initialGrid X)
  have hsplit1 : ((strictlyVisible X G).filter fun p => colPred G p ∈ initialGrid X).card +
      (nonoriginalSourceRepresentatives X G).card = (strictlyVisible X G).card :=
    Finset.card_filter_add_card_filter_not _
  have hreflect : initialCoarseFamily (X.map Fin.rev) (reflectHistory G) =
      reflectHistory ((nonoriginalSourceRepresentatives X G).filter fun p =>
        ¬ accessColAt X p < p.1) := by
    ext q
    obtain ⟨p, rfl⟩ := Function.Involutive.surjective reflectPoint_reflectPoint q
    simp only [initialCoarseFamily, nonoriginalSourceRepresentatives, Finset.mem_filter,
      strictlyVisible_reflectHistory, initialGrid_reflect,
      show colPred (reflectHistory G) (reflectPoint p) = reflectPoint (colPred G p) from
        Prod.ext rfl (colHeightBelow_reflectHistory G p.1 p.2),
      mem_reflectHistory, accessColAt_reflect]
    simp only [reflectPoint, Fin.rev_lt_rev]
    refine and_congr_right fun hp => ?_
    have := (strictlyVisible_strictRecord hp.1).1
    omega
  have hsplit2 : (initialCoarseFamily X G).card +
      (initialCoarseFamily (X.map Fin.rev) (reflectHistory G)).card =
      (nonoriginalSourceRepresentatives X G).card := by
    rw [hreflect, card_reflectHistory]
    exact Finset.card_filter_add_card_filter_not _
  have hright : (initialCoarseFamily X G).card ≤ rightwardProfile X 1 G :=
    Finset.le_sup (f := Finset.card)
      (mem_rightwardFamilies.mpr (initialCoarseFamily_admissible X G))
  have hleft : (initialCoarseFamily (X.map Fin.rev) (reflectHistory G)).card ≤
      rightwardProfile (X.map Fin.rev) 1 (reflectHistory G) :=
    Finset.le_sup (f := Finset.card) (mem_rightwardFamilies.mpr
      (initialCoarseFamily_admissible (X.map Fin.rev) (reflectHistory G)))
  rw [twoDirectionProfile]
  omega

end Cslib.DataStructure.SplayTree.Geometry
