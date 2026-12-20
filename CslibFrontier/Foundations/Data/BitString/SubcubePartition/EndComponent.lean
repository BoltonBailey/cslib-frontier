/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.SubcubePartition.Crossing
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Set.Card
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.MatchingDeletion

/-!
# End components of the crossing graph

The rows touching a connected component form the union of its column supports.
If a column outside the component is nonconstant there, its entire component lies
in one side of a column inside. For a nonsingleton component, this gives a strictly
smaller union of supports.

## Main definitions

* `endComponents` selects singleton components and components whose touching rows agree outside.
* `columnSupport` consists of the rows fixing a coordinate.
* `side` selects the rows fixing a coordinate to a given bit.

## Main results

* `columnSupport_subset_side_of_reachable` propagates containment in a side along
  paths in other components.
* `exists_endComponent` finds an end component within any set of rows containing
  all the supports of some component.
-/

namespace Cslib.BitString.SubcubePartition

open Finset
open Cslib.ForMathlib.SimpleGraph (isolated_supp_eq)

variable {ι : Type*} {P : Finset (PartialAssignment ι)} {U : Set ι}

/-- A component is counted if it is a singleton or if all rows touching it agree
on the retained coordinates outside it. -/
@[expose] public def endComponents (P : Finset (PartialAssignment ι)) (U : Set ι) :
    Set ((crossingGraph P).induce U).ConnectedComponent :=
  {c | c.supp.ncard = 1 ∨
    ∀ ρ ∈ P, ∀ σ ∈ P, (∃ i ∈ c.supp, ρ i.val ≠ none) →
      (∃ j ∈ c.supp, σ j.val ≠ none) → ∀ x : U, x ∉ c.supp → ρ x.val = σ x.val}

/-- The rows of the family fixing coordinate `i`. -/
@[expose] public def columnSupport (P : Finset (PartialAssignment ι)) (i : ι) :
    Finset (PartialAssignment ι) :=
  P.filter fun ρ => ρ i ≠ none

/-- The rows of the family fixing coordinate `i` to `b`. -/
@[expose] public def side (P : Finset (PartialAssignment ι)) (i : ι) (b : Bool) :
    Finset (PartialAssignment ι) :=
  P.filter fun ρ => ρ i = some b

/-- Each side belongs to the support of its column. -/
public theorem side_subset (P : Finset (PartialAssignment ι)) (i : ι) (b : Bool) :
    side P i b ⊆ columnSupport P i :=
  monotone_filter_right P fun _ _ hb => by simp [hb]

/-- A common row pins down the side of the larger column containing the smaller. -/
public theorem nested_of_not_adj {ρ : PartialAssignment ι} {i j : ι} {b c : Bool}
    (hne : i ≠ j) (hna : ¬ (crossingGraph P).Adj i j) (hρ : ρ ∈ P)
    (hi : ρ i = some b) (hj : ρ j = some c) :
    columnSupport P i ⊆ side P j c ∨ columnSupport P j ⊆ side P i b := by
  have sub {u v : ι} {d e : Bool} (hu : ρ u = some d) (hv : ρ v = some e)
      (h : ∃ a, ∀ σ ∈ P, σ u ≠ none → σ v = some a) : columnSupport P u ⊆ side P v e := by
    obtain ⟨a, ha⟩ := h
    have : a = e := Option.some.inj ((ha ρ hρ (by simp [hu])).symm.trans hv)
    subst a
    exact monotone_filter_right P ha
  by_contra h
  exact hna ⟨hne, ⟨ρ, hρ, by simp [hi], by simp [hj]⟩,
    fun hij => h (.inl (sub hi hj hij)), fun hji => h (.inr (sub hj hi hji))⟩

/-- A noncrossing column with support extending beyond a side is constant on it. -/
public theorem constant_on_side {x j : ι} {b : Bool} (hna : ¬ (crossingGraph P).Adj x j)
    (h : ¬ columnSupport P j ⊆ side P x b) :
    ∀ ρ ∈ side P x b, ∀ σ ∈ side P x b, ρ j = σ j := by
  by_cases heq : x = j
  · subst j
    exact fun _ hρ _ hσ => (mem_filter.mp hρ).2.trans (mem_filter.mp hσ).2.symm
  by_cases hex : ∃ τ ∈ side P x b, τ j ≠ none
  · obtain ⟨τ, ht, htj⟩ := hex
    obtain ⟨hτ, htx⟩ := mem_filter.mp ht
    obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp htj
    have hsub := (nested_of_not_adj heq hna hτ htx hc).resolve_right h
    have hfix (ρ) (hρ : ρ ∈ side P x b) : ρ j = some c :=
      (mem_filter.mp (hsub (side_subset P x b hρ))).2
    exact fun ρ hρ σ hσ => (hfix ρ hρ).trans (hfix σ hσ).symm
  push Not at hex
  exact fun ρ hρ σ hσ => (hex ρ hρ).trans (hex σ hσ).symm

/-- If no column in the component of `i` crosses `x`, a side of `x` containing
the support of `i` contains every support in that component. -/
public theorem columnSupport_subset_side_of_reachable {i j : U} {x : ι} {b : Bool}
    (hr : ((crossingGraph P).induce U).Reachable i j)
    (hna : ∀ k : U, ((crossingGraph P).induce U).Reachable i k → ¬ (crossingGraph P).Adj x k)
    (hi : columnSupport P i ⊆ side P x b) : columnSupport P j ⊆ side P x b := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at hr
  induction hr with
  | refl => exact hi
  | @tail k l hr hkl hk =>
    have hxl := hna l ((SimpleGraph.reachable_iff_reflTransGen _ _).mpr (hr.tail hkl))
    obtain ⟨_, ⟨ρ, hρ, hρk, hρl⟩, hnc, _⟩ := hkl
    by_contra hl
    obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp hρl
    apply hnc
    refine ⟨a, fun σ hσ hσk => ?_⟩
    exact (constant_on_side hxl hl _ (hk (mem_filter.mpr ⟨hσ, hσk⟩))
      _ (hk (mem_filter.mpr ⟨hρ, hρk⟩))).trans ha

open Classical in
private noncomputable def componentRows (c : ((crossingGraph P).induce U).ConnectedComponent) :
    Finset (PartialAssignment ι) :=
  P.filter fun ρ => ∃ i ∈ c.supp, ρ i.val ≠ none

variable {c : ((crossingGraph P).induce U).ConnectedComponent}

private theorem componentRows_subset_iff {R : Finset (PartialAssignment ι)} :
    componentRows c ⊆ R ↔ ∀ i ∈ c.supp, ∀ ρ ∈ P, ρ i.val ≠ none → ρ ∈ R := by
  classical
  refine ⟨fun h i hi ρ hρ hρi => h (mem_filter.mpr ⟨hρ, i, hi, hρi⟩), ?_⟩
  intro h ρ hρ
  obtain ⟨hρ, i, hi, hρi⟩ := mem_filter.mp hρ
  exact h i hi ρ hρ hρi

/-- Containment of one support in a side of an outside column extends to the component. -/
private theorem componentRows_subset_side {i x : U} {b : Bool}
    (hi : i ∈ c.supp) (hx : x ∉ c.supp) (hs : columnSupport P i ⊆ side P x b) :
    componentRows c ⊆ side P x b := by
  refine componentRows_subset_iff.mpr fun j hj ρ hρ hρj =>
    columnSupport_subset_side_of_reachable (c.reachable_of_mem_supp hi hj) ?_
      hs (mem_filter.mpr ⟨hρ, hρj⟩)
  intro k hk h
  have hadj : ((crossingGraph P).induce U).Adj x k := h
  exact hx ((SimpleGraph.ConnectedComponent.sound (hadj.reachable.trans hk.symm)).trans hi)

/-- An internal column fixed throughout a component would have no incident edges. -/
private theorem not_subset_side_of_mem {i : U} (hi : i ∈ c.supp) (hc : c.supp.ncard ≠ 1)
    (b : Bool) : ¬ componentRows c ⊆ side P i b := by
  intro hs
  have hiso : ((crossingGraph P).induce U).IsIsolated i := by
    intro j hadj
    have hj := c.mem_supp_of_adj_mem_supp hi hadj
    obtain ⟨_, _, _, h⟩ := hadj
    exact h ⟨b, fun ρ hρ hρj =>
      (mem_filter.mp (componentRows_subset_iff.mp hs j hj ρ hρ hρj)).2⟩
  apply hc
  rw [← (c.mem_supp_iff i).mp hi, isolated_supp_eq hiso, Set.ncard_singleton]

/-- A set of rows that contains all the column supports of some connected component
also contains all the column supports of an end component. -/
public theorem exists_endComponent (R : Finset (PartialAssignment ι))
    (hex : ∃ c : ((crossingGraph P).induce U).ConnectedComponent,
      ∀ i ∈ c.supp, ∀ ρ ∈ P, ρ i.val ≠ none → ρ ∈ R) :
    ∃ c ∈ endComponents P U, ∀ i ∈ c.supp, ∀ ρ ∈ P, ρ i.val ≠ none → ρ ∈ R := by
  let G := (crossingGraph P).induce U
  -- Column supports are finite even if the set of retained coordinates is infinite.
  classical
  obtain ⟨c, hmin⟩ := exists_minimalFor_of_wellFoundedLT
    (fun c : G.ConnectedComponent => componentRows c ⊆ R) componentRows
    (hex.imp fun _ h => componentRows_subset_iff.mpr h)
  refine ⟨c, ?_, componentRows_subset_iff.mp hmin.prop⟩
  by_cases hc : c.supp.ncard = 1
  · exact .inl hc
  refine .inr ?_
  intro ρ hρ σ hσ hρc hσc x hx
  have hmρ : ρ ∈ componentRows c := mem_filter.mpr ⟨hρ, hρc⟩
  have hmσ : σ ∈ componentRows c := mem_filter.mpr ⟨hσ, hσc⟩
  by_cases hfix : ∃ τ ∈ componentRows c, τ x ≠ none
  · obtain ⟨τ, ht, htx⟩ := hfix
    obtain ⟨hτ, i, hi, hti⟩ := mem_filter.mp ht
    obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp hti
    obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp htx
    have hne : i.val ≠ x.val := fun he => hx (Subtype.ext he ▸ hi)
    have hna : ¬ G.Adj i x := fun h => hx (c.mem_supp_of_adj_mem_supp hi h)
    rcases nested_of_not_adj hne hna hτ ha hb with hs | hs
    · have hsub := componentRows_subset_side hi hx hs
      exact (mem_filter.mp (hsub hmρ)).2.trans (mem_filter.mp (hsub hmσ)).2.symm
    · have hix : i ∉ (G.connectedComponentMk x).supp := fun h =>
        hx (SimpleGraph.ConnectedComponent.eq_of_common_vertex h hi)
      have hsub := componentRows_subset_side (c := G.connectedComponentMk x) (i := x) rfl hix hs
      have hin : side P i a ⊆ componentRows c := by
        intro μ hμ
        obtain ⟨hμ, hμi⟩ := mem_filter.mp (side_subset P i a hμ)
        exact mem_filter.mpr ⟨hμ, i, hi, hμi⟩
      have hle := hsub.trans hin
      have hback : componentRows c ⊆ componentRows (G.connectedComponentMk x) :=
        hmin.le_of_le (hle.trans hmin.prop) hle
      exact (not_subset_side_of_mem hi hc a (hback.trans hsub)).elim
  push Not at hfix
  exact (hfix ρ hmρ).trans (hfix σ hmσ).symm

end Cslib.BitString.SubcubePartition
