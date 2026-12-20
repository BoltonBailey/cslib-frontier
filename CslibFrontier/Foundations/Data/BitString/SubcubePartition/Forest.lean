/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.SubcubePartition.Basic
public import CslibFrontier.Foundations.Data.BitString.SubcubePartition.EndComponent
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.MatchingDeletion
import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Isolated coordinates and repeated patterns

After retaining a nonempty set of coordinates, take the two sides of each isolated
coordinate in the induced crossing graph, together with the whole family of rows.
These regions form a laminar family. Allow any set of components that includes all
end components. In each region containing a column support, choose a largest support
among those in allowed components. Its connected component cannot occur as the choice
for another region. In each remaining region all rows have the same retained pattern,
so we can discard at least one row while keeping a representative of every pattern.

## Main results

* `Nonsingular.isolates_le_end` bounds the number of isolated coordinates using end
  components and the loss in row count upon restriction. `Nonsingular.isolates_le`
  gives the bound in terms of all components.
* `IsPartition.exists_selector` extracts a splitting coordinate when this bound is
  tight on the full set of coordinates and the graph has an isolated vertex.
-/

namespace Cslib.BitString.SubcubePartition

open Finset
open Cslib.ForMathlib.SimpleGraph (isolated_supp_eq ncard_isolated_univ)

variable {ι : Type*} {P : Finset (PartialAssignment ι)} {U : Set ι}

private theorem side_strict (h : Nonsingular P) (i : ι) (b : Bool) :
    side P i b ⊂ columnSupport P i := by
  obtain ⟨ρ, hρ⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) (h i (!b)))
  refine ⟨side_subset P i b, fun hsub => ?_⟩
  have := (mem_filter.mp (hsub (side_subset P i (!b) hρ))).2
  simp [(mem_filter.mp hρ).2] at this

/-- The root and the two sides of each isolated retained coordinate. -/
private abbrev Region (P : Finset (PartialAssignment ι)) (U : Set ι) :=
  Option ({i : U // ((crossingGraph P).induce U).IsIsolated i} × Bool)

private theorem card_region (P : Finset (PartialAssignment ι)) (U : Set ι) [Finite U] :
    Nat.card (Region P U) =
      2 * {i : U | ((crossingGraph P).induce U).IsIsolated i}.ncard + 1 := by
  rw [Finite.card_option, Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool,
    Nat.mul_comm]
  rfl

private def rows (P : Finset (PartialAssignment ι)) {U : Set ι} :
    Region P U → Finset (PartialAssignment ι)
  | none => P
  | some (i, b) => side P i.val b

/-- Two intersecting regions have an isolated column whose support strictly contains
the smaller region and lies in the larger one. -/
private theorem nested_regions (h : Nonsingular P) {s t : Region P U} (hne : s ≠ t)
    {ρ : PartialAssignment ι} (hs : ρ ∈ rows P s) (ht : ρ ∈ rows P t) :
    (∃ i : U, ((crossingGraph P).induce U).IsIsolated i ∧
      rows P s ⊂ columnSupport P i ∧ columnSupport P i ⊆ rows P t) ∨
    (∃ j : U, ((crossingGraph P).induce U).IsIsolated j ∧
      rows P t ⊂ columnSupport P j ∧ columnSupport P j ⊆ rows P s) := by
  rcases s with _ | ⟨i, b⟩ <;> rcases t with _ | ⟨j, c⟩
  · exact (hne rfl).elim
  · exact .inr ⟨j.val, j.property, side_strict h j.val c, filter_subset _ _⟩
  · exact .inl ⟨i.val, i.property, side_strict h i.val b, filter_subset _ _⟩
  · obtain ⟨hρ, hi⟩ := mem_filter.mp hs
    obtain ⟨_, hj⟩ := mem_filter.mp ht
    have hij : (i.val : ι) ≠ j.val := by
      intro heq
      have : i = j := Subtype.ext (Subtype.ext heq)
      subst j
      exact hne (by rw [Option.some.inj (hi.symm.trans hj)])
    exact (nested_of_not_adj hij (i.property j.val) hρ hi hj).imp
      (fun hi => ⟨i.val, i.property, side_strict h i.val b, hi⟩)
      (fun hj => ⟨j.val, j.property, side_strict h j.val c, hj⟩)

/-- Containment in a region propagates along edges, hence along walks. -/
private theorem column_subset_of_reachable {s : Region P U} {i j : U}
    (hr : ((crossingGraph P).induce U).Reachable i j) (hi : columnSupport P i ⊆ rows P s) :
    columnSupport P j ⊆ rows P s := by
  rcases s with _ | ⟨x, b⟩
  · exact filter_subset _ _
  · exact columnSupport_subset_side_of_reachable hr (fun k _ => x.property k) hi

variable {E : Set ((crossingGraph P).induce U).ConnectedComponent}

/-- A region selects the component of a largest support inside it among components
in `E`. A region with no support selects a row among the discarded duplicates `D`. -/
private def Selects (s : Region P U) {D : Finset (PartialAssignment ι)} :
    E ⊕ D → Prop
  | .inl C => ∃ i : U, ((crossingGraph P).induce U).connectedComponentMk i = C.val ∧
      columnSupport P i ⊆ rows P s ∧
      ∀ j : U, ((crossingGraph P).induce U).connectedComponentMk j ∈ E →
        columnSupport P j ⊆ rows P s → (columnSupport P j).card ≤ (columnSupport P i).card
  | .inr ρ => ρ.val ∈ rows P s ∧ ∀ i : U, ¬ columnSupport P i ⊆ rows P s

private theorem selects_unique (h : Nonsingular P) (hE : endComponents P U ⊆ E)
    {s t : Region P U} {D : Finset (PartialAssignment ι)} {x : E ⊕ D}
    (hs : Selects s x) (ht : Selects t x) : s = t := by
  by_contra hne
  cases x with
  | inl C =>
    have allowed {k : U} (hk : ((crossingGraph P).induce U).IsIsolated k) :
        ((crossingGraph P).induce U).connectedComponentMk k ∈ E :=
      hE (.inl (Set.ncard_eq_one.mpr ⟨_, isolated_supp_eq hk⟩))
    obtain ⟨i, hic, hi, hmax⟩ := hs
    obtain ⟨j, hjc, hj, hmax'⟩ := ht
    have hji := SimpleGraph.ConnectedComponent.exact (hjc.trans hic.symm)
    have hit := column_subset_of_reachable hji hj
    have hjs := column_subset_of_reachable hji.symm hi
    obtain ⟨ρ, hρ, hρi⟩ := h.tight i
    have hmem : ρ ∈ columnSupport P i := mem_filter.mpr ⟨hρ, hρi⟩
    rcases nested_regions h hne (hi hmem) (hit hmem) with ⟨k, hk, hsk, hkt⟩ | ⟨k, hk, htk, hks⟩
    · exact (lt_of_le_of_lt (card_le_card hjs) (card_lt_card hsk)).not_ge
        (hmax' k (allowed hk) hkt)
    · exact (lt_of_le_of_lt (card_le_card hit) (card_lt_card htk)).not_ge
        (hmax k (allowed hk) hks)
  | inr ρ =>
    obtain ⟨hρ, hs⟩ := hs
    obtain ⟨hρ', ht⟩ := ht
    rcases nested_regions h hne hρ hρ' with ⟨i, _, _, hi⟩ | ⟨i, _, _, hi⟩
    · exact ht i hi
    · exact hs i hi

open Classical in
private theorem exists_selection [Finite U] (h : Nonsingular P) (hu : U.Nonempty)
    (hE : endComponents P U ⊆ E)
    {R : Finset (PartialAssignment ι)}
    (hinj : Set.InjOn (fun ρ : PartialAssignment ι => fun i : U => ρ i) R)
    (s : Region P U) :
    ∃ x : E ⊕ ↥(P \ R), Selects s x := by
  let G := (crossingGraph P).induce U
  let A := {i : U | G.connectedComponentMk i ∈ E ∧ columnSupport P i ⊆ rows P s}
  by_cases ha : A.Nonempty
  · obtain ⟨i, hi, hmax⟩ := A.exists_max_image (fun i => (columnSupport P i).card) A.toFinite ha
    exact ⟨.inl ⟨_, hi.1⟩, i, rfl, hi.2, fun j hj hsub => hmax j ⟨hj, hsub⟩⟩
  have hn (i : U) : ¬ columnSupport P i ⊆ rows P s := by
    intro hi
    obtain ⟨c, hc, hsub⟩ := exists_endComponent (P := P) (U := U) (rows P s)
      ⟨G.connectedComponentMk i, fun j hj ρ hρ hjρ =>
        column_subset_of_reachable (SimpleGraph.ConnectedComponent.exact hj).symm hi
          (mem_filter.mpr ⟨hρ, hjρ⟩)⟩
    obtain ⟨j, rfl⟩ := c.exists_rep
    exact ha ⟨j, hE hc, fun ρ hρ => hsub j rfl ρ (mem_filter.mp hρ).1 (mem_filter.mp hρ).2⟩
  rcases s with _ | ⟨i, b⟩
  · obtain ⟨u, hu⟩ := hu
    exact (hn ⟨u, hu⟩ (filter_subset _ _)).elim
  have hex : ∃ ρ ∈ side P i.val b, ρ ∉ R := by
    by_contra! hR
    obtain ⟨ρ, hρ, σ, hσ, hne⟩ := one_lt_card.mp (h i.val b)
    exact hne (hinj (hR ρ hρ) (hR σ hσ) (funext fun j =>
      constant_on_side (i.property j) (hn j) ρ hρ σ hσ))
  obtain ⟨ρ, hρ, hρR⟩ := hex
  exact ⟨.inr ⟨ρ, mem_sdiff.mpr ⟨(mem_filter.mp hρ).1, hρR⟩⟩, hρ, hn⟩

open Classical in
private theorem exists_injection [Finite U] (h : Nonsingular P) (hu : U.Nonempty)
    (hE : endComponents P U ⊆ E)
    {R : Finset (PartialAssignment ι)}
    (hinj : Set.InjOn (fun ρ : PartialAssignment ι => fun i : U => ρ i) R) :
    ∃ g : Region P U → E ⊕ ↥(P \ R),
      Function.Injective g ∧ ∀ s, Selects s (g s) := by
  choose g hg using exists_selection h hu hE hinj
  refine ⟨g, ?_, hg⟩
  intro s t heq
  exact selects_unique h hE (heq ▸ hg s) (hg t)

/-- Twice the number of isolates, plus one for the root, is at most the number of
end components plus the number of rows lost on retaining `U`. -/
public theorem Nonsingular.isolates_le_end (h : Nonsingular P) (U : Set ι) [Finite U]
    (hu : U.Nonempty) :
    2 * {i : U | ((crossingGraph P).induce U).IsIsolated i}.ncard + 1 +
      (patterns P U).card ≤ P.card + (endComponents P U).ncard := by
  classical
  let f := fun ρ : PartialAssignment ι => fun i : U => ρ i
  have hsurj : Set.SurjOn f P (patterns P U) := by
    simpa only [patterns, f, coe_image] using Set.surjOn_image f (P : Set (PartialAssignment ι))
  obtain ⟨R, hR, hinj, himg⟩ := exists_subset_injOn_image_eq_of_surjOn _ _ hsurj
  obtain ⟨g, hg, _⟩ := exists_injection h hu (Set.Subset.refl _) hinj
  have hcount := Nat.card_le_card_of_injective g hg
  rw [card_region, Nat.card_sum, Nat.card_coe_set_eq, Nat.card_eq_finsetCard] at hcount
  have hcard := card_sdiff_add_card_eq_card (coe_subset.mp hR)
  rw [← himg, card_image_of_injOn hinj]
  omega

/-- Each end component is a connected component, giving the bound with all components. -/
public theorem Nonsingular.isolates_le (h : Nonsingular P) (U : Set ι) [Finite U]
    (hu : U.Nonempty) :
    2 * {i : U | ((crossingGraph P).induce U).IsIsolated i}.ncard + 1 +
      (patterns P U).card ≤ P.card + Nat.card ((crossingGraph P).induce U).ConnectedComponent :=
  (h.isolates_le_end U hu).trans (Nat.add_le_add_left (Set.ncard_le_card _) _)

/-- With no slack every component is selected. An isolated coordinate maximizing
support among the isolates must be selected at the root. -/
private theorem exists_largest_isolate [Finite ι] (h : Nonsingular P)
    (hiso : ∃ i, (crossingGraph P).IsIsolated i)
    (heq : 2 * {i | (crossingGraph P).IsIsolated i}.ncard + 1 =
      Nat.card (crossingGraph P).ConnectedComponent) :
    ∃ i, (crossingGraph P).IsIsolated i ∧
      ∀ j, (columnSupport P j).card ≤ (columnSupport P i).card := by
  classical
  let U : Set ι := Set.univ
  let G := (crossingGraph P).induce U
  let A := {i : U | G.IsIsolated i}
  obtain ⟨u, hu⟩ := hiso
  have hU : U.Nonempty := ⟨u, Set.mem_univ _⟩
  have hinj : Set.InjOn (fun ρ : PartialAssignment ι => fun i : U => ρ i) P :=
    fun _ _ _ _ he => funext fun i => congrFun he ⟨i, Set.mem_univ _⟩
  obtain ⟨g, hg, hsel⟩ := exists_injection h hU (Set.subset_univ _) hinj
  have hc : Nat.card (Region P U) =
      Nat.card (↥(Set.univ : Set G.ConnectedComponent) ⊕ ↥(P \ P)) := by
    dsimp only [G, U]
    rw [card_region, Nat.card_sum, Nat.card_univ, Nat.card_eq_finsetCard, Finset.sdiff_self,
      card_empty, ncard_isolated_univ,
      Nat.card_congr (SimpleGraph.induceUnivIso _).connectedComponentEquiv, heq, Nat.add_zero]
  have hA : A.Nonempty := ⟨⟨u, Set.mem_univ _⟩, fun j => hu j⟩
  obtain ⟨i, hi, hmax⟩ := A.exists_max_image (fun i => (columnSupport P i).card) A.toFinite hA
  obtain ⟨s, hs⟩ := (hg.bijective_of_nat_card_le hc.ge).surjective
    (.inl ⟨G.connectedComponentMk i, Set.mem_univ _⟩)
  have hchosen := hsel s
  rw [hs] at hchosen
  obtain ⟨j, hji, hsub, hlarge⟩ := hchosen
  have hj : j ∈ (G.connectedComponentMk i).supp := hji
  rw [isolated_supp_eq hi, Set.mem_singleton_iff] at hj
  subst j
  rcases s with _ | ⟨k, b⟩
  · exact ⟨i, fun j => hi ⟨j, Set.mem_univ _⟩,
      fun j => hlarge ⟨j, Set.mem_univ _⟩ (Set.mem_univ _) (filter_subset _ _)⟩
  · have hlt := lt_of_le_of_lt (card_le_card hsub) (card_lt_card (side_strict h k.val b))
    exact (hlt.not_ge (hmax k.val k.property)).elim

/-- When the isolate bound is tight on the full coordinate set and an isolate exists,
one coordinate is fixed in every row and separates all other coordinates into two sides. -/
public theorem IsPartition.exists_selector [Finite ι] (hp : IsPartition P) (h : Nonsingular P)
    (hiso : ∃ i, (crossingGraph P).IsIsolated i)
    (heq : 2 * {i | (crossingGraph P).IsIsolated i}.ncard + 1 =
      Nat.card (crossingGraph P).ConnectedComponent) :
    ∃ i, (∀ ρ ∈ P, ρ i ≠ none) ∧ ∀ j ≠ i, ∃ b, ∀ ρ ∈ P, ρ j ≠ none → ρ i = some b := by
  obtain ⟨i, hi, hmax⟩ := exists_largest_isolate h hiso heq
  have nested (j : ι) (hne : j ≠ i) (hj : ∃ ρ ∈ P, ρ i ≠ none ∧ ρ j ≠ none) :
      ∃ b, ∀ ρ ∈ P, ρ j ≠ none → ρ i = some b := by
    by_contra hji
    apply hi j
    refine ⟨hne.symm, hj, ?_, hji⟩
    rintro ⟨b, hb⟩
    have hsub : columnSupport P i ⊆ side P j b := monotone_filter_right P hb
    exact (lt_of_le_of_lt (card_le_card hsub) (card_lt_card (side_strict h j b))).not_ge (hmax j)
  have hfull (ρ) (hρ : ρ ∈ P) : ρ i ≠ none := by
    intro hr
    obtain ⟨σ, hσ, hσi⟩ := h.tight i
    have hne : ρ ≠ σ := fun he => hσi (he ▸ hr)
    obtain ⟨j, hρj, hσj, _⟩ := hp.conflict hρ hσ hne
    obtain ⟨b, hb⟩ := nested j (fun he => hρj (he ▸ hr)) ⟨σ, hσ, hσi, hσj⟩
    exact Option.some_ne_none b ((hb ρ hρ hρj).symm.trans hr)
  refine ⟨i, hfull, fun j hji => ?_⟩
  obtain ⟨ρ, hρ, hj⟩ := h.tight j
  exact nested j hji ⟨ρ, hρ, hfull ρ hρ, hj⟩

end Cslib.BitString.SubcubePartition
