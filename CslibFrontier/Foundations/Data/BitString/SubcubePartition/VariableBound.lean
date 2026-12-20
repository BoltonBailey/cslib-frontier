/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Berge
public import CslibFrontier.Foundations.Data.BitString.SubcubePartition.Basic
public import CslibFrontier.Foundations.Data.BitString.SubcubePartition.SearchBlocks
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.MatchingDeletion
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TutteBerge
import CslibFrontier.Foundations.Data.BitString.SubcubePartition.Forest
import CslibFrontier.Foundations.Data.BitString.SubcubePartition.Rank

/-!
# The variable bound for nonsingular hitting formulas

Write `m` for the number of cells and `n` for the number of coordinates. A maximum
matching of size `q` in the crossing graph satisfies `1 + n + q ≤ m` by orthogonality.
After a Tutte–Berge deletion, we keep at most three vertices of each end component and
at most two of each other component. Applying the rank bound after deletion gives
`3n + 2 ≤ m + 3q + u`, where `u` vertices are retained. Combining
these inequalities gives `5n + 5 + (n - u) ≤ 4m`. Equality in `5n + 5 ≤ 4m` forces a selector
coordinate except in dimension three.

## Main results

* `IsPartition.matching_bounds` retains the dependence on the matching size.
* `IsPartition.variable_bound` states the bound in terms of the deficiency.
* `IsPartition.exists_search_blocks` controls the crossing graph near equality.
* `IsPartition.selector_of_equality` identifies the root in the equality case.
-/

public section

namespace Cslib.BitString.SubcubePartition

open SimpleGraph Cslib.ForMathlib.SimpleGraph.Subgraph
open Cslib.ForMathlib.SimpleGraph (exists_small_components_subset ncard_isolated_univ)

variable {ι : Type*} [Fintype ι] {P : Finset (PartialAssignment ι)}

omit [Fintype ι] in
private theorem odd_after_deletion (G : SimpleGraph ι) (S : Set ι) :
    ((⊤ : G.Subgraph).deleteVerts S).coe.oddComponents.ncard =
      (G.induce Sᶜ).oddComponents.ncard := by
  have he : ((⊤ : G.Subgraph).deleteVerts S).coe =
      G.induce ((⊤ : G.Subgraph).deleteVerts S).verts := by
    ext v w
    exact ⟨fun h => ((⊤ : G.Subgraph).deleteVerts S).adj_sub h,
      fun h => Subgraph.deleteVerts_adj.mpr ⟨trivial, v.property.2, trivial, w.property.2, h⟩⟩
  rw [he, show ((⊤ : G.Subgraph).deleteVerts S).verts = Sᶜ by ext; simp]

omit [Fintype ι] in
private theorem full_rank [Finite ι] (h : IsPartition P) (ht : Tight P)
    {M : (crossingGraph P).Subgraph} (hm : M.IsMatching) :
    1 + Nat.card ι + M.edgeSet.ncard ≤ P.card := by
  have hr := h.rank_le ht Set.univ M hm (Set.subset_univ _)
  rw [Set.ncard_univ] at hr
  simpa only [patterns_card_univ] using hr

omit [Fintype ι] in
private theorem exists_blocks (P : Finset (PartialAssignment ι)) (S : Set ι) [Finite S] :
    ∃ U : Finset ι, (U : Set ι) ⊆ S ∧ HasSearchBlocks P U ∧
      2 * ((crossingGraph P).induce S).oddComponents.ncard + (endComponents P S).ncard ≤
        U.card + 2 * {v | ((crossingGraph P).induce S).IsIsolated v}.ncard := by
  obtain ⟨U, hU, hblocks, hcount⟩ :=
    exists_small_components_subset (crossingGraph P) S (endComponents P S)
  refine ⟨U, hU, ?_, hcount⟩
  intro i hi
  obtain ⟨T, hT, hiT, hsize, hclosed, htriple⟩ := hblocks i hi
  refine ⟨T, hT, hiT, hsize, hclosed, ?_⟩
  intro hthree
  obtain ⟨c, hc, hTc, hrest⟩ := htriple hthree
  rcases hc with hsing | hend
  · have hle := Set.ncard_le_ncard hTc (c.supp.toFinite.image Subtype.val)
    rw [Set.ncard_coe_finset, Set.ncard_image_of_injective _ Subtype.val_injective] at hle
    omega
  rintro ρ hρ σ hσ ⟨u, hu, huρ⟩ ⟨v, hv, hvσ⟩ j hj hjT
  obtain ⟨x, hx, rfl⟩ := hTc hu
  obtain ⟨y, hy, rfl⟩ := hTc hv
  exact hend ρ hρ σ hσ ⟨x, hx, huρ⟩ ⟨y, hy, hvσ⟩ ⟨j, hU hj⟩
    (fun h => hrest j hj hjT _ h rfl)

variable [Nonempty ι]

omit [Fintype ι] in
private theorem exists_deletion [Finite ι] (h : IsPartition P) (hs : Nonsingular P)
    {M : (crossingGraph P).Subgraph} (hm : IsMaximumMatching M) :
    ∃ (S : Set ι) (U : Finset ι), S.ncard + U.card ≤ Nat.card ι ∧
      HasSearchBlocks P U ∧
      3 * Nat.card ι + 2 ≤ P.card + 3 * M.edgeSet.ncard + U.card ∧
      (5 * Nat.card ι + 5 = 4 * P.card →
        2 * {i | ((crossingGraph P).induce Sᶜ).IsIsolated i}.ncard + 1 =
          Nat.card ((crossingGraph P).induce Sᶜ).ConnectedComponent) ∧
      2 * M.edgeSet.ncard + ((crossingGraph P).induce Sᶜ).oddComponents.ncard =
        Nat.card ι + S.ncard := by
  obtain ⟨S, he⟩ := hm.exists_ncard_verts_add_ncard_oddComponents_eq
  rw [IsMatching.ncard_verts_eq_two_mul hm.isMatching, odd_after_deletion] at he
  have hc := Set.ncard_add_ncard_compl S
  have hu : (Sᶜ).Nonempty := by
    have ho := Set.ncard_le_card ((crossingGraph P).induce Sᶜ).oddComponents
    have hle := Nat.card_le_card_of_surjective
      ((crossingGraph P).induce Sᶜ).connectedComponentMk (fun c => c.exists_rep)
    rw [Nat.card_coe_set_eq] at hle
    have hv := Set.ncard_le_card M.verts
    rw [IsMatching.ncard_verts_eq_two_mul hm.isMatching] at hv
    have := Nat.card_pos (α := ι)
    exact (Set.ncard_pos (Set.toFinite _)).mp (by omega)
  obtain ⟨N, hn, hnS, hl⟩ := IsMatching.exists_subset_compl hm.isMatching S
  have hr := h.rank_le hs.tight Sᶜ N hn hnS
  have hi := hs.isolates_le_end Sᶜ hu
  obtain ⟨U, hU, hsmall, hw⟩ := exists_blocks P Sᶜ
  have hcard := Set.ncard_le_ncard hU
  rw [Set.ncard_coe_finset] at hcard
  refine ⟨S, U, by omega, hsmall, by omega, ?_, he⟩
  intro hEq
  have hfull := full_rank h hs.tight hm.isMatching
  -- Equality also forces the isolate bound for all components to be tight.
  have hi' := hs.isolates_le Sᶜ hu
  obtain ⟨W, hW, _, hall⟩ := exists_small_components_subset (crossingGraph P) Sᶜ Set.univ
  have hcW := Set.ncard_le_ncard hW
  rw [Set.ncard_coe_finset] at hcW
  rw [Set.ncard_univ] at hall
  omega

/-- The rank and deletion bounds for a maximum matching of the crossing graph. -/
theorem IsPartition.matching_bounds (h : IsPartition P) (hs : Nonsingular P)
    {M : (crossingGraph P).Subgraph} (hm : IsMaximumMatching M) :
    1 + Fintype.card ι + M.edgeSet.ncard ≤ P.card ∧
      2 * Fintype.card ι + 2 ≤ P.card + 3 * M.edgeSet.ncard := by
  rw [← Nat.card_eq_fintype_card]
  obtain ⟨_, _, hu, _, hl, -⟩ := exists_deletion h hs hm
  exact ⟨full_rank h hs.tight hm.isMatching, by omega⟩

/-- With `k = m - n`, a nonsingular partition on a nonempty coordinate type has
at most `4k - 5` occurring variables. The additive form avoids truncated subtraction. -/
theorem IsPartition.variable_bound (h : IsPartition P) (hs : Nonsingular P) :
    5 * Fintype.card ι + 5 ≤ 4 * P.card := by
  obtain ⟨M, hm⟩ := Cslib.ForMathlib.SimpleGraph.exists_isMaximumMatching (crossingGraph P)
  obtain ⟨hl, hr⟩ := h.matching_bounds hs hm
  omega

omit [Nonempty ι] in
/-- Deleting at most the slack in the variable bound leaves a crossing graph in which
each component contains at most three coordinates. All rows that touch a triple agree on
the other retained coordinates. -/
theorem IsPartition.exists_search_blocks (h : IsPartition P) (hs : Nonsingular P) :
    ∃ U : Finset ι, Fintype.card ι - U.card ≤ 4 * P.card - (5 * Fintype.card ι + 5) ∧
      HasSearchBlocks P U := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨∅, by simp, by simp [HasSearchBlocks]⟩
  rw [← Nat.card_eq_fintype_card]
  obtain ⟨M, hm⟩ := Cslib.ForMathlib.SimpleGraph.exists_isMaximumMatching (crossingGraph P)
  obtain ⟨_, U, _, hsmall, hl, -⟩ := exists_deletion h hs hm
  have hr := full_rank h hs.tight hm.isMatching
  exact ⟨U, by omega, hsmall⟩

omit [Nonempty ι] in
/-- In equality above dimension three there is an everywhere fixed coordinate, with
every other variable confined to just one of its two branches. -/
theorem IsPartition.selector_of_equality (h : IsPartition P) (hs : Nonsingular P)
    (hn : 3 < Fintype.card ι) (he : 5 * Fintype.card ι + 5 = 4 * P.card) :
    ∃ i, (∀ ρ ∈ P, ρ i ≠ none) ∧ ∀ j ≠ i, ∃ b, ∀ ρ ∈ P, ρ j ≠ none → ρ i = some b := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  rw [← Nat.card_eq_fintype_card] at hn he
  obtain ⟨M, hm⟩ := Cslib.ForMathlib.SimpleGraph.exists_isMaximumMatching (crossingGraph P)
  obtain ⟨S, _, hu, _, hl, heq, ho⟩ := exists_deletion h hs hm
  have hr := full_rank h hs.tight hm.isMatching
  have hs0 : S = ∅ := (Set.ncard_eq_zero (Set.toFinite _)).mp (by omega)
  subst S
  specialize heq he
  rw [Set.compl_empty, ncard_isolated_univ,
    Nat.card_congr (induceUnivIso _).connectedComponentEquiv] at heq
  rw [Set.compl_empty, Set.ncard_empty,
    Cslib.ForMathlib.SimpleGraph.Iso.ncard_oddComponents_eq (induceUnivIso _)] at ho
  apply h.exists_selector hs _ heq
  have := Set.ncard_le_card (crossingGraph P).oddComponents
  exact (Set.ncard_pos (Set.toFinite {i | (crossingGraph P).IsIsolated i})).mp (by omega)

end Cslib.BitString.SubcubePartition
