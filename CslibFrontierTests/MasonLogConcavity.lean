/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module

import CslibFrontier.Foundations.Combinatorics.Matroid.MasonLogConcavity
import Mathlib.Combinatorics.Matroid.Constructions
import Mathlib.Combinatorics.Matroid.IndepAxioms
import Mathlib.Tactic.FinCases

/-!
# Ordinary-import module tests for Mason's second conjecture and spanning-forest log-concavity

Exercises the public API of `CslibFrontier.Foundations.Combinatorics.Matroid.MasonLogConcavity`
under module encapsulation (no `import all`):

1. Uniform matroid `U_{2, 4}` on `Fin 4` (`I = [1, 4, 6, 0]`).
2. Non-simple matroid on `Fin 4` with both a loop (`0`) and a parallel pair (`1, 2`), exercising
   inactive elements and parallel equivalence classes (`I = [1, 3, 2, 0]`).
3. Boundary loopy matroid on `Fin 3` (`I = [1, 0, 0]`).
4. Complete graph `K₃` on `Fin 3`: `cycleMatroid` ground set, independent/dependent/self-loop
   witnesses, exact spanning-forest counts (`τ = [1, 3, 3, 0]`), and ultra-log-concavity.
5. Complete graph `K₄` on `Fin 4`: exact spanning-forest counts (`τ = [1, 6, 15, 16, 0]`, matching
   Cayley's `4 ^ 2 = 16` spanning trees) and ultra-log-concavity.
-/

-- This regression module checks ordinary imports and exports no test fixtures.
set_option linter.privateModule false

namespace CslibFrontierTests.MasonLogConcavity

open Finset Set
open Cslib.ForMathlib.Matroid (indepCount indepCount_zero indepCount_eq_card_finset
  mason_ultra_log_concave indepCount_log_concave)
open Cslib.ForMathlib.SimpleGraph (cycleMatroid cycleMatroid_ground cycleMatroid_indep_iff
  spanningForestCount spanningForestCount_eq_indepCount_cycleMatroid
  spanningForestCount_eq_card_finset spanningForestCount_ultra_log_concave
  spanningForestCount_log_concave)

/-! ### 1. Uniform Matroid `U_{2, 4}` -/

private def u24 : Matroid (Fin 4) :=
  (IndepMatroid.ofFinset Set.univ (fun I : Finset (Fin 4) => I.card ≤ 2)
    (by simp)
    (fun _ _ hJ hIJ => (Finset.card_le_card hIJ).trans hJ)
    (fun I J hI hJ hlt => by
      obtain ⟨e, he⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      exact ⟨e, he.1, he.2, by rw [Finset.card_insert_of_notMem he.2]; omega⟩)
    (fun _ _ => Set.subset_univ _)).matroid

private theorem u24_indep_finset_iff (I : Finset (Fin 4)) :
    u24.Indep (I : Set (Fin 4)) ↔ I.card ≤ 2 := by
  simpa only [u24, IndepMatroid.matroid_Indep] using
    (IndepMatroid.ofFinset_indep (α := Fin 4) Set.univ (fun I : Finset (Fin 4) => I.card ≤ 2)
      _ _ _ _ (I := I))

private theorem u24_indepCount_eq (k : ℕ) :
    indepCount u24 k =
      (Finset.univ.filter fun S : Finset (Fin 4) => S.card ≤ 2 ∧ S.card = k).card := by
  classical
  rw [indepCount_eq_card_finset u24 k]
  congr 1; ext S
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, u24_indep_finset_iff]

example : indepCount u24 0 = 1 := indepCount_zero u24

example : indepCount u24 1 = 4 := by
  rw [u24_indepCount_eq]; decide

example : indepCount u24 2 = 6 := by
  rw [u24_indepCount_eq]; decide

example : indepCount u24 3 = 0 := by
  rw [u24_indepCount_eq]; decide

example : (1 + 1) * indepCount u24 2 * indepCount u24 0 ≤ 1 * (indepCount u24 1) ^ 2 :=
  mason_ultra_log_concave u24 (k := 1) le_rfl

example : indepCount u24 3 * indepCount u24 1 ≤ (indepCount u24 2) ^ 2 :=
  indepCount_log_concave u24 (k := 2) (by decide)

/-! ### 2. Matroid with Both a Loop (`0`) and Parallel Elements (`1, 2`) -/

private def loopParPred (I : Finset (Fin 4)) : Prop :=
  (0 : Fin 4) ∉ I ∧ ¬ ((1 : Fin 4) ∈ I ∧ (2 : Fin 4) ∈ I)

private instance instDecidableLoopParPred (I : Finset (Fin 4)) : Decidable (loopParPred I) :=
  inferInstanceAs (Decidable ((0 : Fin 4) ∉ I ∧ ¬ ((1 : Fin 4) ∈ I ∧ (2 : Fin 4) ∈ I)))

private def loopParMatroid : Matroid (Fin 4) :=
  (IndepMatroid.ofFinset Set.univ loopParPred
    (by simp [loopParPred])
    (fun I J hJ hIJ => ⟨fun h0 => hJ.1 (hIJ h0), fun ⟨h1, h2⟩ => hJ.2 ⟨hIJ h1, hIJ h2⟩⟩)
    (fun I J hI hJ hlt => by
      by_cases h3 : (3 : Fin 4) ∈ J ∧ (3 : Fin 4) ∉ I
      · refine ⟨3, h3.1, h3.2, ?_, ?_⟩
        · simp [hI.1]
        · rintro ⟨h1, h2⟩
          exact hI.2 ⟨by simpa using h1, by simpa using h2⟩
      · have hI3 : (3 : Fin 4) ∈ I ∨ (3 : Fin 4) ∉ J := by tauto
        have hI_le : ∀ {K : Finset (Fin 4)}, loopParPred K → K.card ≤ 2 := fun {K} hK => by
          by_cases h1 : (1 : Fin 4) ∈ K
          · have h2 : (2 : Fin 4) ∉ K := fun h2 => hK.2 ⟨h1, h2⟩
            have : K ⊆ {1, 3} := fun x hx => by
              fin_cases x
              · exact absurd hx hK.1
              · simp
              · exact absurd hx h2
              · simp
            exact (Finset.card_le_card this).trans (by decide)
          · have : K ⊆ {2, 3} := fun x hx => by
              fin_cases x
              · exact absurd hx hK.1
              · exact absurd hx h1
              · simp
              · simp
            exact (Finset.card_le_card this).trans (by decide)
        have hJ_le1 : (3 : Fin 4) ∉ J → J.card ≤ 1 := fun h3J => by
          by_cases h1J : (1 : Fin 4) ∈ J
          · have h2J : (2 : Fin 4) ∉ J := fun h2 => hJ.2 ⟨h1J, h2⟩
            have : J ⊆ {1} := fun x hx => by
              fin_cases x
              · exact absurd hx hJ.1
              · simp
              · exact absurd hx h2J
              · exact absurd hx h3J
            exact (Finset.card_le_card this).trans (by decide)
          · have : J ⊆ {2} := fun x hx => by
              fin_cases x
              · exact absurd hx hJ.1
              · exact absurd hx h1J
              · simp
              · exact absurd hx h3J
            exact (Finset.card_le_card this).trans (by decide)
        have hI12 : (1 : Fin 4) ∉ I ∧ (2 : Fin 4) ∉ I := by
          have hJle := hI_le hJ
          constructor <;> intro hmem
          · rcases hI3 with h3I | h3J
            · have h2le : 2 ≤ I.card := by
                have : ({1, 3} : Finset (Fin 4)) ⊆ I := by
                  intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                  rcases hx with rfl | rfl <;> assumption
                exact (by decide : ({1, 3} : Finset (Fin 4)).card = 2) ▸ Finset.card_le_card this
              omega
            · have := hJ_le1 h3J
              have hI1 : 1 ≤ I.card := Finset.card_pos.mpr ⟨1, hmem⟩
              omega
          · rcases hI3 with h3I | h3J
            · have h2le : 2 ≤ I.card := by
                have : ({2, 3} : Finset (Fin 4)) ⊆ I := by
                  intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                  rcases hx with rfl | rfl <;> assumption
                exact (by decide : ({2, 3} : Finset (Fin 4)).card = 2) ▸ Finset.card_le_card this
              omega
            · have := hJ_le1 h3J
              have hI1 : 1 ≤ I.card := Finset.card_pos.mpr ⟨2, hmem⟩
              omega
        have hexJ : (1 : Fin 4) ∈ J ∨ (2 : Fin 4) ∈ J := by
          by_contra hnone
          push Not at hnone
          have hsub : J ⊆ {3} := fun x hx => by
            fin_cases x
            · exact absurd hx hJ.1
            · exact absurd hx hnone.1
            · exact absurd hx hnone.2
            · simp
          rcases hI3 with h3I | h3J
          · have hI1 : 1 ≤ I.card := Finset.card_pos.mpr ⟨3, h3I⟩
            have hJ1 : J.card ≤ 1 := (Finset.card_le_card hsub).trans (by decide)
            omega
          · have hJe : J = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx => by
              have hx3 := Finset.mem_singleton.mp (hsub hx)
              exact h3J (hx3 ▸ hx)
            rw [hJe, Finset.card_empty] at hlt
            omega
        rcases hexJ with h1J | h2J
        · refine ⟨1, h1J, hI12.1, ?_, ?_⟩
          · simp [hI.1]
          · rintro ⟨_, h2⟩
            exact hI12.2 (by simpa using h2)
        · refine ⟨2, h2J, hI12.2, ?_, ?_⟩
          · simp [hI.1]
          · rintro ⟨h1, _⟩
            exact hI12.1 (by simpa using h1))
    (fun _ _ => Set.subset_univ _)).matroid

private theorem loopParMatroid_indep_finset_iff (I : Finset (Fin 4)) :
    loopParMatroid.Indep (I : Set (Fin 4)) ↔ loopParPred I := by
  simpa only [loopParMatroid, IndepMatroid.matroid_Indep] using
    (IndepMatroid.ofFinset_indep (α := Fin 4) Set.univ loopParPred _ _ _ _ (I := I))

private theorem loopParMatroid_indepCount_eq (k : ℕ) :
    indepCount loopParMatroid k =
      (Finset.univ.filter fun S : Finset (Fin 4) => loopParPred S ∧ S.card = k).card := by
  classical
  rw [indepCount_eq_card_finset loopParMatroid k]
  congr 1; ext S
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, loopParMatroid_indep_finset_iff]

-- Loop `0` is dependent; parallel pair `{1, 2}` is dependent; `{1, 3}` is independent.
example : ¬ loopParMatroid.Indep ({0} : Set (Fin 4)) := by
  have hcoe : ({0} : Set (Fin 4)) = (({0} : Finset (Fin 4)) : Set (Fin 4)) := by simp
  rw [hcoe, loopParMatroid_indep_finset_iff]
  decide

example : ¬ loopParMatroid.Indep ({1, 2} : Set (Fin 4)) := by
  have hcoe : ({1, 2} : Set (Fin 4)) = (({1, 2} : Finset (Fin 4)) : Set (Fin 4)) := by simp
  rw [hcoe, loopParMatroid_indep_finset_iff]
  decide

example : loopParMatroid.Indep ({1, 3} : Set (Fin 4)) := by
  have hcoe : ({1, 3} : Set (Fin 4)) = (({1, 3} : Finset (Fin 4)) : Set (Fin 4)) := by simp
  rw [hcoe, loopParMatroid_indep_finset_iff]
  decide

example : indepCount loopParMatroid 0 = 1 := indepCount_zero loopParMatroid

example : indepCount loopParMatroid 1 = 3 := by
  rw [loopParMatroid_indepCount_eq]; decide

example : indepCount loopParMatroid 2 = 2 := by
  rw [loopParMatroid_indepCount_eq]; decide

example : indepCount loopParMatroid 3 = 0 := by
  rw [loopParMatroid_indepCount_eq]; decide

example : (1 + 1) * indepCount loopParMatroid 2 * indepCount loopParMatroid 0 ≤
    1 * (indepCount loopParMatroid 1) ^ 2 :=
  mason_ultra_log_concave loopParMatroid (k := 1) le_rfl

/-! ### 3. Boundary Loopy Matroid -/

example : indepCount (Matroid.loopyOn (Set.univ : Set (Fin 3))) 0 = 1 :=
  indepCount_zero _

example : indepCount (Matroid.loopyOn (Set.univ : Set (Fin 3))) 1 = 0 := by
  classical
  rw [indepCount_eq_card_finset]
  have hemp : (Finset.univ.filter fun S : Finset (Fin 3) =>
      (Matroid.loopyOn (Set.univ : Set (Fin 3))).Indep (S : Set (Fin 3)) ∧ S.card = 1) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro S _ ⟨hS, hcard⟩
    rw [Matroid.loopyOn_indep_iff, Finset.coe_eq_empty] at hS
    simp [hS] at hcard
  rw [hemp, Finset.card_empty]

/-! ### 4. Complete Graphs `K₃` and `K₄` -/

/-- Any simple graph with at most `2` edges is acyclic, since every cycle has at least `3` edges. -/
private theorem isAcyclic_of_card_le_two {V : Type*} {I : Finset (Sym2 V)} (hcard : I.card ≤ 2) :
    (SimpleGraph.fromEdgeSet (I : Set (Sym2 V))).IsAcyclic := by
  classical
  intro v c hc
  have hlen : 3 ≤ c.edges.length := by
    rw [SimpleGraph.Walk.length_edges]; exact hc.three_le_length
  have hsub : c.edges.toFinset ⊆ I := by
    intro e he
    have he' := SimpleGraph.Walk.edges_subset_edgeSet c (List.mem_toFinset.mp he)
    rw [SimpleGraph.edgeSet_fromEdgeSet] at he'
    exact he'.1
  have hnodup : c.edges.Nodup := hc.isCircuit.isTrail.edges_nodup
  have hle : c.edges.length ≤ I.card := by
    rw [← List.toFinset_card_of_nodup hnodup]
    exact Finset.card_le_card hsub
  omega

/-- On `n` vertices, no acyclic simple graph has `n` or more edges. -/
private theorem spanningForestCount_eq_zero_of_card_le {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) {k : ℕ} (hk : Fintype.card V ≤ k) :
    spanningForestCount G k = 0 := by
  classical
  rw [spanningForestCount_eq_card_finset G k, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro I _ ⟨hIsub, hIacyc, hIcard⟩
  have hEdge : (SimpleGraph.fromEdgeSet (I : Set (Sym2 V))).edgeSet = (I : Set (Sym2 V)) := by
    rw [SimpleGraph.edgeSet_fromEdgeSet, sdiff_eq_left, Set.disjoint_left]
    intro e heI heD
    exact G.not_isDiag_of_mem_edgeSet (hIsub heI) heD
  have hbd := hIacyc.ncard_edgeSet_add_one_le_card
  rw [hEdge, Set.ncard_coe_finset, hIcard, Nat.card_eq_fintype_card] at hbd
  omega

private theorem spanningForestCount_le_two_eq_choose {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : k ≤ 2) :
    spanningForestCount G k = G.edgeFinset.card.choose k := by
  classical
  rw [spanningForestCount_eq_card_finset G k, ← Finset.card_powersetCard]
  congr 1; ext I
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard]
  constructor
  · rintro ⟨hsub, _, hcard⟩
    exact ⟨fun e he => SimpleGraph.mem_edgeFinset.mpr (hsub he), hcard⟩
  · rintro ⟨hsub, hcard⟩
    exact ⟨fun e he => SimpleGraph.mem_edgeFinset.mp (hsub he),
      isAcyclic_of_card_le_two (hcard.le.trans hk), hcard⟩

-- `K₃` ground set and boundary witnesses (single edge independent, self-loop & 3-cycle dependent).
example : (cycleMatroid (⊤ : SimpleGraph (Fin 3))).E = (⊤ : SimpleGraph (Fin 3)).edgeSet :=
  cycleMatroid_ground ⊤

example : (cycleMatroid (⊤ : SimpleGraph (Fin 3))).Indep {s((0 : Fin 3), (1 : Fin 3))} := by
  rw [cycleMatroid_indep_iff]
  refine ⟨by simp, ?_⟩
  simpa using isAcyclic_of_card_le_two (I := {s((0 : Fin 3), (1 : Fin 3))}) (by decide)

example : ¬ (cycleMatroid (⊤ : SimpleGraph (Fin 3))).Indep {s((0 : Fin 3), (0 : Fin 3))} := by
  rw [cycleMatroid_indep_iff]
  intro ⟨hsub, _⟩
  have hmem : s((0 : Fin 3), (0 : Fin 3)) ∈ (⊤ : SimpleGraph (Fin 3)).edgeSet := hsub rfl
  simp at hmem

example : ¬ (cycleMatroid (⊤ : SimpleGraph (Fin 3))).Indep (⊤ : SimpleGraph (Fin 3)).edgeSet := by
  rw [cycleMatroid_indep_iff, SimpleGraph.fromEdgeSet_edgeSet]
  intro ⟨_, hacyc⟩
  have hbd := hacyc.ncard_edgeSet_add_one_le_card
  have hcard : ((⊤ : SimpleGraph (Fin 3)).edgeSet).ncard = 3 := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
    decide
  rw [hcard, Nat.card_eq_fintype_card, Fintype.card_fin] at hbd
  omega

-- Exact `K₃` spanning-forest counts: `τ_0 = 1, τ_1 = 3, τ_2 = 3, τ_3 = 0`.
example : spanningForestCount (⊤ : SimpleGraph (Fin 3)) 0 = 1 := by
  rw [spanningForestCount_eq_indepCount_cycleMatroid, indepCount_zero]

example : spanningForestCount (⊤ : SimpleGraph (Fin 3)) 1 = 3 := by
  rw [spanningForestCount_le_two_eq_choose (⊤ : SimpleGraph (Fin 3)) (by decide)]
  decide

example : spanningForestCount (⊤ : SimpleGraph (Fin 3)) 2 = 3 := by
  rw [spanningForestCount_le_two_eq_choose (⊤ : SimpleGraph (Fin 3)) (by decide)]
  decide

example : spanningForestCount (⊤ : SimpleGraph (Fin 3)) 3 = 0 :=
  spanningForestCount_eq_zero_of_card_le (⊤ : SimpleGraph (Fin 3)) (by decide)

example : (1 + 1) * spanningForestCount (⊤ : SimpleGraph (Fin 3)) 2 *
      spanningForestCount (⊤ : SimpleGraph (Fin 3)) 0 ≤
    1 * (spanningForestCount (⊤ : SimpleGraph (Fin 3)) 1) ^ 2 :=
  spanningForestCount_ultra_log_concave (⊤ : SimpleGraph (Fin 3)) (k := 1) le_rfl

example : spanningForestCount (⊤ : SimpleGraph (Fin 3)) 2 *
      spanningForestCount (⊤ : SimpleGraph (Fin 3)) 0 ≤
    (spanningForestCount (⊤ : SimpleGraph (Fin 3)) 1) ^ 2 :=
  spanningForestCount_log_concave (⊤ : SimpleGraph (Fin 3)) (k := 1) le_rfl

-- Exact `K₄` spanning-forest counts: `τ_0 = 1, τ_1 = 6, τ_2 = 15, τ_3 = 16, τ_4 = 0`.
example : spanningForestCount (⊤ : SimpleGraph (Fin 4)) 0 = 1 := by
  rw [spanningForestCount_eq_indepCount_cycleMatroid, indepCount_zero]

example : spanningForestCount (⊤ : SimpleGraph (Fin 4)) 1 = 6 := by
  rw [spanningForestCount_le_two_eq_choose (⊤ : SimpleGraph (Fin 4)) (by decide)]
  decide

example : spanningForestCount (⊤ : SimpleGraph (Fin 4)) 2 = 15 := by
  rw [spanningForestCount_le_two_eq_choose (⊤ : SimpleGraph (Fin 4)) (by decide)]
  decide

/-- A 3-edge subset of `K₄` is acyclic iff it does not form a triangle on 3 of the 4 vertices. -/
private theorem k4_card_three_isAcyclic_iff {I : Finset (Sym2 (Fin 4))}
    (hsub : (I : Set (Sym2 (Fin 4))) ⊆ (⊤ : SimpleGraph (Fin 4)).edgeSet) (hcard : I.card = 3) :
    (SimpleGraph.fromEdgeSet (I : Set (Sym2 (Fin 4)))).IsAcyclic ↔
      ¬ ∃ v : Fin 4, ∀ e ∈ I, v ∉ e := by
  constructor
  · intro hacyc ⟨v, hv⟩
    let G := SimpleGraph.fromEdgeSet (I : Set (Sym2 (Fin 4)))
    have hEdge : G.edgeSet = (I : Set (Sym2 (Fin 4))) := by
      rw [SimpleGraph.edgeSet_fromEdgeSet, sdiff_eq_left, Set.disjoint_left]
      intro e heI heD
      exact (⊤ : SimpleGraph (Fin 4)).not_isDiag_of_mem_edgeSet (hsub heI) heD
    have hcomp : I.card + Nat.card G.ConnectedComponent = 4 := by
      have h := hacyc.ncard_edgeSet_add_card_connectedComponent
      rw [hEdge, Set.ncard_coe_finset, Nat.card_eq_fintype_card (α := Fin 4), Fintype.card_fin] at h
      exact h
    have hv_iso : ∀ w : Fin 4, G.Reachable v w → w = v := by
      intro w ⟨p⟩
      cases p with
      | nil => rfl
      | cons hadj _ =>
        rw [SimpleGraph.fromEdgeSet_adj] at hadj
        exact absurd (Sym2.mem_mk_left v _) (hv _ hadj.1)
    have hne : G.connectedComponentMk v ≠ G.connectedComponentMk (v + 1) := by
      intro heq
      have hreach := SimpleGraph.ConnectedComponent.eq.mp heq
      have := hv_iso (v + 1) hreach
      fin_cases v <;> simp at this
    have : Finite G.ConnectedComponent :=
      Finite.of_surjective G.connectedComponentMk fun c => c.exists_rep
    let : Fintype G.ConnectedComponent := Fintype.ofFinite G.ConnectedComponent
    have hcc2 : 2 ≤ Nat.card G.ConnectedComponent := by
      rw [Nat.card_eq_fintype_card]
      exact Finset.one_lt_card.mpr ⟨G.connectedComponentMk v, Finset.mem_univ _,
        G.connectedComponentMk (v + 1), Finset.mem_univ _, hne⟩
    omega
  · intro hno v c hc
    have hlen : 3 ≤ c.edges.length := by
      rw [SimpleGraph.Walk.length_edges]; exact hc.three_le_length
    have hsub_c : c.edges.toFinset ⊆ I := by
      intro e he
      have he' := SimpleGraph.Walk.edges_subset_edgeSet c (List.mem_toFinset.mp he)
      rw [SimpleGraph.edgeSet_fromEdgeSet] at he'
      exact he'.1
    have hnodup : c.edges.Nodup := hc.isCircuit.isTrail.edges_nodup
    have hcard_c : c.edges.toFinset.card = 3 := by
      have hle := Finset.card_le_card hsub_c
      rw [List.toFinset_card_of_nodup hnodup] at hle ⊢
      omega
    have heq : c.edges.toFinset = I := Finset.eq_of_subset_of_card_le hsub_c (by omega)
    have hlen3 : c.length = 3 := by
      have h1 : c.edges.length = 3 := by
        rw [← List.toFinset_card_of_nodup hnodup]; exact hcard_c
      rwa [SimpleGraph.Walk.length_edges] at h1
    have hsupp_card : c.support.tail.toFinset.card = 3 := by
      rw [List.toFinset_card_of_nodup hc.support_nodup, List.length_tail,
        SimpleGraph.Walk.length_support, hlen3]
    have hex_v : ∃ w : Fin 4, w ∉ c.support.tail.toFinset := by
      by_contra hall
      push Not at hall
      have : (Finset.univ : Finset (Fin 4)) ⊆ c.support.tail.toFinset := fun w _ => hall w
      have hle := Finset.card_le_card this
      rw [Finset.card_univ, Fintype.card_fin, hsupp_card] at hle
      omega
    obtain ⟨w, hw⟩ := hex_v
    refine hno ⟨w, fun e heI hwe => hw ?_⟩
    have he_c : e ∈ c.edges := List.mem_toFinset.mp (heq.symm ▸ heI)
    have hws : w ∈ c.support := by
      obtain ⟨a, b⟩ := e
      rcases Sym2.mem_iff.mp hwe with rfl | rfl
      · exact SimpleGraph.Walk.fst_mem_support_of_mem_edges c he_c
      · exact SimpleGraph.Walk.snd_mem_support_of_mem_edges c he_c
    rw [List.mem_toFinset]
    cases c with
    | nil => exact absurd rfl hc.ne_nil
    | cons _ p =>
      simp only [SimpleGraph.Walk.support_cons, List.mem_cons, List.tail_cons] at hws ⊢
      rcases hws with rfl | hmem
      · exact SimpleGraph.Walk.end_mem_support p
      · exact hmem

example : spanningForestCount (⊤ : SimpleGraph (Fin 4)) 3 = 16 := by
  classical
  rw [spanningForestCount_eq_card_finset (⊤ : SimpleGraph (Fin 4)) 3]
  have hfilt : (Finset.univ.filter fun I : Finset (Sym2 (Fin 4)) =>
        (I : Set (Sym2 (Fin 4))) ⊆ (⊤ : SimpleGraph (Fin 4)).edgeSet ∧
          (SimpleGraph.fromEdgeSet (I : Set (Sym2 (Fin 4)))).IsAcyclic ∧ I.card = 3) =
      ((⊤ : SimpleGraph (Fin 4)).edgeFinset.powersetCard 3).filter fun I =>
        ¬ ∃ v : Fin 4, ∀ e ∈ I, v ∉ e := by
    ext I
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard]
    constructor
    · rintro ⟨hsub, hacyc, hcard⟩
      exact ⟨⟨fun e he => SimpleGraph.mem_edgeFinset.mpr (hsub he), hcard⟩,
        (k4_card_three_isAcyclic_iff hsub hcard).mp hacyc⟩
    · rintro ⟨⟨hsub, hcard⟩, hno⟩
      have hsub' : (I : Set (Sym2 (Fin 4))) ⊆ (⊤ : SimpleGraph (Fin 4)).edgeSet :=
        fun e he => SimpleGraph.mem_edgeFinset.mp (hsub he)
      exact ⟨hsub', (k4_card_three_isAcyclic_iff hsub' hcard).mpr hno, hcard⟩
  rw [hfilt]
  decide

example : spanningForestCount (⊤ : SimpleGraph (Fin 4)) 4 = 0 :=
  spanningForestCount_eq_zero_of_card_le (⊤ : SimpleGraph (Fin 4)) (by decide)

example : (2 + 1) * spanningForestCount (⊤ : SimpleGraph (Fin 4)) 3 *
      spanningForestCount (⊤ : SimpleGraph (Fin 4)) 1 ≤
    2 * (spanningForestCount (⊤ : SimpleGraph (Fin 4)) 2) ^ 2 :=
  spanningForestCount_ultra_log_concave (⊤ : SimpleGraph (Fin 4)) (k := 2) (by decide)

end CslibFrontierTests.MasonLogConcavity
