/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.ChordalDiracGavrilAndLovaszPerfectGraphs

/-!
# Client tests and axiom-free guards for chordal and perfect graphs

Concrete binder-free witnesses across all parts of `ChordalDiracGavrilAndLovaszPerfectGraphs`,
exercising every conjunct of every public theorem on the canonical
`Cslib.ForMathlib.SimpleGraph.IsChordal`,
`Cslib.ForMathlib.SimpleGraph.IsPerfectEliminationOrder`, `Cslib.ForMathlib.SimpleGraph.IsPerfect`,
and Mathlib clique/independence/
chromatic invariants, plus `#guard_msgs #print axioms` guards on the axiom-free definitions.
-/

assert_not_exists Real
assert_not_exists Complex

public section

namespace CslibFrontierTests.ChordalAndPerfectGraphs

open Cslib.Combinatorics.ChordalAndPerfectGraphs
open Cslib.ForMathlib.SimpleGraph (IsChordal IsPerfect IsPerfectEliminationOrder)

/-! ### 1. Boundary witnesses and diamond graph -/

theorem empty_chordal_and_perfect :
    IsChordal (⊥ : SimpleGraph Empty) ∧ IsPerfect (⊥ : SimpleGraph Empty) := by
  have hch : IsChordal (⊥ : SimpleGraph Empty) :=
    (dirac_fulkerson_gross_chordal_iff _).left.2
      ⟨[], ⟨List.nodup_nil, fun i => i.elim0⟩, fun v => v.elim⟩
  exact ⟨hch, (chordal_and_cochordal_isPerfect hch).left⟩

theorem fin1_chordal_and_perfect :
    IsChordal (⊥ : SimpleGraph (Fin 1)) ∧ IsPerfect (⊥ : SimpleGraph (Fin 1)) := by
  have hch : IsChordal (⊥ : SimpleGraph (Fin 1)) :=
    (dirac_fulkerson_gross_chordal_iff _).left.2
      ⟨[0], ⟨by decide, fun i x hx => by
          obtain ⟨j, hij, _, _⟩ := hx
          omega⟩,
        fun v => List.mem_singleton.2 (Fin.eq_zero v)⟩
  exact ⟨hch, (chordal_and_cochordal_isPerfect hch).left⟩

theorem fin3_bot_and_top_chordal_perfect :
    IsChordal (⊥ : SimpleGraph (Fin 3)) ∧
      IsPerfect (⊥ : SimpleGraph (Fin 3)) ∧
      IsChordal (⊤ : SimpleGraph (Fin 3)) ∧
      IsPerfect (⊤ : SimpleGraph (Fin 3)) := by
  have hbot : IsChordal (⊥ : SimpleGraph (Fin 3)) :=
    (dirac_fulkerson_gross_chordal_iff _).left.2
      ⟨[0, 1, 2], ⟨by decide, fun _ _ hx => by
          obtain ⟨_, _, _, hadj⟩ := hx
          exact hadj.elim⟩,
        fun v => by fin_cases v <;> decide⟩
  have htop : IsChordal (⊤ : SimpleGraph (Fin 3)) :=
    (dirac_fulkerson_gross_chordal_iff _).left.2
      ⟨[0, 1, 2], ⟨by decide, fun _ _ _ _ _ hne => hne⟩, fun v => by fin_cases v <;> decide⟩
  exact ⟨hbot, (chordal_and_cochordal_isPerfect hbot).left,
    htop, (chordal_and_cochordal_isPerfect htop).left⟩

theorem cycle4_perfect_and_not_chordal :
    IsPerfect (SimpleGraph.cycleGraph 4) ∧ ¬ IsChordal (SimpleGraph.cycleGraph 4) := by
  obtain ⟨_, _, _, _, _, _, _, _, hc4⟩ := oddHole_and_oddAntihole_imperfect (k := 2) (by decide)
  exact hc4

/-- Diamond graph `K_4 - e` on `Fin 4` (missing edge `{0, 3}`). -/
@[expose] def diamondGraph : SimpleGraph (Fin 4) where
  Adj u v := u ≠ v ∧ ¬ ((u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 0))
  symm := ⟨fun _ _ h => ⟨h.left.symm, fun h' => h.right (h'.symm.imp And.symm And.symm)⟩⟩
  loopless := ⟨fun _ h => h.left rfl⟩

/-- Computable adjacency decidability for `diamondGraph`. -/
instance instDecidableRelDiamondGraphAdj : DecidableRel diamondGraph.Adj :=
  fun u v => inferInstanceAs (Decidable (u ≠ v ∧ ¬ ((u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 0))))

theorem diamond_isChordal : IsChordal diamondGraph := by
  refine (dirac_fulkerson_gross_chordal_iff diamondGraph).left.2
    ⟨[0, 3, 1, 2], ⟨by decide, fun i x hx y hy hne => ?_⟩, fun v => by fin_cases v <;> decide⟩
  obtain ⟨j, hij, rfl, hix⟩ := hx
  obtain ⟨k, hik, rfl, hiy⟩ := hy
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp_all [diamondGraph]

theorem diamond_isPerfect : IsPerfect diamondGraph :=
  (chordal_and_cochordal_isPerfect diamond_isChordal).left

/-! ### 2. Dirac, Fulkerson–Gross, tree Helly, and Gavril witnesses -/

theorem diamond_dirac_minSep_isClique_witness :
    IsMinVertexSeparator diamondGraph 0 3 {1, 2} ∧
      diamondGraph.IsClique (({1, 2} : Finset (Fin 4)) : Set (Fin 4)) ∧
      (∀ u v : Fin 4, ∀ K : Finset (Fin 4),
        IsMinVertexSeparator diamondGraph u v K → diamondGraph.IsClique (K : Set (Fin 4))) := by
  have hall := (dirac_isChordal_iff_minSep_isClique diamondGraph).1 diamond_isChordal
  have hsep : diamondGraph.IsVertexSeparator 0 3 {1, 2} := by
    rw [SimpleGraph.isVertexSeparator_iff_forall_walk]
    refine ⟨by decide, by decide, fun p => ?_⟩
    cases p with
    | @cons _ w _ h0w q =>
      have hw : w ∈ ({1, 2} : Finset (Fin 4)) := by
        fin_cases w <;> first | exact absurd h0w (by decide) | decide
      exact ⟨w, List.mem_cons_of_mem _ q.start_mem_support, hw⟩
  have hmin : IsMinVertexSeparator diamondGraph 0 3 {1, 2} := by
    refine ⟨hsep, fun K' hsub hsep' => ?_⟩
    have hnot_all : ¬ ((1 : Fin 4) ∈ K' ∧ (2 : Fin 4) ∈ K') := fun ⟨h1, h2⟩ =>
      hsub.not_subset (Finset.insert_subset h1 (Finset.singleton_subset_iff.2 h2))
    rw [SimpleGraph.isVertexSeparator_iff_forall_walk] at hsep'
    have havoid : ∀ m : Fin 4, diamondGraph.Adj 0 m → diamondGraph.Adj m 3 → m ∉ K' → False :=
      fun m h0m hm3 hm => by
        obtain ⟨z, hz, hzK⟩ := hsep'.right.right
          (SimpleGraph.Walk.cons h0m (SimpleGraph.Walk.cons hm3 SimpleGraph.Walk.nil))
        simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
          List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl | rfl
        · exact hsep'.left hzK
        · exact hm hzK
        · exact hsep'.right.left hzK
    by_cases h1 : (1 : Fin 4) ∈ K'
    · exact havoid 2 (by decide) (by decide) fun h2 => hnot_all ⟨h1, h2⟩
    · exact havoid 1 (by decide) (by decide) h1
  exact ⟨hmin, hall 0 3 {1, 2} hmin, hall⟩

theorem diamond_dirac_two_nonadj_simplicial_in :
    ∃ x y : Fin 4, x ≠ y ∧ ¬ diamondGraph.Adj x y ∧
      IsSimplicialIn diamondGraph Finset.univ x ∧
      IsSimplicialIn diamondGraph Finset.univ y := by
  refine dirac_two_nonadj_simplicial_in diamond_isChordal ?_
  intro hclq
  exact absurd (hclq (Finset.mem_univ (0 : Fin 4)) (Finset.mem_univ (3 : Fin 4)) (by decide))
    (by decide)

theorem fin3_and_diamond_dirac_two_simplicial_vertices :
    (∃ x y : Fin 3, x ≠ y ∧
      IsSimplicialVertex (⊤ : SimpleGraph (Fin 3)) x ∧
      IsSimplicialVertex (⊤ : SimpleGraph (Fin 3)) y) ∧
    (∃ x y : Fin 4, x ≠ y ∧ ¬ diamondGraph.Adj x y ∧
      IsSimplicialVertex diamondGraph x ∧ IsSimplicialVertex diamondGraph y) := by
  have hk3 :=
    (dirac_two_simplicial_vertices fin3_bot_and_top_chordal_perfect.right.right.left (by decide))
      |>.left
  have hd := (dirac_two_simplicial_vertices diamond_isChordal (by decide)).right fun htop => by
    have hadj : diamondGraph.Adj (0 : Fin 4) (3 : Fin 4) := by
      rw [htop]
      decide
    exact absurd hadj (by decide)
  exact ⟨hk3, hd⟩

theorem diamond_fulkerson_gross_peo_simplicial_and_gavril :
    (∃ σ : List (Fin 4), IsPerfectEliminationOrder diamondGraph σ ∧ ∀ v, v ∈ σ) ∧
      (∀ S : Finset (Fin 4), S.Nonempty → ∃ v ∈ S, IsSimplicialIn diamondGraph S v) ∧
      HasSubtreeIntersectionRep diamondGraph := by
  obtain ⟨hpeo, hsimp⟩ := dirac_fulkerson_gross_chordal_iff diamondGraph
  exact ⟨hpeo.1 diamond_isChordal, hsimp.1 diamond_isChordal,
    (gavril_chordal_iff_subtree_intersection diamondGraph).1 diamond_isChordal⟩

/-- Path tree `P_3` (`0 - 1 - 2`) on `Fin 3` for a concrete tree Helly witness. -/
@[expose] def path3Graph : SimpleGraph (Fin 3) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)
  symm := ⟨fun _ _ h => by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr (Or.inl ⟨h2, h1⟩)
    · exact Or.inl ⟨h2, h1⟩
    · exact Or.inr (Or.inr (Or.inr ⟨h2, h1⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨h2, h1⟩))⟩
  loopless := ⟨fun x h => absurd h (by revert x; decide)⟩

/-- Computable adjacency decidability for `path3Graph`. -/
instance instDecidableRelPath3GraphAdj : DecidableRel path3Graph.Adj :=
  fun u v => inferInstanceAs (Decidable
    ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)))

private theorem path3Graph_isTree : path3Graph.IsTree := by
  refine ⟨⟨fun u v => ?_⟩, ?_⟩
  · have h1 : ∀ w : Fin 3, path3Graph.Reachable w 1 := by
      intro w
      fin_cases w
      · exact SimpleGraph.Adj.reachable (by decide)
      · exact SimpleGraph.Reachable.refl 1
      · exact SimpleGraph.Adj.reachable (by decide)
    exact (h1 u).trans (h1 v).symm
  · intro u p hp
    have hlen : 3 ≤ p.length := hp.three_le_length
    have hcard : p.support.tail.length ≤ 3 := by
      simpa using hp.support_nodup.length_le_card
    have htail_len : p.support.tail.length = p.length := by
      rw [List.length_tail, SimpleGraph.Walk.length_support]
      omega
    have hlen3 : p.length = 3 := by omega
    have ha01 : path3Graph.Adj u (p.getVert 1) := by
      simpa only [SimpleGraph.Walk.getVert_zero] using
        SimpleGraph.Walk.adj_getVert_succ p (i := 0) (by omega)
    have ha12 : path3Graph.Adj (p.getVert 1) (p.getVert 2) :=
      SimpleGraph.Walk.adj_getVert_succ p (i := 1) (by omega)
    have ha20 : path3Graph.Adj (p.getVert 2) u := by
      have h := SimpleGraph.Walk.adj_getVert_succ p (i := 2) (by omega)
      have hv3 : p.getVert 3 = u := by
        have := SimpleGraph.Walk.getVert_length p
        rwa [hlen3] at this
      rwa [hv3] at h
    have hnot_tri : ∀ a b c : Fin 3,
        ¬ (path3Graph.Adj a b ∧ path3Graph.Adj b c ∧ path3Graph.Adj c a) := by decide
    exact hnot_tri u (p.getVert 1) (p.getVert 2) ⟨ha01, ha12, ha20⟩

theorem path3_helly_three_subtrees :
    ∃ w : Fin 3, ∀ i : Fin 3,
      w ∈ (match i with | 0 => ({0, 1} : Finset (Fin 3)) | 1 => {1, 2} | 2 => {0, 1, 2}) := by
  let U : Fin 3 → Finset (Fin 3) := fun i =>
    match i with | 0 => {0, 1} | 1 => {1, 2} | 2 => {0, 1, 2}
  refine helly_subtrees_of_isTree path3Graph_isTree U ?_ ?_
  · intro i
    fin_cases i
    · refine ⟨by decide, fun x hx y hy => ?_⟩
      fin_cases x <;> fin_cases y
      · exact ⟨SimpleGraph.Walk.nil, fun z hz => by simp_all [U]⟩
      · exact ⟨SimpleGraph.Walk.cons (by decide) SimpleGraph.Walk.nil,
          fun z hz => by simp_all [U]⟩
      · exact absurd hy (by decide)
      · exact ⟨SimpleGraph.Walk.cons (by decide) SimpleGraph.Walk.nil, fun z hz => by
          simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
            List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl <;> decide⟩
      · exact ⟨SimpleGraph.Walk.nil, fun z hz => by simp_all [U]⟩
      · exact absurd hy (by decide)
      · exact absurd hx (by decide)
      · exact absurd hx (by decide)
      · exact absurd hx (by decide)
    · refine ⟨by decide, fun x hx y hy => ?_⟩
      fin_cases x <;> fin_cases y
      · exact absurd hx (by decide)
      · exact absurd hx (by decide)
      · exact absurd hx (by decide)
      · exact absurd hy (by decide)
      · exact ⟨SimpleGraph.Walk.nil, fun z hz => by simp_all [U]⟩
      · exact ⟨SimpleGraph.Walk.cons (by decide) SimpleGraph.Walk.nil,
          fun z hz => by simp_all [U]⟩
      · exact absurd hy (by decide)
      · exact ⟨SimpleGraph.Walk.cons (by decide) SimpleGraph.Walk.nil, fun z hz => by
          simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
            List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl <;> decide⟩
      · exact ⟨SimpleGraph.Walk.nil, fun z hz => by simp_all [U]⟩
    · refine ⟨by decide, fun x _ y _ => ?_⟩
      obtain ⟨p⟩ := path3Graph_isTree.connected x y
      exact ⟨p, fun z _ => by fin_cases z <;> decide⟩
  · intro i j
    refine ⟨1, Finset.mem_inter.2 ⟨?_, ?_⟩⟩
    · fin_cases i <;> decide
    · fin_cases j <;> decide

/-! ### 3. Lovász Replication & Perfect Graph Theorem -/

theorem cycle4_replicated_isPerfect :
    IsPerfect (replicateVertexGraph (SimpleGraph.cycleGraph 4) 0) :=
  lovasz_replication_isPerfect cycle4_perfect_and_not_chordal.left 0

theorem diamond_lovasz_product_and_compl :
    (∀ S : Finset (Fin 4),
        S.card ≤ (diamondGraph.induce (S : Set (Fin 4))).cliqueNum *
          (diamondGraph.induce (S : Set (Fin 4))).indepNum) ∧
      IsPerfect diamondGraphᶜ ∧
      IsPerfect (SimpleGraph.cycleGraph 4)ᶜ :=
  ⟨(lovasz_isPerfect_iff_card_le diamondGraph).1 diamond_isPerfect,
    (lovasz_perfect_graph_theorem diamondGraph).1 diamond_isPerfect,
    (lovasz_perfect_graph_theorem (SimpleGraph.cycleGraph 4)).1
      cycle4_perfect_and_not_chordal.left⟩

/-! ### 4. Classical perfect classes, Földes–Hammer split graphs, interval/AT, & odd holes -/

theorem diamond_chordal_cochordal_perfect :
    IsPerfect diamondGraph ∧ IsPerfect diamondGraphᶜ ∧
      ∀ S : Finset (Fin 4),
        (diamondGraphᶜ.induce (S : Set (Fin 4))).chromaticNumber =
          (diamondGraph.induce (S : Set (Fin 4))).indepNum :=
  chordal_and_cochordal_isPerfect diamond_isChordal

theorem cycle4_bipartite_cobipartite_perfect :
    IsPerfect (SimpleGraph.cycleGraph 4) ∧ IsPerfect (SimpleGraph.cycleGraph 4)ᶜ := by
  refine bipartite_and_cobipartite_isPerfect ?_
  refine ⟨SimpleGraph.Coloring.mk (fun v => ⟨v.val % 2, Nat.mod_lt _ (by decide)⟩) ?_⟩
  intro u v hadj
  fin_cases u <;> fin_cases v <;> first | exact absurd hadj (by decide) | decide

theorem fin4_top_comparability_and_cocomparability_perfect :
    IsPerfect (⊤ : SimpleGraph (Fin 4)) ∧ IsPerfect (⊤ : SimpleGraph (Fin 4))ᶜ := by
  refine comparability_and_cocomparability_isPerfect ⟨inferInstance, ?_⟩
  ext x y
  simp only [SimpleGraph.top_adj, SimpleGraph.comparabilityGraph_adj, ne_eq]
  exact ne_iff_lt_or_gt

theorem diamond_and_cycle4_foldes_hammer_split :
    IsSplitGraph diamondGraph ∧
      (IsChordal diamondGraph ∧ IsChordal diamondGraphᶜ) ∧
      (IsTwoK2Free diamondGraph ∧
        ¬ SimpleGraph.IsIndContained (SimpleGraph.cycleGraph 4) diamondGraph ∧
        ¬ SimpleGraph.IsIndContained (SimpleGraph.cycleGraph 5) diamondGraph) ∧
      IsPerfect diamondGraph ∧
      ¬ IsSplitGraph (SimpleGraph.cycleGraph 4) := by
  have hsplit : IsSplitGraph diamondGraph := by
    refine ⟨{1, 2}, ?_, ?_⟩
    · intro x hx y hy hne
      fin_cases x <;> fin_cases y <;> simp_all [diamondGraph]
    · intro x hx y hy
      fin_cases x <;> fin_cases y <;> simp_all [diamondGraph]
  obtain ⟨hchord, hforb, hperf⟩ := foldes_hammer_split_graph_iff diamondGraph
  have hnot_c4 : ¬ IsSplitGraph (SimpleGraph.cycleGraph 4) := fun hs =>
    cycle4_perfect_and_not_chordal.right
      ((foldes_hammer_split_graph_iff (SimpleGraph.cycleGraph 4)).left.1 hs).left
  exact ⟨hsplit, hchord.1 hsplit, hforb.1 hsplit, hperf hsplit, hnot_c4⟩

/-- Claw graph `K_{1,3}` on `Fin 4` (center `0`, leaves `1, 2, 3`). -/
@[expose] def clawGraph : SimpleGraph (Fin 4) where
  Adj u v := (u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact h2 h1⟩

/-- Computable adjacency decidability for `clawGraph`. -/
instance instDecidableRelClawGraphAdj : DecidableRel clawGraph.Adj :=
  fun u v => inferInstanceAs (Decidable ((u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0)))

theorem claw_interval_and_subdividedClaw_separation :
    (IsIntervalGraph clawGraph ∧ IsChordal clawGraph ∧ IsPerfect clawGraph ∧
      IsComparabilityGraph clawGraphᶜ ∧
      ∀ a b c : Fin 4, ¬ IsAsteroidalTriple clawGraph a b c) ∧
    (subdividedClawGraph.IsTree ∧ IsChordal subdividedClawGraph ∧
      IsPerfect subdividedClawGraph ∧
      IsAsteroidalTriple subdividedClawGraph 4 5 6 ∧ ¬ IsIntervalGraph subdividedClawGraph) := by
  have hint : IsIntervalGraph clawGraph := by
    let l : Fin 4 → ℤ := fun i => match i with | 0 => -5 | 1 => -5 | 2 => 0 | 3 => 4
    let r : Fin 4 → ℤ := fun i => match i with | 0 => 5 | 1 => -4 | 2 => 1 | 3 => 5
    refine ⟨l, r, fun v => by fin_cases v <;> decide, fun u v huv => ?_⟩
    fin_cases u <;> fin_cases v <;> simp [clawGraph, l, r] at huv ⊢
  obtain ⟨hclaw_fn, hsep_claw⟩ := intervalGraph_chordal_perfect_atFree_and_separation clawGraph
  obtain ⟨hch, hpf, hcc, hat⟩ := hclaw_fn hint
  exact ⟨⟨hint, hch, hpf, hcc, hat⟩, hsep_claw⟩

theorem cycle5_and_cycle7_oddHole_oddAntihole_imperfect :
    ((SimpleGraph.cycleGraph 5).cliqueNum = 2 ∧
      (SimpleGraph.cycleGraph 5).indepNum = 2 ∧
      (SimpleGraph.cycleGraph 5).chromaticNumber = 3 ∧
      ¬ IsPerfect (SimpleGraph.cycleGraph 5) ∧
      (SimpleGraph.cycleGraph 5)ᶜ.cliqueNum = 2 ∧
      (SimpleGraph.cycleGraph 5)ᶜ.indepNum = 2 ∧
      (SimpleGraph.cycleGraph 5)ᶜ.chromaticNumber = 3 ∧
      ¬ IsPerfect (SimpleGraph.cycleGraph 5)ᶜ) ∧
    ((SimpleGraph.cycleGraph 7).cliqueNum = 2 ∧
      (SimpleGraph.cycleGraph 7).indepNum = 3 ∧
      (SimpleGraph.cycleGraph 7).chromaticNumber = 3 ∧
      ¬ IsPerfect (SimpleGraph.cycleGraph 7) ∧
      (SimpleGraph.cycleGraph 7)ᶜ.cliqueNum = 3 ∧
      (SimpleGraph.cycleGraph 7)ᶜ.indepNum = 2 ∧
      (SimpleGraph.cycleGraph 7)ᶜ.chromaticNumber = 4 ∧
      ¬ IsPerfect (SimpleGraph.cycleGraph 7)ᶜ) ∧
    (IsPerfect (SimpleGraph.cycleGraph 4) ∧ ¬ IsChordal (SimpleGraph.cycleGraph 4)) := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, ac4⟩ :=
    oddHole_and_oddAntihole_imperfect (k := 2) (by decide)
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, _⟩ :=
    oddHole_and_oddAntihole_imperfect (k := 3) (by decide)
  exact ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8⟩, ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩, ac4⟩

/-! ### 5. Axiom-free guards on constructive / pure-Prop definitions -/

/--
info: 'Cslib.Combinatorics.ChordalAndPerfectGraphs.IsSimplicialVertex'
does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms IsSimplicialVertex

/--
info: 'Cslib.Combinatorics.ChordalAndPerfectGraphs.replicateVertexGraph'
does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms replicateVertexGraph

/--
info: 'Cslib.Combinatorics.ChordalAndPerfectGraphs.instDecidableRelReplicateVertexGraphAdj'
does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms instDecidableRelReplicateVertexGraphAdj

/--
info: 'Cslib.Combinatorics.ChordalAndPerfectGraphs.IsComparabilityGraph'
does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms IsComparabilityGraph

/--
info: 'Cslib.Combinatorics.ChordalAndPerfectGraphs.IsTwoK2Free'
does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms IsTwoK2Free

/--
info: 'Cslib.Combinatorics.ChordalAndPerfectGraphs.IsIntervalGraph'
does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms IsIntervalGraph

/--
info: 'Cslib.Combinatorics.ChordalAndPerfectGraphs.IsAsteroidalTriple'
does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms IsAsteroidalTriple

/--
info: 'Cslib.Combinatorics.ChordalAndPerfectGraphs.subdividedClawGraph'
depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms subdividedClawGraph

/--
info: 'Cslib.Combinatorics.ChordalAndPerfectGraphs.instDecidableRelSubdividedClawGraphAdj'
depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms instDecidableRelSubdividedClawGraphAdj

end CslibFrontierTests.ChordalAndPerfectGraphs

end
