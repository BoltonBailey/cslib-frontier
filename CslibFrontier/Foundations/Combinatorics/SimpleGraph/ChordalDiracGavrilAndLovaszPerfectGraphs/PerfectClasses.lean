/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Comparability
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.PerfectElimination
public import CslibFrontier.Init
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Acyclic
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.ChordalDiracGavrilAndLovaszPerfectGraphs.Dirac
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.ChordalDiracGavrilAndLovaszPerfectGraphs.LovaszPerfect
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.IndepNum
import CslibFrontier.Tactic.FinsetCard
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

/-!
# Classical Perfect Classes, Split Graphs, Interval Graphs, and Odd Holes

Zero-`Real`, zero-`Complex` formalization of perfection for chordal/co-chordal,
bipartite/co-bipartite, and comparability/co-comparability graphs, S. Földes and P. L. Hammer's
(1977) `{2 K_2, C_4, C_5}`-free split-graph characterization, integer interval graphs and
asteroidal-triple separation via `subdividedClawGraph` (C. G. Lekkerkerker and J. C. Boland 1962),
and exact clique, independence, and chromatic numbers and imperfection of all odd holes `C_{2k+1}`
and odd antiholes `C_{2k+1}ᶜ` (`k ≥ 2`).

## Main definitions

* `Cslib.Combinatorics.ChordalAndPerfectGraphs.IsComparabilityGraph`
* `Cslib.Combinatorics.ChordalAndPerfectGraphs.IsSplitGraph`
* `Cslib.Combinatorics.ChordalAndPerfectGraphs.IsTwoK2Free`
* `Cslib.Combinatorics.ChordalAndPerfectGraphs.IsIntervalGraph`
* `Cslib.Combinatorics.ChordalAndPerfectGraphs.IsAsteroidalTriple`
* `Cslib.Combinatorics.ChordalAndPerfectGraphs.subdividedClawGraph`

## Main results

* `Cslib.Combinatorics.ChordalAndPerfectGraphs.chordal_and_cochordal_isPerfect`
* `Cslib.Combinatorics.ChordalAndPerfectGraphs.bipartite_and_cobipartite_isPerfect`
* `Cslib.Combinatorics.ChordalAndPerfectGraphs.comparability_and_cocomparability_isPerfect`
* `Cslib.Combinatorics.ChordalAndPerfectGraphs.foldes_hammer_split_graph_iff`
* `Cslib.Combinatorics.ChordalAndPerfectGraphs.intervalGraph_chordal_perfect_atFree_and_separation`
* `Cslib.Combinatorics.ChordalAndPerfectGraphs.oddHole_and_oddAntihole_imperfect`
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Combinatorics.ChordalAndPerfectGraphs

open Cslib.ForMathlib.SimpleGraph
  (IsChordal IsPerfect card_le_indepNum_mul_of_colorable induce_compl
    isPerfect_iff_forall_colorable)

universe u

/-! ### Classical perfect classes -/

/-- **Perfection of all chordal and co-chordal graphs** (yielding minimum clique cover `= α`). -/
theorem chordal_and_cochordal_isPerfect {V : Type u} {G : SimpleGraph V} (hG : IsChordal G) :
    IsPerfect G ∧ IsPerfect Gᶜ ∧
      ∀ S : Finset V,
        (Gᶜ.induce (S : Set V)).chromaticNumber = (G.induce (S : Set V)).indepNum := by
  classical
  have hperf : IsPerfect G := isPerfect_iff_forall_colorable.2 fun S => by
    induction S using Finset.strongInduction with | H S ih =>
    let H := G.induce (S : Set V)
    by_cases hclq : G.IsClique (S : Set V)
    · exact SimpleGraph.Colorable.mono (by simpa only [Finset.card_univ] using
        (show H.IsClique ((Finset.univ : Finset (S : Set V)) : Set (S : Set V)) from
          fun a _ b _ h => hclq a.prop b.prop (Subtype.coe_ne_coe.2 h)).card_le_cliqueNum)
        ⟨SimpleGraph.Coloring.mk (Fintype.equivFin _) fun h =>
          (Fintype.equivFin _).injective.ne h.ne⟩
    · obtain ⟨v, _, _, _, ⟨hvS, hv⟩, _⟩ := dirac_two_nonadj_simplicial_in hG hclq
      let e : G.induce (S.erase v : Set V) ↪g H :=
        ⟨⟨fun x => ⟨x.val, Finset.mem_of_mem_erase x.prop⟩,
          fun _ _ h => Subtype.ext (Subtype.mk.inj h)⟩, Iff.rfl⟩
      obtain ⟨c⟩ := (ih (S.erase v) (Finset.erase_ssubset hvS)).mono e.cliqueNum_le
      let N : Finset (S.erase v : Set V) := Finset.univ.filter fun y => G.Adj v y.val
      have hNclq : H.IsClique
          ((insert ⟨v, hvS⟩ (N.map e.toEmbedding) : Finset (S : Set V)) : Set (S : Set V)) := by
        rw [Finset.coe_insert, SimpleGraph.isClique_insert, Finset.coe_map]
        exact ⟨fun _ ⟨a, ha, h1⟩ _ ⟨b, hb, h2⟩ hne => h1 ▸ h2 ▸
            hv _ (Finset.mem_of_mem_erase a.prop) _ (Finset.mem_of_mem_erase b.prop)
              (Finset.mem_filter.1 ha).2 (Finset.mem_filter.1 hb).2
              fun h => hne (h1.symm.trans ((congrArg e (Subtype.ext h)).trans h2)),
          fun _ ⟨b, hb, h2⟩ _ => h2 ▸ (Finset.mem_filter.1 hb).2⟩
      have hN_lt : N.card < H.cliqueNum := by
        have hle := hNclq.card_le_cliqueNum
        rw [Finset.card_insert_of_notMem (by simp [e, Finset.mem_erase]), Finset.card_map] at hle
        omega
      obtain ⟨col, -, hcol⟩ := Finset.exists_mem_notMem_of_card_lt_card <|
        (Finset.card_image_le (f := c)).trans_lt (by simpa [Fintype.card_fin] using hN_lt :
          N.card < (Finset.univ : Finset (Fin H.cliqueNum)).card)
      refine ⟨SimpleGraph.Coloring.mk (fun x => if hx : x.val = v then col
        else c ⟨x.val, Finset.mem_erase.2 ⟨hx, x.prop⟩⟩) fun {x y} hadj => ?_⟩
      split_ifs with hx hy hy
      · exact (hadj.ne (Subtype.ext (hx.trans hy.symm))).elim
      · exact fun h => hcol (Finset.mem_image.2 ⟨⟨y.val, Finset.mem_erase.2 ⟨hy, y.prop⟩⟩,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, hx ▸ hadj⟩, h.symm⟩)
      · exact fun h => hcol (Finset.mem_image.2 ⟨⟨x.val, Finset.mem_erase.2 ⟨hx, x.prop⟩⟩,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, hy ▸ hadj.symm⟩, h⟩)
      · exact c.valid (v := ⟨x.val, Finset.mem_erase.2 ⟨hx, x.prop⟩⟩)
          (w := ⟨y.val, Finset.mem_erase.2 ⟨hy, y.prop⟩⟩) hadj
  have hperf_compl : IsPerfect Gᶜ := (lovasz_perfect_graph_theorem G).1 hperf
  refine ⟨hperf, hperf_compl, fun S => ?_⟩
  rw [SimpleGraph.isPerfect_iff.1 hperf_compl S, induce_compl, SimpleGraph.cliqueNum_compl]

/-- **Perfection of all bipartite and co-bipartite graphs.** -/
theorem bipartite_and_cobipartite_isPerfect {V : Type u} {G : SimpleGraph V}
    (hG : G.Colorable 2) : IsPerfect G ∧ IsPerfect Gᶜ := by
  classical
  have hperf : IsPerfect G := isPerfect_iff_forall_colorable.2 fun S => by
    rcases S.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
    · have : IsEmpty ((∅ : Finset V) : Set V) := Set.isEmpty_coe_sort.2 (Finset.coe_eq_empty.2 rfl)
      exact SimpleGraph.Colorable.of_isEmpty _
    · by_cases hedge : ∃ x y : (S : Set V), (G.induce (S : Set V)).Adj x y
      · obtain ⟨x, y, hxy⟩ := hedge
        exact (hG.of_hom (SimpleGraph.Embedding.induce (S : Set V)).toHom).mono
          (by simpa only [Finset.card_pair hxy.ne] using
            (show (G.induce (S : Set V)).IsClique (({x, y} : Finset _) : Set _) by
              simpa only [Finset.coe_pair, SimpleGraph.isClique_pair] using
                fun _ => hxy).card_le_cliqueNum)
      · have : Nonempty (S : Set V) := ⟨⟨v, hv⟩⟩
        exact SimpleGraph.Colorable.mono
          (Nat.one_le_iff_ne_zero.2 (G.induce (S : Set V)).cliqueNum_ne_zero_of_finite)
          ⟨SimpleGraph.Coloring.mk (fun _ => (0 : Fin 1)) fun {u w} h _ => hedge ⟨u, w, h⟩⟩
  exact ⟨hperf, (lovasz_perfect_graph_theorem G).1 hperf⟩

/-- Poset comparability graph: `G` is the comparability graph (`SimpleGraph.comparabilityGraph`)
of some partial order on `V`. -/
@[expose] def IsComparabilityGraph {V : Type u} (G : SimpleGraph V) : Prop :=
  ∃ _ : PartialOrder V, G = SimpleGraph.comparabilityGraph V

/-- **Perfection of all comparability and co-comparability graphs** (L. Mirsky 1971 via
`SimpleGraph.isPerfect_comparabilityGraph` & R. P. Dilworth 1950 via Lovász's Perfect Graph
Theorem). -/
theorem comparability_and_cocomparability_isPerfect {V : Type u} {G : SimpleGraph V}
    (hG : IsComparabilityGraph G) : IsPerfect G ∧ IsPerfect Gᶜ := by
  obtain ⟨_, rfl⟩ := hG
  exact ⟨SimpleGraph.isPerfect_comparabilityGraph,
    (lovasz_perfect_graph_theorem _).1 SimpleGraph.isPerfect_comparabilityGraph⟩

/-! ### Földes–Hammer split graphs -/

/-- Split graph: vertex partition into a finite clique `C : Finset V` and an independent set
`V \ C`. -/
@[expose] def IsSplitGraph {V : Type u} (G : SimpleGraph V) : Prop :=
  ∃ C : Finset V,
    (∀ x ∈ C, ∀ y ∈ C, x ≠ y → G.Adj x y) ∧
    (∀ x : V, x ∉ C → ∀ y : V, y ∉ C → ¬ G.Adj x y)

/-- Absence of an induced `2 K_2` (two vertex-disjoint edges with no crossing edges). -/
@[expose] def IsTwoK2Free {V : Type u} (G : SimpleGraph V) : Prop :=
  ∀ a b c d : V,
    a ≠ c → a ≠ d → b ≠ c → b ≠ d → G.Adj a b → G.Adj c d →
      G.Adj a c ∨ G.Adj a d ∨ G.Adj b c ∨ G.Adj b d

private theorem cycleGraph_emb_four {V : Type u} {G : SimpleGraph V} {a b c d : V}
    (hac : a ≠ c) (hbd : b ≠ d)
    (e1 : G.Adj a b) (e2 : G.Adj b c) (e3 : G.Adj c d) (e4 : G.Adj d a)
    (n1 : ¬ G.Adj a c) (n2 : ¬ G.Adj b d) :
    SimpleGraph.IsIndContained (SimpleGraph.cycleGraph 4) G := by
  let f : Fin 4 → V := fun i => match i with | 0 => a | 1 => b | 2 => c | 3 => d
  refine ⟨{ toFun := f, inj' := ?_, map_rel_iff' := ?_ }⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> grind [SimpleGraph.irrefl]
  · intro i j
    change G.Adj (f i) (f j) ↔ (SimpleGraph.cycleGraph 4).Adj i j
    rw [SimpleGraph.cycleGraph_adj_iff_val (by omega)]
    fin_cases i <;> fin_cases j <;> grind [SimpleGraph.adj_comm, SimpleGraph.irrefl]

private theorem isChordal_of_isSplitGraph {V : Type u} {G : SimpleGraph V}
    (hsplit : IsSplitGraph G) : IsChordal G := by
  obtain ⟨C, hC_clq, hC_ind⟩ := hsplit
  rw [SimpleGraph.isChordal_iff_not_cycleGraph_isIndContained]
  rintro n hn ⟨f⟩
  have hcy (a b : Fin n) := SimpleGraph.cycleGraph_adj_iff_val (by omega : 2 ≤ n) (u := a) (v := b)
  have hmem (i j : Fin n) (h : (SimpleGraph.cycleGraph n).Adj i j) : f i ∈ C ∨ f j ∈ C :=
    by_contra fun h' => hC_ind _ (not_or.1 h').1 _ (not_or.1 h').2 (f.map_adj_iff.2 h)
  have hnon (i j : Fin n) (hne : i ≠ j) (h : ¬ (SimpleGraph.cycleGraph n).Adj i j) :
      ¬ (f i ∈ C ∧ f j ∈ C) := fun ⟨hi, hj⟩ =>
    h (f.map_adj_iff.1 (hC_clq _ hi _ hj (f.injective.ne hne)))
  grind [hmem ⟨0, by omega⟩ ⟨1, by omega⟩ ((hcy _ _).2 (by grind)),
    hmem ⟨1, by omega⟩ ⟨2, by omega⟩ ((hcy _ _).2 (by grind)),
    hmem ⟨2, by omega⟩ ⟨3, by omega⟩ ((hcy _ _).2 (by grind)),
    hmem ⟨0, by omega⟩ ⟨n - 1, by omega⟩ ((hcy _ _).2 (by grind)),
    hnon ⟨0, by omega⟩ ⟨2, by omega⟩ (by grind) ((hcy _ _).not.2 (by grind)),
    hnon ⟨1, by omega⟩ ⟨3, by omega⟩ (by grind) ((hcy _ _).not.2 (by grind)),
    hnon ⟨1, by omega⟩ ⟨n - 1, by omega⟩ (by grind) ((hcy _ _).not.2 (by grind))]

/-- **S. Földes & P. L. Hammer's (1977) Split Graph Theorem (`iff`).** `G` is a split graph iff
both `G` and `Gᶜ` are chordal iff `G` is `{2 K_2, C_4, C_5}`-free; every split graph is perfect. -/
theorem foldes_hammer_split_graph_iff {V : Type u} [Finite V] (G : SimpleGraph V) :
    (IsSplitGraph G ↔ IsChordal G ∧ IsChordal Gᶜ) ∧
      (IsSplitGraph G ↔
        IsTwoK2Free G ∧ ¬ SimpleGraph.IsIndContained (SimpleGraph.cycleGraph 4) G ∧
          ¬ SimpleGraph.IsIndContained (SimpleGraph.cycleGraph 5) G) ∧
      (IsSplitGraph G → IsPerfect G) := by
  classical
  cases nonempty_fintype V
  have h12 : IsSplitGraph G → IsChordal G ∧ IsChordal Gᶜ := fun ⟨C, hC_clq, hC_ind⟩ =>
    ⟨isChordal_of_isSplitGraph ⟨C, hC_clq, hC_ind⟩,
     isChordal_of_isSplitGraph ⟨Finset.univ \ C, fun x hx y hy hne =>
       ⟨hne, hC_ind x (Finset.mem_sdiff.1 hx).2 y (Finset.mem_sdiff.1 hy).2⟩,
       fun x hx y hy ⟨hne, hnadj⟩ => hnadj (hC_clq x
         (by_contra fun h => hx (Finset.mem_sdiff.2 ⟨Finset.mem_univ x, h⟩)) y
         (by_contra fun h => hy (Finset.mem_sdiff.2 ⟨Finset.mem_univ y, h⟩)) hne)⟩⟩
  have h23 : IsChordal G ∧ IsChordal Gᶜ → IsTwoK2Free G ∧
      ¬ SimpleGraph.IsIndContained (SimpleGraph.cycleGraph 4) G ∧
      ¬ SimpleGraph.IsIndContained (SimpleGraph.cycleGraph 5) G := fun ⟨hG, hGc⟩ =>
    ⟨fun a b c d hac had hbc hbd hab hcd => by
      by_contra! ⟨hnac, hnad, hnbc, hnbd⟩
      exact SimpleGraph.isChordal_iff_not_cycleGraph_isIndContained.1 hGc 4 (by omega) <|
        cycleGraph_emb_four (G.ne_of_adj hab) (G.ne_of_adj hcd) ⟨hac, hnac⟩
          ⟨hbc.symm, fun h => hnbc h.symm⟩ ⟨hbd, hnbd⟩ ⟨had.symm, fun h => hnad h.symm⟩
          (fun h => h.2 hab) (fun h => h.2 hcd),
     SimpleGraph.isChordal_iff_not_cycleGraph_isIndContained.1 hG 4 (by omega),
     SimpleGraph.isChordal_iff_not_cycleGraph_isIndContained.1 hG 5 (by omega)⟩
  have h31 : (IsTwoK2Free G ∧ ¬ SimpleGraph.IsIndContained (SimpleGraph.cycleGraph 4) G ∧
      ¬ SimpleGraph.IsIndContained (SimpleGraph.cycleGraph 5) G) → IsSplitGraph G :=
    fun ⟨h2k2, hno4, hno5⟩ => by
      have hG : IsChordal G :=
        SimpleGraph.isChordal_iff_not_cycleGraph_isIndContained.2 fun n hn ⟨f⟩ => by
        rcases (by omega : n = 4 ∨ n = 5 ∨ 6 ≤ n) with rfl | rfl | hn6
        · exact hno4 ⟨f⟩
        · exact hno5 ⟨f⟩
        · have hcy (a b : Fin n) :=
            SimpleGraph.cycleGraph_adj_iff_val (by omega : 2 ≤ n) (u := a) (v := b)
          have hne {a b : Fin n} (h : a.val ≠ b.val) := f.injective.ne (Fin.ne_of_val_ne h)
          have := h2k2 (f ⟨0, by omega⟩) (f ⟨1, by omega⟩) (f ⟨3, by omega⟩) (f ⟨4, by omega⟩)
            (hne (by simp)) (hne (by simp)) (hne (by simp)) (hne (by simp))
            (f.map_adj_iff.2 ((hcy _ _).2 (by grind))) (f.map_adj_iff.2 ((hcy _ _).2 (by grind)))
          simp only [f.map_adj_iff, hcy] at this
          grind
      have hind : ∀ S : Finset V, ∃ C ⊆ S, (∀ x ∈ C, ∀ y ∈ C, x ≠ y → G.Adj x y) ∧
          (∀ x ∈ S, x ∉ C → ∀ y ∈ S, y ∉ C → ¬ G.Adj x y) := fun S => by
        induction S using Finset.strongInduction with | H S ih =>
        rcases S.eq_empty_or_nonempty with rfl | hne
        · exact ⟨∅, Finset.Subset.rfl, by simp, by simp⟩
        · obtain ⟨v, hvS, hv⟩ := (dirac_fulkerson_gross_chordal_iff G).2.1 hG S hne
          obtain ⟨C, hCsub, hCclq, hCind⟩ := ih (S.erase v) (Finset.erase_ssubset hvS)
          have hCsubS : C ⊆ S := hCsub.trans (Finset.erase_subset _ _)
          by_cases hex : ∃ w ∈ S.erase v, w ∉ C ∧ G.Adj v w
          · obtain ⟨w, hwer, hwC, hvw⟩ := hex
            have hwS : w ∈ S := Finset.mem_of_mem_erase hwer
            have hv_uniq : ∀ u ∈ S.erase v, u ∉ C → u ≠ w → ¬ G.Adj v u :=
              fun u huer huC huw hvu => hCind w hwer hwC u huer huC
                (hv.2 w hwS u (Finset.mem_of_mem_erase huer) hvw hvu huw.symm)
            by_cases hall : ∀ c ∈ C, G.Adj w c
            · exact ⟨insert w C, Finset.insert_subset hwS hCsubS, by grind [SimpleGraph.adj_comm],
                fun _ _ _ _ _ _ => by grind [SimpleGraph.adj_comm, G.loopless.irrefl]⟩
            · push Not at hall
              obtain ⟨c, hcC, hwc⟩ := hall
              have ne_v {x} (hx : x ∈ C) : v ≠ x := (Finset.ne_of_mem_erase (hCsub hx)).symm
              have ne_w {x} (hx : x ∈ C) : w ≠ x := fun e => hwC (e ▸ hx)
              have hvc : ¬ G.Adj v c := fun h => hwc (hv.2 w hwS c (hCsubS hcC) hvw h (ne_w hcC))
              have hw_er : ∀ c' ∈ C.erase c, G.Adj w c' := fun c' hc' =>
                let hc'C := Finset.mem_of_mem_erase hc'
                (h2k2 v w c c' (ne_v hcC) (ne_v hc'C) (ne_w hcC) (ne_w hc'C) hvw
                  (hCclq c hcC c' hc'C (Finset.ne_of_mem_erase hc').symm)).elim (hvc · |>.elim)
                  fun h => h.elim (hv.2 w hwS c' (hCsubS hc'C) hvw · (ne_w hc'C))
                    (·.elim (hwc · |>.elim) id)
              have hc_ind : ∀ u ∈ S.erase v, u ∉ C → ¬ G.Adj c u := fun u huer huC hcu =>
                (eq_or_ne u w).elim (fun h => hwc (h ▸ hcu.symm)) fun huw => by
                  grind [h2k2 v w c u (ne_v hcC) (Finset.ne_of_mem_erase huer).symm (ne_w hcC)
                    huw.symm hvw hcu, hv_uniq u huer huC huw, hCind w hwer hwC u huer huC]
              exact ⟨insert w (C.erase c),
                Finset.insert_subset hwS ((Finset.erase_subset c C).trans hCsubS),
                by grind [SimpleGraph.adj_comm],
                fun _ _ _ _ _ _ => by grind [SimpleGraph.adj_comm, G.loopless.irrefl]⟩
          · push Not at hex
            exact ⟨C, hCsubS, hCclq,
              fun _ _ _ _ _ _ => by grind [SimpleGraph.adj_comm, G.loopless.irrefl]⟩
      exact (hind Finset.univ).imp fun _ ⟨_, hclq, hi⟩ =>
        ⟨hclq, fun x hx y hy => hi x (Finset.mem_univ x) hx y (Finset.mem_univ y) hy⟩
  exact ⟨⟨h12, fun h => h31 (h23 h)⟩, ⟨fun h => h23 (h12 h), h31⟩,
    fun h => (chordal_and_cochordal_isPerfect (h12 h).1).1⟩

/-! ### Interval graphs, asteroidal triples, and odd holes -/

/-- Integer interval intersection graph (`[l v, r v] ⊆ ℤ`). -/
@[expose] def IsIntervalGraph {V : Type u} (G : SimpleGraph V) : Prop :=
  ∃ l r : V → ℤ,
    (∀ v : V, l v ≤ r v) ∧
    (∀ u v : V, u ≠ v → (G.Adj u v ↔ max (l u) (l v) ≤ min (r u) (r v)))

/-- Asteroidal triple `(a, b, c)` (C. G. Lekkerkerker & J. C. Boland 1962): three pairwise
non-adjacent vertices such that each pair is connected by a walk avoiding the closed neighborhood
of the third. -/
@[expose] def IsAsteroidalTriple {V : Type u} (G : SimpleGraph V) (a b c : V) : Prop :=
  a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ¬ G.Adj a b ∧ ¬ G.Adj a c ∧ ¬ G.Adj b c ∧
    (∃ p : G.Walk a b, ∀ w ∈ p.support, w ≠ c ∧ ¬ G.Adj w c) ∧
    (∃ p : G.Walk a c, ∀ w ∈ p.support, w ≠ b ∧ ¬ G.Adj w b) ∧
    (∃ p : G.Walk b c, ∀ w ∈ p.support, w ≠ a ∧ ¬ G.Adj w a)

/-- The `7`-vertex subdivided claw tree (center `0`, arms `0-1-4`, `0-2-5`, `0-3-6`). -/
@[expose] def subdividedClawGraph : SimpleGraph (Fin 7) where
  Adj u v :=
    (u.val = 0 ∧ (v.val = 1 ∨ v.val = 2 ∨ v.val = 3)) ∨
    (v.val = 0 ∧ (u.val = 1 ∨ u.val = 2 ∨ u.val = 3)) ∨
    (u.val = 1 ∧ v.val = 4) ∨ (v.val = 1 ∧ u.val = 4) ∨
    (u.val = 2 ∧ v.val = 5) ∨ (v.val = 2 ∧ u.val = 5) ∨
    (u.val = 3 ∧ v.val = 6) ∨ (v.val = 3 ∧ u.val = 6)
  symm := ⟨fun u v => by
    revert u v
    decide⟩
  loopless := ⟨fun x h => absurd h (by revert x; decide)⟩

/-- Computable adjacency decidability for `subdividedClawGraph`. -/
instance instDecidableRelSubdividedClawGraphAdj : DecidableRel subdividedClawGraph.Adj :=
  fun u v => inferInstanceAs (Decidable (
    (u.val = 0 ∧ (v.val = 1 ∨ v.val = 2 ∨ v.val = 3)) ∨
    (v.val = 0 ∧ (u.val = 1 ∨ u.val = 2 ∨ u.val = 3)) ∨
    (u.val = 1 ∧ v.val = 4) ∨ (v.val = 1 ∧ u.val = 4) ∨
    (u.val = 2 ∧ v.val = 5) ∨ (v.val = 2 ∧ u.val = 5) ∨
    (u.val = 3 ∧ v.val = 6) ∨ (v.val = 3 ∧ u.val = 6)))

private theorem subdividedClawGraph_isTree : subdividedClawGraph.IsTree := by
  let p : Fin 7 → Fin 7 := fun i => match i with | 0 | 1 | 2 | 3 => 0 | 4 => 1 | 5 => 2 | 6 => 3
  have hlt : ∀ i : Fin 7, i ≠ 0 → p i < i := by decide
  rw [show subdividedClawGraph = SimpleGraph.parentTree p by
    ext u v
    rw [SimpleGraph.parentTree_adj hlt]
    revert u v
    decide]
  exact SimpleGraph.parentTree_isTree hlt

private theorem intervalGraph_props {W : Type u} (H : SimpleGraph W) (hH : IsIntervalGraph H) :
    IsChordal H ∧ IsPerfect H ∧ IsComparabilityGraph Hᶜ ∧
    ∀ a b c : W, ¬ IsAsteroidalTriple H a b c := by
  obtain ⟨l, r, hlr, hadj⟩ := hH
  have hchord : IsChordal H := SimpleGraph.isChordal_iff_not_cycleGraph_isIndContained.2
    fun n hn ⟨f⟩ => SimpleGraph.isChordal_iff_not_cycleGraph_isIndContained.1
      ((dirac_fulkerson_gross_chordal_iff (SimpleGraph.cycleGraph n)).2.2 fun S hne => by
        obtain ⟨i₀, hi₀S, hi₀⟩ := Finset.exists_min_image S (fun i => r (f i)) hne
        refine ⟨i₀, hi₀S, hi₀S, fun a ha b hb hia hib hab => f.map_adj_iff.1 <|
          (hadj _ _ (f.injective.ne hab)).2 ?_⟩
        have := (hadj _ _ (f.map_adj_iff.2 hia).ne).1 (f.map_adj_iff.2 hia)
        have := (hadj _ _ (f.map_adj_iff.2 hib).ne).1 (f.map_adj_iff.2 hib)
        have := hi₀ a ha
        have := hi₀ b hb
        grind) n hn ⟨SimpleGraph.Embedding.refl⟩
  have hdisj (u v : W) (huv : u ≠ v) (hnadj : ¬ H.Adj u v) : r u < l v ∨ r v < l u := by
    rw [hadj u v huv] at hnadj
    grind [hlr u, hlr v]
  have hcomp : IsComparabilityGraph Hᶜ := ⟨{
      le := fun u v => u = v ∨ r u < l v, lt := fun u v => r u < l v
      le_refl := fun _ => Or.inl rfl, le_trans := fun _ y _ _ _ => by grind [hlr y]
      lt_iff_le_not_ge := fun a b => by grind [hlr a, hlr b]
      le_antisymm := fun a b _ _ => by grind [hlr a, hlr b] }, by
    ext u v
    simp only [SimpleGraph.compl_adj, SimpleGraph.comparabilityGraph_adj]
    exact ⟨fun ⟨huv, hnadj⟩ => hdisj u v huv hnadj, fun (h : r u < l v ∨ r v < l u) =>
      let huv : u ≠ v := fun _ => by grind [hlr u]
      ⟨huv, fun hA => by grind [(hadj u v huv).1 hA, hlr u, hlr v]⟩⟩⟩
  have hnoAT : ∀ a b c : W, ¬ IsAsteroidalTriple H a b c := by
    have hinv (m : W) {u v : W} (p : H.Walk u v) (hp : ∀ w ∈ p.support, w ≠ m ∧ ¬ H.Adj w m) :
        r u < l m ↔ r v < l m := by
      induction p with
      | nil => rfl
      | @cons u x _ hux q ih =>
        grind [(hadj u x hux.ne).1 hux,
          hdisj u m (hp u List.mem_cons_self).1 (hp u List.mem_cons_self).2,
          hdisj x m (hp x (List.mem_cons_of_mem _ q.start_mem_support)).1
            (hp x (List.mem_cons_of_mem _ q.start_mem_support)).2,
          ih fun w hw => hp w (List.mem_cons_of_mem _ hw), hlr u, hlr x, hlr m]
    intro a b c ⟨hab, hac, hbc, hnab, hnac, hnbc, ⟨pab, hpab⟩, ⟨pac, hpac⟩, ⟨pbc, hpbc⟩⟩
    grind [hinv c pab hpab, hinv b pac hpac, hinv a pbc hpbc,
      hdisj a b hab hnab, hdisj a c hac hnac, hdisj b c hbc hnbc, hlr a, hlr b, hlr c]
  exact ⟨hchord, (chordal_and_cochordal_isPerfect hchord).1, hcomp, hnoAT⟩

/-- **Integer-interval-graph hierarchy and asteroidal-triple separation.** Every integer interval
graph (`IsIntervalGraph`) is chordal, perfect, co-comparability, and asteroidal-triple-free;
whereas `subdividedClawGraph` is a tree (hence chordal and perfect) with asteroidal triple
`(4, 5, 6)`, so strictly not an integer interval graph. -/
theorem intervalGraph_chordal_perfect_atFree_and_separation {V : Type u} (G : SimpleGraph V) :
    (IsIntervalGraph G →
      IsChordal G ∧ IsPerfect G ∧ IsComparabilityGraph Gᶜ ∧
      ∀ a b c : V, ¬ IsAsteroidalTriple G a b c) ∧
    (subdividedClawGraph.IsTree ∧ IsChordal subdividedClawGraph ∧
      IsPerfect subdividedClawGraph ∧
      IsAsteroidalTriple subdividedClawGraph 4 5 6 ∧ ¬ IsIntervalGraph subdividedClawGraph) := by
  have hclaw_chord : IsChordal subdividedClawGraph :=
    fun _ p hp _ _ => subdividedClawGraph_isTree.isAcyclic p hp
  have hwalk (a u v b c : Fin 7) (h1 : subdividedClawGraph.Adj a u)
      (h2 : subdividedClawGraph.Adj u 0) (h3 : subdividedClawGraph.Adj 0 v)
      (h4 : subdividedClawGraph.Adj v b)
      (hav : ∀ w ∈ ([a, u, 0, v, b] : List (Fin 7)), w ≠ c ∧ ¬ subdividedClawGraph.Adj w c) :
      ∃ p : subdividedClawGraph.Walk a b, ∀ w ∈ p.support, w ≠ c ∧ ¬ subdividedClawGraph.Adj w c :=
    ⟨.cons h1 (.cons h2 (.cons h3 (.cons h4 .nil))), fun w hw => hav w
      (by simpa only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil] using hw)⟩
  have hclaw_AT : IsAsteroidalTriple subdividedClawGraph 4 5 6 :=
    ⟨by decide, by decide, by decide, by decide, by decide, by decide,
      hwalk 4 1 2 5 6 (by decide) (by decide) (by decide) (by decide) (by decide),
      hwalk 4 1 3 6 5 (by decide) (by decide) (by decide) (by decide) (by decide),
      hwalk 5 2 3 6 4 (by decide) (by decide) (by decide) (by decide) (by decide)⟩
  exact ⟨intervalGraph_props G, subdividedClawGraph_isTree, hclaw_chord,
    (chordal_and_cochordal_isPerfect hclaw_chord).1, hclaw_AT,
    fun h => (intervalGraph_props subdividedClawGraph h).2.2.2 4 5 6 hclaw_AT⟩

/-- **Exact Imperfection of All Odd Holes `C_{2k+1}` and Odd Antiholes `C_{2k+1}ᶜ` (`k ≥ 2`)**
(contrasted with even hole `C_4`, which is perfect yet not chordal), stated directly on Mathlib's
`SimpleGraph.cycleGraph`, `cliqueNum`, `indepNum`, `chromaticNumber`, `IsPerfect`, and
`IsChordal`. -/
theorem oddHole_and_oddAntihole_imperfect {k : ℕ} (hk : 2 ≤ k) :
    (SimpleGraph.cycleGraph (2 * k + 1)).cliqueNum = 2 ∧
      (SimpleGraph.cycleGraph (2 * k + 1)).indepNum = k ∧
      (SimpleGraph.cycleGraph (2 * k + 1)).chromaticNumber = 3 ∧
      ¬ IsPerfect (SimpleGraph.cycleGraph (2 * k + 1)) ∧
      (SimpleGraph.cycleGraph (2 * k + 1))ᶜ.cliqueNum = k ∧
      (SimpleGraph.cycleGraph (2 * k + 1))ᶜ.indepNum = 2 ∧
      (SimpleGraph.cycleGraph (2 * k + 1))ᶜ.chromaticNumber = (k + 1 : ℕ) ∧
      ¬ IsPerfect (SimpleGraph.cycleGraph (2 * k + 1))ᶜ ∧
      (IsPerfect (SimpleGraph.cycleGraph 4) ∧
        ¬ IsChordal (SimpleGraph.cycleGraph 4)) := by
  let n := 2 * k + 1
  let Cn := SimpleGraph.cycleGraph n
  have hadj_iff (u v : Fin n) :=
    SimpleGraph.cycleGraph_adj_iff_val (by omega : 2 ≤ n) (u := u) (v := v)
  have hω : Cn.cliqueNum = 2 := le_antisymm
    (by
      obtain ⟨C, hC⟩ := Cn.exists_isNClique_cliqueNum
      by_contra hgt
      obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ :=
        Finset.two_lt_card.1 (hC.card_eq.symm ▸ (by omega : 2 < Cn.cliqueNum))
      grind [(hadj_iff x y).1 (hC.isClique hx hy hxy),
        (hadj_iff x z).1 (hC.isClique hx hz hxz), (hadj_iff y z).1 (hC.isClique hy hz hyz)])
    (by
      have h01 : Cn.Adj ⟨0, by omega⟩ ⟨1, by omega⟩ := (hadj_iff _ _).2 (Or.inl rfl)
      simpa only [Finset.card_pair h01.ne] using
        (show Cn.IsClique (({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin n)) : Set (Fin n)) by
          simpa only [Finset.coe_pair, SimpleGraph.isClique_pair] using
            fun _ => h01).card_le_cliqueNum)
  have hα : Cn.indepNum = k := le_antisymm
    (by
      obtain ⟨I, hI⟩ := Cn.exists_isNIndepSet_indepNum
      have hdisj : Disjoint I (I.image (· + (1 : Fin n))) :=
        Finset.disjoint_left.2 fun _ hvI hvIm =>
          let ⟨u, huI, hu⟩ := Finset.mem_image.1 hvIm
          have h : Cn.Adj u (u + 1) :=
            SimpleGraph.cycleGraph_adj'.2 (Or.inr (by simp [Nat.mod_eq_of_lt (by omega : 1 < n)]))
          hI.isIndepSet huI (hu ▸ hvI) h.ne h
      have hcard := hI.card_eq
      finset_card [hdisj, add_left_injective (1 : Fin n), hcard])
    (by
      let f : Fin k → Fin n := fun j => ⟨2 * j.val, by omega⟩
      have hf : Function.Injective f := fun a b h => Fin.ext (by grind)
      have hle := (show Cn.IsIndepSet ((Finset.univ.image f : Finset (Fin n)) : Set (Fin n)) from
        fun _ hu _ hv _ hadj =>
          let ⟨a, _, ha⟩ := Finset.mem_image.1 hu
          let ⟨b, _, hb⟩ := Finset.mem_image.1 hv
          by grind [(hadj_iff (f a) (f b)).1 (ha ▸ hb ▸ hadj)]).card_le_indepNum
      finset_card [hf, hle])
  have hχ : Cn.chromaticNumber = 3 :=
    SimpleGraph.chromaticNumber_cycleGraph_of_odd n (by omega) ⟨k, rfl⟩
  have hωc : Cnᶜ.cliqueNum = k := (SimpleGraph.cliqueNum_compl (G := Cn)).trans hα
  have hαc : Cnᶜ.indepNum = 2 := (SimpleGraph.indepNum_compl (G := Cn)).trans hω
  have hχc : Cnᶜ.chromaticNumber = (k + 1 : ℕ) := le_antisymm
    (SimpleGraph.chromaticNumber_le_iff_colorable.2 ⟨SimpleGraph.Coloring.mk (fun x =>
      if x.val = 0 then ⟨k, Nat.lt_succ_self k⟩ else ⟨(x.val - 1) / 2, by omega⟩)
      fun {x y} hadj heq => by
        have hxv := congrArg Fin.val heq
        have hne : x.val ≠ y.val := Fin.val_ne_of_ne hadj.1
        split_ifs at hxv <;> first | omega | exact hadj.2 ((hadj_iff x y).2 (by grind))⟩)
    (SimpleGraph.le_chromaticNumber_iff_colorable.2 fun _ hc => by
      have hcard := card_le_indepNum_mul_of_colorable hc
      rw [Fintype.card_fin, hαc] at hcard
      omega)
  exact ⟨hω, hα, hχ, fun h => by simpa [Cn, n, hχ, hω] using h.chromaticNumber_eq_cliqueNum,
    hωc, hαc, hχc, fun h => by simpa [Cn, n, hχc, hωc] using h.chromaticNumber_eq_cliqueNum,
    (bipartite_and_cobipartite_isPerfect (SimpleGraph.IsBipartite.cycleGraph_of_even ⟨2, rfl⟩)).1,
    fun h => SimpleGraph.isChordal_iff_not_cycleGraph_isIndContained.1 h 4 le_rfl
      ⟨SimpleGraph.Embedding.refl⟩⟩

end Cslib.Combinatorics.ChordalAndPerfectGraphs
