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
import CslibFrontier.Tactic.FinsetCard
import CslibFrontier.Tactic.UpdateSimp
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
  have hcol : ∀ (n : ℕ) {W : Type u} [Fintype W] (H : SimpleGraph W),
      Fintype.card W = n → IsChordal H → H.Colorable H.cliqueNum := by
    intro n
    induction n with
    | zero =>
      intro W _ H hcard _
      have := Fintype.card_eq_zero_iff.1 hcard
      exact SimpleGraph.Colorable.of_isEmpty _
    | succ n ih =>
      intro W _ H hcard hH
      obtain ⟨v, _, hv_simp⟩ := (dirac_fulkerson_gross_chordal_iff H).2.1 hH Finset.univ
        (Finset.card_pos.1 (by simp [hcard]))
      have hclq : H.IsClique ((insert v (H.neighborFinset v) : Finset W) : Set W) := by
        rw [Finset.coe_insert, SimpleGraph.isClique_insert]
        exact ⟨fun x hx y hy hne => hv_simp.2 x (Finset.mem_univ _) y (Finset.mem_univ _)
            ((H.mem_neighborFinset v x).1 hx) ((H.mem_neighborFinset v y).1 hy) hne,
          fun _ hy _ => (H.mem_neighborFinset v _).1 hy⟩
      have hN_lt_ω : (H.neighborFinset v).card < H.cliqueNum := by
        have hle := hclq.card_le_cliqueNum
        rw [Finset.card_insert_of_notMem (H.notMem_neighborFinset_self v)] at hle
        omega
      have hcard' : Fintype.card {u : W // u ≠ v} = n := by
        have h1 := Fintype.card_subtype_compl (fun u : W => u = v)
        simp only [Fintype.card_unique] at h1
        rw [h1, hcard]
        omega
      obtain ⟨c⟩ := (ih (H.induce {u | u ≠ v}) hcard' (hH.induce _)).mono (H.cliqueNum_induce_le _)
      let f (x : W) : Fin H.cliqueNum := if hx : x = v then ⟨0, by omega⟩ else c ⟨x, hx⟩
      obtain ⟨col, -, hcol⟩ := Finset.exists_mem_notMem_of_card_lt_card <|
        (Finset.card_image_le (f := f)).trans_lt
          (by simpa only [Finset.card_univ, Fintype.card_fin] using hN_lt_ω :
            (H.neighborFinset v).card < (Finset.univ : Finset (Fin H.cliqueNum)).card)
      refine ⟨SimpleGraph.Coloring.mk (Function.update f v col) fun {x y} hadj => ?_⟩
      rcases eq_or_ne x v with rfl | hxv
      · update_simp [hadj.ne'] using fun h =>
          hcol (Finset.mem_image.2 ⟨y, (H.mem_neighborFinset x y).2 hadj, h.symm⟩)
      · rcases eq_or_ne y v with rfl | hyv
        · update_simp [hxv] using fun h =>
            hcol (Finset.mem_image.2 ⟨x, (H.mem_neighborFinset y x).2 hadj.symm, h⟩)
        · update_simp [hxv, hyv]
          simpa only [f, hxv, hyv, ↓reduceDIte] using c.valid (v := ⟨x, hxv⟩) (w := ⟨y, hyv⟩) hadj
  have hperf : IsPerfect G := isPerfect_iff_forall_colorable.2 fun S =>
    hcol S.card (G.induce (S : Set V)) (Fintype.card_coe S) (hG.induce _)
  have hperf_compl : IsPerfect Gᶜ := (lovasz_perfect_graph_theorem G).1 hperf
  refine ⟨hperf, hperf_compl, fun S => ?_⟩
  rw [SimpleGraph.isPerfect_iff.1 hperf_compl S, induce_compl, SimpleGraph.cliqueNum_compl]

/-- **Perfection of all bipartite and co-bipartite graphs.** -/
theorem bipartite_and_cobipartite_isPerfect {V : Type u} {G : SimpleGraph V}
    (hG : G.Colorable 2) : IsPerfect G ∧ IsPerfect Gᶜ := by
  classical
  have hperf : IsPerfect G := by
    rw [isPerfect_iff_forall_colorable]
    intro S
    by_cases hSne : S.Nonempty
    · by_cases hedge : ∃ x y : (S : Set V), (G.induce (S : Set V)).Adj x y
      · obtain ⟨x, y, hxy⟩ := hedge
        have h2 : 2 ≤ (G.induce (S : Set V)).cliqueNum := by
          have hclq : (G.induce (S : Set V)).IsClique
              (({x, y} : Finset (S : Set V)) : Set (S : Set V)) := by
            rw [Finset.coe_pair, SimpleGraph.isClique_pair]
            exact fun _ => hxy
          simpa only [Finset.card_pair (G.ne_of_adj hxy ∘ congrArg Subtype.val)] using
            hclq.card_le_cliqueNum
        exact (hG.of_hom (SimpleGraph.Embedding.induce (S : Set V)).toHom).mono h2
      · obtain ⟨v, hv⟩ := hSne
        have : Nonempty (S : Set V) := ⟨⟨v, hv⟩⟩
        have h1 : 1 ≤ (G.induce (S : Set V)).cliqueNum :=
          Nat.one_le_iff_ne_zero.2 (G.induce (S : Set V)).cliqueNum_ne_zero_of_finite
        exact SimpleGraph.Colorable.mono h1 ⟨SimpleGraph.Coloring.mk (fun _ => (0 : Fin 1))
          fun {u v} hadj _ => hedge ⟨u, v, hadj⟩⟩
    · have : IsEmpty (S : Set V) :=
        Set.isEmpty_coe_sort.2 (Finset.coe_eq_empty.2 (Finset.not_nonempty_iff_eq_empty.1 hSne))
      exact SimpleGraph.Colorable.of_isEmpty _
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

private theorem cycleGraph_emb_five {V : Type u} {G : SimpleGraph V} {a b c d e : V}
    (e1 : G.Adj a b) (e2 : G.Adj b c) (e3 : G.Adj c d) (e4 : G.Adj d e) (e5 : G.Adj e a)
    (n1 : ¬ G.Adj a c) (n2 : ¬ G.Adj a d) (n3 : ¬ G.Adj b d) (n4 : ¬ G.Adj b e)
    (n5 : ¬ G.Adj c e) : SimpleGraph.IsIndContained (SimpleGraph.cycleGraph 5) G := by
  let f : Fin 5 → V := fun i => match i with | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e
  refine ⟨{ toFun := f, inj' := ?_, map_rel_iff' := ?_ }⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> grind [SimpleGraph.adj_comm, SimpleGraph.irrefl]
  · intro i j
    change G.Adj (f i) (f j) ↔ (SimpleGraph.cycleGraph 5).Adj i j
    rw [SimpleGraph.cycleGraph_adj_iff_val (by omega)]
    fin_cases i <;> fin_cases j <;> grind [SimpleGraph.adj_comm, SimpleGraph.irrefl]

private theorem isChordal_of_isSplitGraph {V : Type u} {G : SimpleGraph V}
    (hsplit : IsSplitGraph G) : IsChordal G := by
  obtain ⟨C, hC_clq, hC_ind⟩ := hsplit
  rw [SimpleGraph.isChordal_iff_not_cycleGraph_isIndContained]
  rintro n hn ⟨f⟩
  have hedge (i j : Fin n) (hij : (SimpleGraph.cycleGraph n).Adj i j) : f i ∈ C ∨ f j ∈ C :=
    by_contra fun h => by
      push Not at h
      exact hC_ind _ h.1 _ h.2 (f.map_adj_iff.2 hij)
  have hnonadj {a b : ℕ} (ha : a < n) (hb : b < n) (hgap : a + 1 < b)
      (hwrap : ¬ (a = 0 ∧ b + 1 = n)) : ¬ (f ⟨a, ha⟩ ∈ C ∧ f ⟨b, hb⟩ ∈ C) := fun ⟨hi, hj⟩ => by
    have hadj := (SimpleGraph.cycleGraph_adj_iff_val (by omega)).1 <| f.map_adj_iff.1 <|
      hC_clq _ hi _ hj (f.injective.ne (Fin.ne_of_val_ne (show a ≠ b by omega)))
    dsimp only at hadj
    omega
  have hc_adj {a b : ℕ} (ha : a < n) (hb : b < n) (h : a + 1 = b) :
      (SimpleGraph.cycleGraph n).Adj ⟨a, ha⟩ ⟨b, hb⟩ :=
    (SimpleGraph.cycleGraph_adj_iff_val (by omega)).2 (Or.inl h)
  have h01 := hedge ⟨0, by omega⟩ ⟨1, by omega⟩ (hc_adj _ _ rfl)
  have h12 := hedge ⟨1, by omega⟩ ⟨2, by omega⟩ (hc_adj _ _ rfl)
  have h23 := hedge ⟨2, by omega⟩ ⟨3, by omega⟩ (hc_adj _ _ rfl)
  have hn02 := hnonadj (a := 0) (b := 2) (by omega) (by omega) (by omega) (by omega)
  have hn13 := hnonadj (a := 1) (b := 3) (by omega) (by omega) (by omega) (by omega)
  by_cases h4 : n = 4
  · have h30 := hedge ⟨3, by omega⟩ ⟨0, by omega⟩
      ((SimpleGraph.cycleGraph_adj_iff_val (by omega)).2
        (Or.inr (Or.inr (Or.inr ⟨rfl, show 3 + 1 = n by omega⟩))))
    grind
  · have h34 := hedge ⟨3, by omega⟩ ⟨4, by omega⟩ (hc_adj _ _ rfl)
    have hn03 := hnonadj (a := 0) (b := 3) (by omega) (by omega) (by omega) (by omega)
    have hn14 := hnonadj (a := 1) (b := 4) (by omega) (by omega) (by omega) (by omega)
    grind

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
  have h12 : IsSplitGraph G → IsChordal G ∧ IsChordal Gᶜ := fun hsplit => by
    obtain ⟨C, hC_clq, hC_ind⟩ := hsplit
    refine ⟨isChordal_of_isSplitGraph ⟨C, hC_clq, hC_ind⟩,
      isChordal_of_isSplitGraph ⟨Finset.univ \ C, fun x hx y hy hne =>
        ⟨hne, hC_ind x (Finset.mem_sdiff.1 hx).2 y (Finset.mem_sdiff.1 hy).2⟩,
        fun x hx y hy hpair => hpair.2 (hC_clq x
          (by_contra fun h => hx (Finset.mem_sdiff.2 ⟨Finset.mem_univ x, h⟩)) y
          (by_contra fun h => hy (Finset.mem_sdiff.2 ⟨Finset.mem_univ y, h⟩)) hpair.1)⟩⟩
  have h23 : IsChordal G ∧ IsChordal Gᶜ →
      IsTwoK2Free G ∧ ¬ SimpleGraph.IsIndContained (SimpleGraph.cycleGraph 4) G ∧
        ¬ SimpleGraph.IsIndContained (SimpleGraph.cycleGraph 5) G := fun ⟨hG, hGc⟩ =>
    ⟨fun a b c d hac had hbc hbd hab hcd => by
      by_contra! hno
      obtain ⟨hnac, hnad, hnbc, hnbd⟩ := hno
      exact SimpleGraph.isChordal_iff_not_cycleGraph_isIndContained.1 hGc 4 (by omega) <|
        cycleGraph_emb_four (G.ne_of_adj hab) (G.ne_of_adj hcd) ⟨hac, hnac⟩
          ⟨hbc.symm, fun h => hnbc h.symm⟩ ⟨hbd, hnbd⟩ ⟨had.symm, fun h => hnad h.symm⟩
          (fun h => h.2 hab) (fun h => h.2 hcd),
     SimpleGraph.isChordal_iff_not_cycleGraph_isIndContained.1 hG 4 (by omega),
     SimpleGraph.isChordal_iff_not_cycleGraph_isIndContained.1 hG 5 (by omega)⟩
  have h31 : (IsTwoK2Free G ∧ ¬ SimpleGraph.IsIndContained (SimpleGraph.cycleGraph 4) G ∧
        ¬ SimpleGraph.IsIndContained (SimpleGraph.cycleGraph 5) G) → IsSplitGraph G := by
    rintro ⟨h2k2, hno4, hno5⟩
    obtain ⟨C, hCmem, hCdeg_max⟩ := Finset.exists_max_image
      (Finset.univ.filter (G.IsNClique G.cliqueNum)) (fun C => ∑ c ∈ C, G.degree c) (by
        obtain ⟨C, hC⟩ := G.exists_isNClique_cliqueNum
        exact ⟨C, Finset.mem_filter.2 ⟨Finset.mem_univ C, hC⟩⟩)
    obtain ⟨hCclq, hCcard⟩ := (Finset.mem_filter.1 hCmem).2
    have hnot_all_adj (v : V) (hvC : v ∉ C) : ∃ a ∈ C, ¬ G.Adj v a := by
      by_contra! hall
      have hclq : G.IsClique ((insert v C : Finset V) : Set V) := by
        rw [Finset.coe_insert, SimpleGraph.isClique_insert]
        exact ⟨hCclq, fun y hy _ => hall y hy⟩
      have hle := hclq.card_le_cliqueNum
      rw [Finset.card_insert_of_notMem hvC, hCcard] at hle
      omega
    have hneC {u v : V} (hu : u ∉ C) (hv : v ∈ C) : u ≠ v := fun h => hu (h ▸ hv)
    have hnot2k2 {u v w z : V} (h1 : u ≠ w) (h2 : u ≠ z) (h3 : v ≠ w) (h4 : v ≠ z)
        (huv : G.Adj u v) (hwz : G.Adj w z)
        (n1 : ¬ G.Adj u w) (n2 : ¬ G.Adj u z) (n3 : ¬ G.Adj v w) (n4 : ¬ G.Adj v z) : False :=
      (h2k2 u v w z h1 h2 h3 h4 huv hwz).elim n1 fun h => h.elim n2 fun h => h.elim n3 n4
    have hclq_er {a u : V} (hu : ∀ v ∈ C, v ≠ a → G.Adj u v) :
        G.IsClique ((insert u (C.erase a) : Finset V) : Set V) := by
      rw [Finset.coe_insert, SimpleGraph.isClique_insert]
      exact ⟨hCclq.subset (Finset.coe_subset.2 (Finset.erase_subset a C)),
        fun v hv _ => hu v (Finset.mem_of_mem_erase hv) (Finset.mem_erase.1 hv).1⟩
    have hstep (x y a b : V) (hxC : x ∉ C) (hyC : y ∉ C) (hxy : G.Adj x y)
        (haC : a ∈ C) (hbC : b ∈ C) (hxa : ¬ G.Adj x a) (hyb : ¬ G.Adj y b)
        (hxb : G.Adj x b) (hya : ¬ G.Adj y a) : False := by
      by_cases hex2 : ∃ a₂ ∈ C, a₂ ≠ a ∧ ¬ G.Adj x a₂
      · obtain ⟨a₂, ha₂C, ha₂a, hxa₂⟩ := hex2
        by_cases hya₂ : G.Adj y a₂
        · exact hno4 <| cycleGraph_emb_four (hneC hxC ha₂C) (hneC hyC hbC)
            hxy hya₂ (hCclq ha₂C hbC fun h => hxa₂ (h ▸ hxb)) hxb.symm hxa₂ hyb
        · exact hnot2k2 (hneC hxC haC) (hneC hxC ha₂C) (hneC hyC haC) (hneC hyC ha₂C)
            hxy (hCclq haC ha₂C ha₂a.symm) hxa hxa₂ hya hya₂
      · push Not at hex2
        have hx_not_er : x ∉ C.erase a := fun h => hxC (Finset.mem_of_mem_erase h)
        have hC'card : (insert x (C.erase a)).card = G.cliqueNum := by finset_card [hCcard]
        have hdeg_le := hCdeg_max _ (Finset.mem_filter.2
          ⟨Finset.mem_univ _, hclq_er hex2, hC'card⟩)
        rw [Finset.sum_insert hx_not_er,
          ← Finset.add_sum_erase C (fun c => G.degree c) haC] at hdeg_le
        obtain ⟨z, haz, hxz⟩ : ∃ z : V, G.Adj a z ∧ ¬ G.Adj x z := by
          by_contra! hsub
          have hss : G.neighborFinset a ⊂ G.neighborFinset x := Finset.ssubset_iff_subset_ne.2
            ⟨fun w hw => (G.mem_neighborFinset x w).2 (hsub w ((G.mem_neighborFinset a w).1 hw)),
             fun heq => hya (((G.mem_neighborFinset a y).1
               (heq.symm ▸ (G.mem_neighborFinset x y).2 hxy)).symm)⟩
          have := Finset.card_lt_card hss
          simp only [SimpleGraph.card_neighborFinset_eq_degree] at this
          omega
        have hzC : z ∉ C := fun hz => if hza : z = a then G.loopless.irrefl a (hza ▸ haz)
          else hxz (hex2 z hz hza)
        obtain ⟨c, hcC, hzc⟩ := hnot_all_adj z hzC
        have hca : c ≠ a := fun h => hzc (h ▸ haz.symm)
        have hac : G.Adj a c := hCclq haC hcC hca.symm
        by_cases hyz : G.Adj y z
        · by_cases hyc : G.Adj y c
          · exact hno4 <| cycleGraph_emb_four (hneC hyC haC) (hneC hzC hcC)
              hyz haz.symm hac hyc.symm hya hzc
          · exact hno5 <| cycleGraph_emb_five hxy hyz haz.symm hac (hex2 c hcC hca).symm
              hxz hxa hya hyc hzc
        · exact hnot2k2 (hneC hxC haC) (fun h => hxa (h ▸ haz).symm) (hneC hyC haC)
            (fun h => hya (h ▸ haz).symm) hxy haz hxa hxz hya hyz
    refine ⟨C, fun _ hx _ hy hne => hCclq hx hy hne, fun x hxC y hyC hxy => ?_⟩
    obtain ⟨a₀, ha₀C, hxa₀⟩ := hnot_all_adj x hxC
    obtain ⟨b₀, hb₀C, hyb₀⟩ := hnot_all_adj y hyC
    obtain ⟨a, haC, b, hbC, hab, hxa, hyb⟩ :
        ∃ a ∈ C, ∃ b ∈ C, a ≠ b ∧ ¬ G.Adj x a ∧ ¬ G.Adj y b := by
      rcases eq_or_ne a₀ b₀ with rfl | hab₀
      · by_cases hex_x : ∃ a ∈ C, a ≠ a₀ ∧ ¬ G.Adj x a
        · obtain ⟨a, haC, haa₀, hxa⟩ := hex_x
          exact ⟨a, haC, a₀, ha₀C, haa₀, hxa, hyb₀⟩
        · by_cases hex_y : ∃ b ∈ C, b ≠ a₀ ∧ ¬ G.Adj y b
          · obtain ⟨b, hbC, hba₀, hyb⟩ := hex_y
            exact ⟨a₀, ha₀C, b, hbC, hba₀.symm, hxa₀, hyb⟩
          · push Not at hex_x hex_y
            have hC₁clq : G.IsClique ((insert x (insert y (C.erase a₀)) : Finset V) : Set V) := by
              rw [Finset.coe_insert, SimpleGraph.isClique_insert]
              exact ⟨hclq_er hex_y, fun v hv _ => (Finset.mem_insert.1 hv).elim (· ▸ hxy) fun hv' =>
                hex_x v (Finset.mem_of_mem_erase hv') (Finset.mem_erase.1 hv').1⟩
            have hle := hC₁clq.card_le_cliqueNum
            finset_card [hxy.ne, hCcard, hle]
      · exact ⟨a₀, ha₀C, b₀, hb₀C, hab₀, hxa₀, hyb₀⟩
    by_cases hxb : G.Adj x b
    · by_cases hya : G.Adj y a
      · exact hno4 <| cycleGraph_emb_four (hneC hxC haC) (hneC hyC hbC)
          hxy hya (hCclq haC hbC hab) hxb.symm hxa hyb
      · exact hstep x y a b hxC hyC hxy haC hbC hxa hyb hxb hya
    · by_cases hya : G.Adj y a
      · exact hstep y x b a hyC hxC hxy.symm hbC haC hyb hxa hya hxb
      · exact hnot2k2 (hneC hxC haC) (hneC hxC hbC) (hneC hyC haC) (hneC hyC hbC)
          hxy (hCclq haC hbC hab) hxa hxb hya hyb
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
  let p : Fin 7 → Fin 7 := fun i =>
    match i with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 1 | 5 => 2 | 6 => 3
  have hlt : ∀ i : Fin 7, i ≠ 0 → p i < i := by decide
  have heq : subdividedClawGraph = SimpleGraph.parentTree p := by
    ext u v
    rw [SimpleGraph.parentTree_adj hlt]
    revert u v
    decide
  rw [heq]
  exact SimpleGraph.parentTree_isTree hlt

private theorem intervalGraph_props {W : Type u} (H : SimpleGraph W) (hH : IsIntervalGraph H) :
    IsChordal H ∧ IsPerfect H ∧ IsComparabilityGraph Hᶜ ∧
    ∀ a b c : W, ¬ IsAsteroidalTriple H a b c := by
  obtain ⟨l, r, hlr, hadj⟩ := hH
  have hchord : IsChordal H := by
    rw [SimpleGraph.isChordal_iff_not_cycleGraph_isIndContained]
    rintro n hn ⟨f⟩
    obtain ⟨i₀, -, hi₀⟩ := Finset.exists_min_image Finset.univ (fun i : Fin n => r (f i))
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    have : NeZero n := ⟨by omega⟩
    let prev : Fin n := i₀ - 1
    let next : Fin n := i₀ + 1
    have hprev_adj : (SimpleGraph.cycleGraph n).Adj i₀ prev :=
      SimpleGraph.cycleGraph_adj'.2 (Or.inl (by simp [prev, Nat.mod_eq_of_lt (by omega : 1 < n)]))
    have hnext_adj : (SimpleGraph.cycleGraph n).Adj i₀ next :=
      SimpleGraph.cycleGraph_adj'.2 (Or.inr (by simp [next, Nat.mod_eq_of_lt (by omega : 1 < n)]))
    have hsub : (next - prev).val = 2 := by
      have h : next - prev = (1 : Fin n) + 1 := by
        dsimp only [prev, next]
        rw [sub_sub_eq_add_sub, add_assoc, add_sub_cancel_left]
      rw [h, Fin.val_add]
      simp [Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_eq_of_lt (by omega : 2 < n)]
    have hpn_ne : prev ≠ next := fun h => by
      rw [h, sub_self, Fin.val_zero] at hsub
      omega
    have hpn_not : ¬ (SimpleGraph.cycleGraph n).Adj prev next := fun h => by
      rw [SimpleGraph.cycleGraph_adj', ← neg_sub next prev] at h
      rcases h with h | h
      · rw [Fin.val_neg', hsub, Nat.mod_eq_of_lt (by omega)] at h
        omega
      · omega
    have hp_int := (hadj _ _ (f.map_adj_iff.2 hprev_adj).ne).1 (f.map_adj_iff.2 hprev_adj)
    have hn_int := (hadj _ _ (f.map_adj_iff.2 hnext_adj).ne).1 (f.map_adj_iff.2 hnext_adj)
    have hpr := hi₀ prev (Finset.mem_univ _)
    have hnr := hi₀ next (Finset.mem_univ _)
    exact hpn_not <| f.map_adj_iff.1 <| (hadj _ _ (f.injective.ne hpn_ne)).2 (by grind)
  have hdisj (u v : W) (huv : u ≠ v) (hnadj : ¬ H.Adj u v) : r u < l v ∨ r v < l u := by
    rw [hadj u v huv] at hnadj
    grind [hlr u, hlr v]
  have hsep_compl (u v : W) (h : r u < l v) : u ≠ v ∧ ¬ H.Adj u v :=
    ⟨fun e => by grind [hlr u], fun hA => by
      have := (hadj u v hA.ne).1 hA
      grind [hlr u, hlr v]⟩
  have hcomp : IsComparabilityGraph Hᶜ := by
    refine ⟨{ le := fun u v => u = v ∨ r u < l v
              lt := fun u v => r u < l v
              le_refl := fun _ => Or.inl rfl
              le_trans := fun _ y _ _ _ => by grind [hlr y]
              lt_iff_le_not_ge := fun a b => by grind [hlr a, hlr b]
              le_antisymm := fun a b _ _ => by grind [hlr a, hlr b] }, ?_⟩
    ext u v
    simp only [SimpleGraph.compl_adj, SimpleGraph.comparabilityGraph_adj]
    exact ⟨fun ⟨huv, hnadj⟩ => hdisj u v huv hnadj, fun h => h.elim (hsep_compl u v) fun h =>
      ⟨(hsep_compl v u h).1.symm, fun hA => (hsep_compl v u h).2 hA.symm⟩⟩
  have hnoAT : ∀ a b c : W, ¬ IsAsteroidalTriple H a b c := by
    have hno_cross : ∀ (m : W) {u v : W} (p : H.Walk u v),
        (∀ w ∈ p.support, w ≠ m ∧ ¬ H.Adj w m) → r u < l m → r m < l v → False := by
      intro m u v p
      induction p with
      | @nil u₀ =>
        intro _ _ _
        grind [hlr u₀, hlr m]
      | @cons u x v hux q ih =>
        intro hp h1 h2
        by_cases hx : r x < l m
        · exact ih (fun w hw => hp w (List.mem_cons_of_mem _ hw)) hx h2
        · have hx_av := hp x (List.mem_cons_of_mem _ q.start_mem_support)
          have hux_int := (hadj u x hux.ne).1 hux
          exact hx_av.2 <| (hadj x m hx_av.1).2 (by grind [hlr m, hlr x])
    have hno_cross_rev (m : W) {u v : W} (p : H.Walk u v)
        (hp : ∀ w ∈ p.support, w ≠ m ∧ ¬ H.Adj w m) : r v < l m → r m < l u → False :=
      hno_cross m p.reverse fun w hw =>
        hp w (by simpa only [SimpleGraph.Walk.support_reverse, List.mem_reverse] using hw)
    intro a b c ⟨hab, hac, hbc, hnab, hnac, hnbc, ⟨pab, hpab⟩, ⟨pac, hpac⟩, ⟨pbc, hpbc⟩⟩
    rcases hdisj a b hab hnab with h_ab | h_ba <;>
      rcases hdisj a c hac hnac with h_ac | h_ca <;>
      rcases hdisj b c hbc hnbc with h_bc | h_cb
    · exact hno_cross b pac hpac h_ab h_bc
    · exact hno_cross c pab hpab h_ac h_cb
    · grind [hlr a, hlr b, hlr c]
    · exact hno_cross_rev a pbc hpbc h_ca h_ab
    · exact hno_cross a pbc hpbc h_ba h_ac
    · grind [hlr a, hlr b, hlr c]
    · exact hno_cross_rev c pab hpab h_bc h_ca
    · exact hno_cross_rev b pac hpac h_cb h_ba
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
  have htree := subdividedClawGraph_isTree
  have hclaw_chord : IsChordal subdividedClawGraph := fun _ p hp _ _ => htree.isAcyclic p hp
  have hwalk4 (a u v b c : Fin 7) (h1 : subdividedClawGraph.Adj a u)
      (h2 : subdividedClawGraph.Adj u 0) (h3 : subdividedClawGraph.Adj 0 v)
      (h4 : subdividedClawGraph.Adj v b)
      (hav : ∀ w ∈ ([a, u, 0, v, b] : List (Fin 7)), w ≠ c ∧ ¬ subdividedClawGraph.Adj w c) :
      ∃ p : subdividedClawGraph.Walk a b,
        ∀ w ∈ p.support, w ≠ c ∧ ¬ subdividedClawGraph.Adj w c :=
    ⟨.cons h1 (.cons h2 (.cons h3 (.cons h4 .nil))), fun w hw => hav w
      (by simpa only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil] using hw)⟩
  have hclaw_AT : IsAsteroidalTriple subdividedClawGraph 4 5 6 :=
    ⟨by decide, by decide, by decide, by decide, by decide, by decide,
      hwalk4 4 1 2 5 6 (by decide) (by decide) (by decide) (by decide) (by decide),
      hwalk4 4 1 3 6 5 (by decide) (by decide) (by decide) (by decide) (by decide),
      hwalk4 5 2 3 6 4 (by decide) (by decide) (by decide) (by decide) (by decide)⟩
  exact ⟨intervalGraph_props G, htree, hclaw_chord,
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
  have hadj_iff (u v : Fin n) : Cn.Adj u v ↔
      u.val + 1 = v.val ∨ v.val + 1 = u.val ∨ (u.val = 0 ∧ v.val + 1 = n) ∨
        (v.val = 0 ∧ u.val + 1 = n) := SimpleGraph.cycleGraph_adj_iff_val (by omega)
  have hω : Cn.cliqueNum = 2 := le_antisymm
    (by
      obtain ⟨C, hC⟩ := Cn.exists_isNClique_cliqueNum
      rw [← hC.card_eq]
      by_contra hgt
      obtain ⟨x, hxC, y, hyC, z, hzC, hxy, hxz, hyz⟩ := Finset.two_lt_card.1 (by omega : 2 < C.card)
      have h1 := (hadj_iff x y).1 (hC.isClique hxC hyC hxy)
      have h2 := (hadj_iff x z).1 (hC.isClique hxC hzC hxz)
      have h3 := (hadj_iff y z).1 (hC.isClique hyC hzC hyz)
      grind)
    (by
      have h01 : Cn.Adj ⟨0, by omega⟩ ⟨1, by omega⟩ := (hadj_iff _ _).2 (Or.inl rfl)
      have hclq : Cn.IsClique (({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin n)) : Set (Fin n)) :=
        by simpa only [Finset.coe_pair, SimpleGraph.isClique_pair] using fun _ => h01
      simpa only [Finset.card_pair h01.ne] using hclq.card_le_cliqueNum)
  have hα : Cn.indepNum = k := le_antisymm
    (by
      obtain ⟨I, hI⟩ := Cn.exists_isNIndepSet_indepNum
      rw [← hI.card_eq]
      have hdisj : Disjoint I (I.image (· + (1 : Fin n))) :=
        Finset.disjoint_left.2 fun _ hvI hvIm => by
          obtain ⟨u, huI, rfl⟩ := Finset.mem_image.1 hvIm
          have hadj_uv : Cn.Adj u (u + 1) := SimpleGraph.cycleGraph_adj'.2
            (Or.inr (by simp [Nat.mod_eq_of_lt (by omega : 1 < n)]))
          exact hI.isIndepSet huI hvI hadj_uv.ne hadj_uv
      finset_card [hdisj, add_left_injective (1 : Fin n)])
    (by
      let f : Fin k → Fin n := fun j => ⟨2 * j.val, by omega⟩
      have hf : Function.Injective f := fun a b h => Fin.ext (by
        have := congrArg Fin.val h
        dsimp only [f] at this
        omega)
      have hind : Cn.IsIndepSet ((Finset.univ.image f : Finset (Fin n)) : Set (Fin n)) := by
        intro _ hu _ hv _ hadj
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 hu
        obtain ⟨b, _, rfl⟩ := Finset.mem_image.1 hv
        rw [hadj_iff] at hadj
        grind
      have hle := hind.card_le_indepNum
      finset_card [hf, hle])
  have hχ : Cn.chromaticNumber = 3 :=
    SimpleGraph.chromaticNumber_cycleGraph_of_odd n (by omega) ⟨k, rfl⟩
  have hnot_perf : ¬ IsPerfect Cn := fun h => by
    have h1 := h.chromaticNumber_eq_cliqueNum
    rw [hχ, hω] at h1
    exact absurd (Nat.cast_injective (show ((3 : ℕ) : ℕ∞) = (2 : ℕ) from h1)) (by decide)
  have hωc : Cnᶜ.cliqueNum = k := (SimpleGraph.cliqueNum_compl (G := Cn)).trans hα
  have hαc : Cnᶜ.indepNum = 2 := (SimpleGraph.indepNum_compl (G := Cn)).trans hω
  have hχc : Cnᶜ.chromaticNumber = (k + 1 : ℕ) := le_antisymm
    (SimpleGraph.chromaticNumber_le_iff_colorable.2 ⟨SimpleGraph.Coloring.mk (fun x =>
      if x.val = 0 then ⟨k, Nat.lt_succ_self k⟩
      else ⟨(x.val - 1) / 2, by omega⟩) fun {x y} hadj heq => by
        have hxv := congrArg Fin.val heq
        have hne : x.val ≠ y.val := Fin.val_ne_of_ne hadj.1
        by_cases hx0 : x.val = 0 <;> by_cases hy0 : y.val = 0 <;>
          simp only [hx0, hy0, ↓reduceIte] at hxv
        · exact hne (hx0.trans hy0.symm)
        · omega
        · omega
        · exact hadj.2 ((hadj_iff x y).2 (by grind))⟩)
    (SimpleGraph.le_chromaticNumber_iff_colorable.2 fun m hc => by
      have hcard := card_le_indepNum_mul_of_colorable hc
      rw [Fintype.card_fin, hαc] at hcard
      omega)
  have hnot_perfc : ¬ IsPerfect Cnᶜ := fun h => by
    have h1 := h.chromaticNumber_eq_cliqueNum
    rw [hχc, hωc] at h1
    have : k + 1 = k := Nat.cast_injective h1
    omega
  exact ⟨hω, hα, hχ, hnot_perf, hωc, hαc, hχc, hnot_perfc,
    (bipartite_and_cobipartite_isPerfect (SimpleGraph.IsBipartite.cycleGraph_of_even ⟨2, rfl⟩)).1,
    fun h => SimpleGraph.isChordal_iff_not_cycleGraph_isIndContained.1 h 4 le_rfl
      ⟨SimpleGraph.Embedding.refl⟩⟩

end Cslib.Combinatorics.ChordalAndPerfectGraphs
