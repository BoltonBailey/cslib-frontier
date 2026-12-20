/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.MinimumSpanningTree
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Card
import CslibFrontier.Algorithms.Lean.SteinerTree.Graph
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Lattice
import Mathlib.Tactic.Linarith

/-!
# Metric completion, Prim ordering, and Steiner 2-approximation over `ℝ`

Internal graph-metric and Prim-ordering lemmas supporting the nonoblivious `PoA ≤ 2` theorem
(`Cslib.GameTheory.exists_nonoblivious_costSharing_poa_le_two`) in
`CslibFrontier.GameTheory.Congestion.GeneralCostSharing`:

* Shortest-path metric completion `graphDist` on a finite simple graph with nonnegative edge costs
  (`shortestPath`, `graphDist`).
* Greedy Prim ordering (`prefixTerminals`, `exists_primOrder`) and its MST optimality bound
  (`primSum_le_mst`) via `SimpleGraph.IsMST.exists_sup_edge_of_isMOE`.
* Euler-circuit doubling and shortcutting (`exists_spanningTree_le_two_mul_steiner`), bounding the
  metric-completion MST by twice the cost of any connecting Steiner subgraph.

## References

* [TardosWexler2007], Section 19.3.5, Theorem 19.15 (p. 501).
-/

public section

namespace Cslib.GameTheory

open Finset SimpleGraph Cslib.Algorithms.Lean.Euler
open Cslib.ForMathlib.List (consecutivePairs_cons_cons)

section SingleSinkSteiner

variable {V : Type*}

/-- Total weight of a walk `p` in `G` under edge costs `edgeCost : Sym2 V → ℝ`. -/
private def walkCost {G : SimpleGraph V} (edgeCost : Sym2 V → ℝ) {u v : V} (p : G.Walk u v) :
    ℝ :=
  (p.edges.map edgeCost).sum

private theorem walkCost_nonneg {G : SimpleGraph V} {edgeCost : Sym2 V → ℝ}
    (hc : ∀ e, 0 ≤ edgeCost e) {u v : V} (p : G.Walk u v) :
    0 ≤ walkCost edgeCost p :=
  List.sum_nonneg fun _ hx => (List.mem_map.mp hx).elim fun _ h => h.2 ▸ hc _

private theorem walkCost_append {G : SimpleGraph V} (edgeCost : Sym2 V → ℝ) {u v w : V}
    (p : G.Walk u v) (q : G.Walk v w) :
    walkCost edgeCost (p.append q) = walkCost edgeCost p + walkCost edgeCost q := by
  simp only [walkCost, Walk.edges_append, List.map_append, List.sum_append]

private theorem walkCost_reverse {G : SimpleGraph V} (edgeCost : Sym2 V → ℝ) {u v : V}
    (p : G.Walk u v) :
    walkCost edgeCost p.reverse = walkCost edgeCost p := by
  simp only [walkCost, Walk.edges_reverse, List.map_reverse, List.sum_reverse]

private theorem walkCost_toPath_le [DecidableEq V] {G : SimpleGraph V} {edgeCost : Sym2 V → ℝ}
    (hc : ∀ e, 0 ≤ edgeCost e) {u v : V} (p : G.Walk u v) :
    walkCost edgeCost p.toPath.val ≤ walkCost edgeCost p :=
  List.Sublist.sum_le_sum (p.edges_bypass_sublist_edges.map edgeCost) fun _ hx => by
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hx
    exact hc e

theorem finite_simpleGraph_path [Finite V] (G : SimpleGraph V) (u v : V) :
    Finite (G.Path u v) :=
  have := Fintype.ofFinite V
  Finite.of_injective
    (fun p : G.Path u v => (⟨p.val.support, p.property.support_nodup⟩ : {l : List V // l.Nodup}))
    fun _ _ h => Subtype.ext (Walk.support_injective
      (congrArg (Subtype.val : {l : List V // l.Nodup} → List V) h))

/-- A minimum-cost simple path between reachable vertices `u` and `v` in `G`. -/
noncomputable def shortestPath [Finite V] (G : SimpleGraph V) (edgeCost : Sym2 V → ℝ)
    {u v : V} (hr : G.Reachable u v) : G.Path u v :=
  haveI : Finite (G.Path u v) := finite_simpleGraph_path G u v
  haveI : Nonempty (G.Path u v) :=
    let ⟨p, hp⟩ := hr.exists_isPath
    ⟨⟨p, hp⟩⟩
  (Finite.exists_min fun p : G.Path u v => walkCost edgeCost p.val).choose

private theorem walkCost_shortestPath_le [Finite V] (G : SimpleGraph V) {edgeCost : Sym2 V → ℝ}
    (hc : ∀ e, 0 ≤ edgeCost e) {u v : V} (hr : G.Reachable u v) (w : G.Walk u v) :
    walkCost edgeCost (shortestPath G edgeCost hr).val ≤ walkCost edgeCost w := by
  classical
  have := finite_simpleGraph_path G u v
  have : Nonempty (G.Path u v) := ⟨⟨_, hr.exists_isPath.choose_spec⟩⟩
  exact ((Finite.exists_min fun p : G.Path u v => walkCost edgeCost p.val).choose_spec
    w.toPath).trans (walkCost_toPath_le hc w)

/-- Shortest-path metric completion distance `δ(u, v)` in `(G, edgeCost)` (`0` when unreachable). -/
noncomputable def graphDist [Finite V] (G : SimpleGraph V) (edgeCost : Sym2 V → ℝ)
    (u v : V) : ℝ :=
  open scoped Classical in
  if hr : G.Reachable u v then walkCost edgeCost (shortestPath G edgeCost hr).val else 0

theorem graphDist_of_reachable [Finite V] (G : SimpleGraph V) (edgeCost : Sym2 V → ℝ)
    {u v : V} (hr : G.Reachable u v) :
    graphDist G edgeCost u v = ((shortestPath G edgeCost hr).val.edges.map edgeCost).sum := by
  unfold graphDist walkCost
  rw [dite_eq_left hr]

private theorem graphDist_nonneg [Finite V] {G : SimpleGraph V} {edgeCost : Sym2 V → ℝ}
    (hc : ∀ e, 0 ≤ edgeCost e) (u v : V) : 0 ≤ graphDist G edgeCost u v := by
  unfold graphDist
  split_ifs with hr
  · exact walkCost_nonneg hc _
  · exact le_rfl

private theorem graphDist_self [Finite V] {G : SimpleGraph V} {edgeCost : Sym2 V → ℝ}
    (hc : ∀ e, 0 ≤ edgeCost e) (u : V) : graphDist G edgeCost u u = 0 := by
  unfold graphDist
  rw [dite_eq_left Reachable.rfl]
  exact le_antisymm (walkCost_shortestPath_le G hc Reachable.rfl Walk.nil) (walkCost_nonneg hc _)

theorem graphDist_symm [Finite V] {G : SimpleGraph V} {edgeCost : Sym2 V → ℝ}
    (hc : ∀ e, 0 ≤ edgeCost e) (u v : V) :
    graphDist G edgeCost u v = graphDist G edgeCost v u := by
  unfold graphDist
  by_cases hr : G.Reachable u v
  · rw [dite_eq_left hr, dite_eq_left hr.symm]
    exact le_antisymm
      ((walkCost_shortestPath_le G hc hr (shortestPath G edgeCost hr.symm).val.reverse).trans_eq
        (walkCost_reverse edgeCost _))
      ((walkCost_shortestPath_le G hc hr.symm (shortestPath G edgeCost hr).val.reverse).trans_eq
        (walkCost_reverse edgeCost _))
  · rw [dite_eq_right hr, dite_eq_right (mt Reachable.symm hr)]

private theorem graphDist_triangle [Finite V] {G : SimpleGraph V} {edgeCost : Sym2 V → ℝ}
    (hc : ∀ e, 0 ≤ edgeCost e) {u v w : V} (huv : G.Reachable u v) (hvw : G.Reachable v w) :
    graphDist G edgeCost u w ≤ graphDist G edgeCost u v + graphDist G edgeCost v w := by
  have huw : G.Reachable u w := huv.trans hvw
  unfold graphDist
  rw [dite_eq_left huw, dite_eq_left huv, dite_eq_left hvw, ← walkCost_append]
  exact walkCost_shortestPath_le G hc huw _

private theorem graphDist_le_edgeCost [Finite V] {G : SimpleGraph V} {edgeCost : Sym2 V → ℝ}
    (hc : ∀ e, 0 ≤ edgeCost e) {u v : V} (hadj : G.Adj u v) :
    graphDist G edgeCost u v ≤ edgeCost s(u, v) := by
  unfold graphDist
  rw [dite_eq_left hadj.reachable]
  have h := walkCost_shortestPath_le G hc hadj.reachable (Walk.cons hadj Walk.nil)
  simpa only [walkCost, Walk.edges_cons, Walk.edges_nil, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero] using h

/-- Shortcutting a list of vertices in the same connected component does not increase the sum of
consecutive `graphDist` weights. -/
private theorem sum_consecutivePairs_le_of_sublist [Finite V] {G : SimpleGraph V}
    {edgeCost : Sym2 V → ℝ} (hc : ∀ e, 0 ≤ edgeCost e) (sink : V) {l₁ l₂ : List V}
    (hsub : l₁.Sublist l₂) (hreach : ∀ v ∈ l₂, G.Reachable v sink) :
    (l₁.consecutivePairs.map fun e => graphDist G edgeCost e.1 e.2).sum ≤
      (l₂.consecutivePairs.map fun e => graphDist G edgeCost e.1 e.2).sum := by
  have haux : ∀ {a : V} {m₁ m₂ : List V}, m₁.Sublist m₂ →
      G.Reachable a sink → (∀ v ∈ m₂, G.Reachable v sink) →
      ((a :: m₁).consecutivePairs.map fun e => graphDist G edgeCost e.1 e.2).sum ≤
        ((a :: m₂).consecutivePairs.map fun e => graphDist G edgeCost e.1 e.2).sum := by
    intro a m₁ m₂ h
    induction h generalizing a with
    | slnil => exact fun _ _ => le_rfl
    | @cons m₁ m₂ x _ ih =>
      intro ha hm
      refine (ih ha fun v hv => hm v (List.mem_cons_of_mem x hv)).trans ?_
      cases m₂ with
      | nil => simpa using graphDist_nonneg hc a x
      | cons y _ =>
        simp only [consecutivePairs_cons_cons, List.map_cons, List.sum_cons]
        have hx := hm x List.mem_cons_self
        have hy := hm y (List.mem_cons_of_mem x List.mem_cons_self)
        linarith [graphDist_triangle hc (ha.trans hx.symm) (hx.trans hy.symm)]
    | @cons_cons m₁ m₂ x _ ih =>
      intro ha hm
      simp only [consecutivePairs_cons_cons, List.map_cons, List.sum_cons]
      linarith [ih (hm x List.mem_cons_self) fun v hv => hm v (List.mem_cons_of_mem x hv)]
  induction hsub with
  | slnil => exact le_rfl
  | @cons l₁ l₂ x _ ih =>
    refine (ih fun v hv => hreach v (List.mem_cons_of_mem x hv)).trans ?_
    cases l₂ with
    | nil => exact le_rfl
    | cons y _ =>
      simp only [consecutivePairs_cons_cons, List.map_cons, List.sum_cons]
      linarith [graphDist_nonneg (G := G) hc x y]
  | @cons_cons l₁ l₂ x h _ =>
    exact haux h (hreach x List.mem_cons_self) fun v hv => hreach v (List.mem_cons_of_mem x hv)

/-- Terminals already connected before index `j` under prefix map `f : Fin m → ι`:
the sink together with `{source (f r) | r < j}`. -/
@[expose] def prefixTerminals {ι : Type*} [DecidableEq V] {m : ℕ}
    (source : ι → V) (sink : V) (f : Fin m → ι) (j : Fin m) : Finset V :=
  insert sink ((Finset.univ.filter fun r : Fin m => r < j).image (source ∘ f))

private theorem prefixTerminals_snoc_last {ι : Type*} [DecidableEq V] {m : ℕ}
    (source : ι → V) (sink : V) (f : Fin m → ι) (i_next : ι) :
    prefixTerminals source sink (Fin.snoc f i_next) (Fin.last m) =
      insert sink (Finset.univ.image (source ∘ f)) := by
  ext x
  simp only [prefixTerminals, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and, Function.comp_apply, Fin.exists_fin_succ', lt_self_iff_false,
    false_and, or_false, Fin.castSucc_lt_last, Fin.snoc_castSucc]

private theorem prefixTerminals_snoc_castSucc {ι : Type*} [DecidableEq V] {m : ℕ}
    (source : ι → V) (sink : V) (f : Fin m → ι) (i_next : ι) (j₀ : Fin m) :
    prefixTerminals source sink (Fin.snoc f i_next) j₀.castSucc =
      prefixTerminals source sink f j₀ := by
  ext x
  simp only [prefixTerminals, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and, Function.comp_apply, Fin.exists_fin_succ',
    Fin.castSucc_lt_castSucc_iff, Fin.snoc_castSucc, not_lt.mpr (Fin.le_last j₀.castSucc),
    false_and, or_false]

/-- Existence of a Prim-ordered bijection `order : Fin (Fintype.card ι) ≃ ι` and parent map
`parent : Fin (Fintype.card ι) → V` such that at each step `j`, `(order j, parent j)` minimizes
`graphDist (source i) v` over all unplaced players `i = order j'` (`j ≤ j'`) and all already
connected terminals `v ∈ prefixTerminals source sink order j`. -/
theorem exists_primOrder {ι : Type*} [Finite V] [DecidableEq V] [Fintype ι]
    (G : SimpleGraph V) (edgeCost : Sym2 V → ℝ) (source : ι → V) (sink : V) :
    ∃ (order : Fin (Fintype.card ι) ≃ ι) (parent : Fin (Fintype.card ι) → V),
      ∀ j : Fin (Fintype.card ι),
        parent j ∈ prefixTerminals source sink order j ∧
        ∀ j' : Fin (Fintype.card ι), j ≤ j' → ∀ v ∈ prefixTerminals source sink order j,
          graphDist G edgeCost (source (order j)) (parent j) ≤
            graphDist G edgeCost (source (order j')) v := by
  classical
  have hprefix : ∀ m : ℕ, m ≤ Fintype.card ι →
      ∃ (f : Fin m ↪ ι) (par : Fin m → V),
        ∀ j : Fin m,
          par j ∈ prefixTerminals source sink f j ∧
          ∀ i : ι, (∀ r : Fin m, r < j → f r ≠ i) → ∀ v ∈ prefixTerminals source sink f j,
            graphDist G edgeCost (source (f j)) (par j) ≤ graphDist G edgeCost (source i) v := by
    intro m
    induction m with
    | zero => exact fun _ => ⟨⟨Fin.elim0, fun a => a.elim0⟩, Fin.elim0, fun j => j.elim0⟩
    | succ m ih =>
      intro hm
      obtain ⟨f, par, hspec⟩ := ih (by omega)
      let rem : Finset ι := Finset.univ \ Finset.univ.image f
      have hrem_ne : rem.Nonempty := by
        rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ _),
          Finset.card_image_of_injective _ f.injective, Finset.card_univ, Finset.card_univ,
          Fintype.card_fin]
        omega
      let Vm : Finset V := insert sink (Finset.univ.image (source ∘ f))
      obtain ⟨⟨i_next, v_next⟩, hmem_prod, hmin_prod⟩ :=
        (rem ×ˢ Vm).exists_min_image (fun p : ι × V => graphDist G edgeCost (source p.1) p.2)
          (hrem_ne.product ⟨sink, Finset.mem_insert_self _ _⟩)
      obtain ⟨hi_rem, hv_Vm⟩ := Finset.mem_product.mp hmem_prod
      let f' : Fin (m + 1) ↪ ι :=
        ⟨Fin.snoc f i_next, Fin.snoc_injective_of_injective f.injective fun ⟨r, hr⟩ =>
          (Finset.mem_sdiff.mp hi_rem).2 (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, hr⟩)⟩
      refine ⟨f', Fin.snoc par v_next, fun j => ?_⟩
      cases j using Fin.lastCases with
      | last =>
        simp only [f', Function.Embedding.coeFn_mk]
        rw [prefixTerminals_snoc_last]
        refine ⟨by simpa [Vm] using hv_Vm, fun i hi v hv => ?_⟩
        have hi_rem' : i ∈ rem := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, fun h => by
          obtain ⟨r, _, hr⟩ := Finset.mem_image.mp h
          exact hi r.castSucc (Fin.castSucc_lt_last r) (by simpa using hr)⟩
        simpa using hmin_prod (i, v) (Finset.mem_product.mpr ⟨hi_rem', hv⟩)
      | cast j₀ =>
        obtain ⟨hpar_mem, hle⟩ := hspec j₀
        simp only [f', Function.Embedding.coeFn_mk]
        rw [prefixTerminals_snoc_castSucc]
        refine ⟨by simpa using hpar_mem, fun i hi v hv => ?_⟩
        simpa using hle i
          (fun r hr => by simpa using hi r.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hr)) v hv
  obtain ⟨f, par, hspec⟩ := hprefix (Fintype.card ι) le_rfl
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨f.injective, Fintype.card_fin _⟩
  exact ⟨Equiv.ofBijective f hbij, par, fun j => ⟨(hspec j).1, fun j' hj' v hv =>
    (hspec j).2 (f j') (fun r hr => f.injective.ne (lt_of_lt_of_le hr hj').ne) v hv⟩⟩

private theorem edgeWeightSum_sup_edge {α : Type*} [Finite α]
    (H : SimpleGraph α) (w : Sym2 α → ℝ) {p x : α} (hne : p ≠ x) (hnot : s(p, x) ∉ H.edgeSet) :
    edgeWeightSum (H ⊔ SimpleGraph.edge p x) w = edgeWeightSum H w + w s(p, x) := by
  have := Fintype.ofFinite α
  classical
  have hedge : (H ⊔ SimpleGraph.edge p x).edgeFinset = insert s(p, x) H.edgeFinset := by
    ext e
    have hnd : e = s(p, x) → e ∉ Sym2.diagSet := fun h => by simpa [h] using hne
    simp only [mem_edgeFinset, edgeSet_sup, edgeSet_edge, Set.mem_union, Set.mem_sdiff,
      Set.mem_singleton_iff, Finset.mem_insert]
    tauto
  rw [edgeWeightSum_eq_sum_edgeFinset, edgeWeightSum_eq_sum_edgeFinset, hedge,
    Finset.sum_insert (mem_edgeFinset.not.mpr hnot), add_comm]

/-- Prim's greedy sum `∑ j, graphDist (source (order j)) (parent j)` is at most the weight of any
spanning tree on the terminal set `U = {sink} ∪ {source i}`. -/
theorem primSum_le_mst {ι : Type*} [Finite V] [DecidableEq V] [Fintype ι]
    (G : SimpleGraph V) {edgeCost : Sym2 V → ℝ} (hc : ∀ e, 0 ≤ edgeCost e)
    (source : ι → V) (sink : V) (order : Fin (Fintype.card ι) ≃ ι)
    (parent : Fin (Fintype.card ι) → V)
    (hprim : ∀ j : Fin (Fintype.card ι),
      parent j ∈ prefixTerminals source sink order j ∧
      ∀ j' : Fin (Fintype.card ι), j ≤ j' → ∀ v ∈ prefixTerminals source sink order j,
        graphDist G edgeCost (source (order j)) (parent j) ≤
          graphDist G edgeCost (source (order j')) v) :
    let U : Finset V := insert sink (Finset.univ.image source)
    let wU : Sym2 ↥U → ℝ := Sym2.lift ⟨fun a b => graphDist G edgeCost a.val b.val,
      fun a b => graphDist_symm hc a.val b.val⟩
    ∀ T : SimpleGraph ↥U, IsSpanningTree (⊤ : SimpleGraph ↥U) T →
      (∑ j : Fin (Fintype.card ι), graphDist G edgeCost (source (order j)) (parent j)) ≤
        edgeWeightSum T wU := by
  classical
  intro U wU T hT
  have : Nonempty ↥U := ⟨⟨sink, Finset.mem_insert_self _ _⟩⟩
  let Sm (m : ℕ) : Finset ↥U := Finset.univ.filter fun u : ↥U =>
    u.val = sink ∨ ∃ r : Fin (Fintype.card ι), r.val < m ∧ source (order r) = u.val
  have hind : ∀ (m : ℕ) (hm : m ≤ Fintype.card ι),
      ∃ (H T_mst : SimpleGraph ↥U),
        IsMST (⊤ : SimpleGraph ↥U) wU T_mst ∧ H ≤ T_mst ∧
        (∀ ⦃x y : ↥U⦄, H.Adj x y → x ∈ Sm m ∧ y ∈ Sm m) ∧
        edgeWeightSum H wU =
          ∑ r : Fin m, graphDist G edgeCost (source (order ⟨r.val, by omega⟩))
            (parent ⟨r.val, by omega⟩) := by
    intro m
    induction m with
    | zero =>
      intro _
      obtain ⟨T₀, hT₀⟩ := exists_isMST (connected_top : (⊤ : SimpleGraph ↥U).Connected) wU
      exact ⟨⊥, T₀, hT₀, bot_le, fun _ _ h => h.elim, by simp [edgeWeightSum_eq_sum_edgeFinset]⟩
    | succ m ih =>
      intro hm
      obtain ⟨H, T_mst, hMST, hHT, hHSm, hHsum⟩ := ih (by omega)
      let jm : Fin (Fintype.card ι) := ⟨m, hm⟩
      have hSm_sub : Sm m ⊆ Sm (m + 1) := fun _ hu => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp hu).2.imp_right fun ⟨r, hr, h⟩ => ⟨r, Nat.lt_succ_of_lt hr, h⟩⟩
      have hVm_iff (u : ↥U) : u ∈ Sm m ↔ u.val ∈ prefixTerminals source sink order jm := by
        simp only [Sm, prefixTerminals, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_image, Function.comp_apply, Fin.lt_def, jm]
      obtain ⟨hpar_mem, hpar_min⟩ := hprim jm
      let xU : ↥U := ⟨source (order jm),
        Finset.mem_insert_of_mem (Finset.mem_image_of_mem source (Finset.mem_univ _))⟩
      let pU : ↥U := ⟨parent jm, Finset.insert_subset_insert sink
        (Finset.image_subset_iff.mpr fun _ _ => Finset.mem_image_of_mem source (Finset.mem_univ _))
        hpar_mem⟩
      by_cases hxSm : xU ∈ Sm m
      · refine ⟨H, T_mst, hMST, hHT,
          fun _ _ hab => ⟨hSm_sub (hHSm hab).1, hSm_sub (hHSm hab).2⟩, ?_⟩
        have hd0 : graphDist G edgeCost (source (order jm)) (parent jm) = 0 :=
          le_antisymm ((hpar_min jm le_rfl xU.val ((hVm_iff xU).mp hxSm)).trans_eq
            (graphDist_self hc _)) (graphDist_nonneg hc _ _)
        rw [Fin.sum_univ_castSucc, hHsum]
        simpa [jm] using hd0
      · have hpSm : pU ∈ Sm m := (hVm_iff pU).mpr hpar_mem
        have hpx_ne : pU ≠ xU := fun h => hxSm (h ▸ hpSm)
        have hmoe : IsMOE (⊤ : SimpleGraph ↥U) wU (Sm m) s(pU, xU) := by
          refine ⟨isOutgoingEdge_mk.mpr ⟨hpx_ne, Or.inl ⟨hpSm, hxSm⟩⟩, ?_⟩
          rintro _ ⟨_, a, haS, b, hbS, rfl⟩
          obtain ⟨i', _, hi'⟩ := Finset.mem_image.mp ((Finset.mem_insert.mp b.property).resolve_left
            fun h => hbS (Finset.mem_filter.mpr ⟨Finset.mem_univ b, Or.inl h⟩))
          have hjm_le : jm ≤ order.symm i' := le_of_not_gt fun hlt =>
            hbS (Finset.mem_filter.mpr ⟨Finset.mem_univ b,
              Or.inr ⟨order.symm i', hlt, by simpa using hi'⟩⟩)
          simpa only [wU, Sym2.lift_mk, pU, xU, hi', Equiv.apply_symm_apply,
            graphDist_symm hc a.val b.val, graphDist_symm hc (parent jm)] using
              hpar_min (order.symm i') hjm_le a.val ((hVm_iff a).mp haS)
        obtain ⟨T_mst', hMST', hH'_le⟩ := hMST.exists_sup_edge_of_isMOE hHT hHSm hmoe
        have hxSm' : xU ∈ Sm (m + 1) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ xU, Or.inr ⟨jm, Nat.lt_succ_self m, rfl⟩⟩
        refine ⟨H ⊔ SimpleGraph.edge pU xU, T_mst', hMST', hH'_le, fun a b hab => ?_, ?_⟩
        · rcases (sup_adj _ _ _ _).mp hab with hH | hedge
          · exact ⟨hSm_sub (hHSm hH).1, hSm_sub (hHSm hH).2⟩
          · rcases ((edge_adj pU xU a b).mp hedge).1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨hSm_sub hpSm, hxSm'⟩
            · exact ⟨hxSm', hSm_sub hpSm⟩
        · rw [edgeWeightSum_sup_edge H wU hpx_ne
              fun hmem => hxSm (hHSm (H.mem_edgeSet.mp hmem)).2,
            hHsum, Fin.sum_univ_castSucc]
          simp only [wU, Sym2.lift_mk, pU, xU, graphDist_symm hc (parent jm), Fin.val_castSucc,
            Fin.val_last, jm]
  obtain ⟨H, T_mst, hMST, hHT, _, hHsum⟩ := hind (Fintype.card ι) le_rfl
  refine hHsum.symm.trans_le (le_trans ?_ (hMST.2 T hT))
  rw [edgeWeightSum_eq_sum_edgeFinset, edgeWeightSum_eq_sum_edgeFinset]
  exact Finset.sum_le_sum_of_subset_of_nonneg (edgeFinset_mono hHT) fun e _ _ =>
    Sym2.ind (fun a b => graphDist_nonneg hc a.val b.val) e

/-- Consecutive-pair sum along a list `L` equals the `Fin (L.length - 1)` indexed sum. -/
private theorem sum_map_consecutivePairs_eq_fin_sum {α : Type*} (f : α × α → ℝ) :
    ∀ (L : List α), (L.consecutivePairs.map f).sum =
      ∑ k : Fin (L.length - 1), f (L[k.val]'(by omega), L[k.val + 1]'(by omega))
  | [] => by simp
  | [a] => by simp
  | a :: b :: t => by
    rw [consecutivePairs_cons_cons, List.map_cons, List.sum_cons,
      sum_map_consecutivePairs_eq_fin_sum f (b :: t)]
    symm
    change ∑ k : Fin (t.length + 1), _ = _
    rw [Fin.sum_univ_succ]
    rfl

/-- A duplicate-free list `L` covering every element of a nonempty finite type `α` induces a path
spanning tree on `α` whose edge weight sum equals the sum of consecutive pair weights along `L`. -/
private theorem exists_path_spanningTree_of_nodup_cover {α : Type*} [Finite α] [Nonempty α]
    (w : Sym2 α → ℝ) (L : List α) (hnd : L.Nodup) (hcov : ∀ x : α, x ∈ L) :
    ∃ T : SimpleGraph α, IsSpanningTree (⊤ : SimpleGraph α) T ∧
      edgeWeightSum T w = (L.consecutivePairs.map fun e => w s(e.1, e.2)).sum := by
  have := Fintype.ofFinite α
  classical
  have hlen : L.length = Fintype.card α := by
    rw [← L.toFinset_card_of_nodup hnd, show L.toFinset = Finset.univ from Finset.ext fun x => by
      simp [hcov x], Finset.card_univ]
  have hpos : 0 < L.length := hlen ▸ Fintype.card_pos
  let eL : Fin L.length ≃ α := Equiv.ofBijective (fun i : Fin L.length => L[i])
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ hij => Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hij), by
        rw [Fintype.card_fin, hlen]⟩)
  let T : SimpleGraph α := SimpleGraph.comap eL.symm (pathGraph L.length)
  let hT_iso : pathGraph L.length ≃g T :=
    { toEquiv := eL, map_rel_iff' := by simp [T] }
  have hP_tree : (pathGraph L.length).IsTree :=
    (Nat.sub_add_cancel hpos) ▸ isTree_pathGraph_add_one (L.length - 1)
  refine ⟨T, ⟨le_top, hP_tree.connected.map hT_iso.toHom hT_iso.surjective,
    fun _ p hp => hP_tree.isAcyclic (p.map hT_iso.symm.toHom) (hp.map hT_iso.symm.injective)⟩, ?_⟩
  rw [edgeWeightSum_eq_sum_edgeFinset, sum_map_consecutivePairs_eq_fin_sum]
  let g : Fin (L.length - 1) → Sym2 α :=
    fun k => s(eL ⟨k.val, by omega⟩, eL ⟨k.val + 1, by omega⟩)
  symm
  refine Finset.sum_nbij g (fun k _ => by simp [g, T, pathGraph_adj]) (fun a _ b _ hab => ?_)
    (fun e he => ?_) fun _ _ => rfl
  · simp only [g, Sym2.eq_iff, EmbeddingLike.apply_eq_iff_eq, Fin.ext_iff] at hab
    omega
  · induction e using Sym2.ind with
    | _ x y =>
      have hrel : (pathGraph L.length).Adj (eL.symm x) (eL.symm y) := by
        simpa [T] using he
      rcases pathGraph_adj.mp hrel with h | h
      · refine ⟨⟨(eL.symm x).val, by omega⟩, Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩
        have hidx : (⟨(eL.symm x).val + 1, by omega⟩ : Fin L.length) = eL.symm y := Fin.ext h
        simp only [g, hidx, Fin.eta, Equiv.apply_symm_apply]
      · refine ⟨⟨(eL.symm y).val, by omega⟩, Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩
        have hidx : (⟨(eL.symm y).val + 1, by omega⟩ : Fin L.length) = eL.symm x := Fin.ext h
        simp only [g, hidx, Fin.eta, Equiv.apply_symm_apply]
        exact Sym2.eq_swap

/-- Every edge set `F` of `G` connecting all vertices in `U` to `sink` admits a spanning tree on `U`
under metric-completion costs `graphDist` weighing at most `2 * ∑ e ∈ F, edgeCost e`. -/
theorem exists_spanningTree_le_two_mul_steiner [Finite V] {G : SimpleGraph V}
    {edgeCost : Sym2 V → ℝ} (hc : ∀ e, 0 ≤ edgeCost e) (sink : V) {U : Finset V}
    (hsinkU : sink ∈ U) {F : Finset (Sym2 V)} (hFG : (↑F : Set (Sym2 V)) ⊆ G.edgeSet)
    (hFconn : ∀ u ∈ U, (SimpleGraph.fromEdgeSet (↑F : Set (Sym2 V))).Reachable u sink) :
    let wU : Sym2 ↥U → ℝ := Sym2.lift ⟨fun a b => graphDist G edgeCost a.val b.val,
      fun a b => graphDist_symm hc a.val b.val⟩
    ∃ T : SimpleGraph ↥U, IsSpanningTree (⊤ : SimpleGraph ↥U) T ∧
      edgeWeightSum T wU ≤ 2 * ∑ e ∈ F, edgeCost e := by
  have := Fintype.ofFinite V
  classical
  intro wU
  have : Nonempty ↥U := ⟨⟨sink, hsinkU⟩⟩
  let T_all : List (V × V) := F.toList.map Quot.out
  have hf_adj {f : Sym2 V} (hf : f ∈ F) : G.Adj (Quot.out f).1 (Quot.out f).2 :=
    G.mem_edgeSet.mp ((Sym2.mk_fst_out_snd_out f).symm ▸ hFG hf)
  have hT_all_adj : ∀ e ∈ T_all, G.Adj e.1 e.2 := fun e he =>
    let ⟨f, hf, hfe⟩ := List.mem_map.mp he
    hfe ▸ hf_adj (Finset.mem_toList.mp hf)
  have hT_all_cost : (T_all.map fun e => graphDist G edgeCost e.1 e.2).sum ≤
      ∑ e ∈ F, edgeCost e := by
    rw [← Finset.sum_map_toList F edgeCost]
    simp only [T_all, List.map_map, Function.comp_def]
    exact List.sum_le_sum fun f hf =>
      (graphDist_le_edgeCost hc (hf_adj (Finset.mem_toList.mp hf))).trans_eq
        (congrArg edgeCost (Sym2.mk_fst_out_snd_out f))
  -- Restrict `T_all` to `sink`'s component and double it for Hierholzer's Euler circuit.
  let T' : List (V × V) :=
    T_all.filter fun e => decide (Relation.EqvGen (fun x y => (x, y) ∈ T_all) e.1 sink)
  have hT'_u : ∀ e ∈ T', Relation.EqvGen (fun x y => (x, y) ∈ T') e.1 sink := fun e he =>
    let he1 := of_decide_eq_true (List.mem_filter.mp he).2
    Cslib.Algorithms.Lean.SteinerTree.eqvGen_filter_component he1 he1
  let H_mult : List (V × V) := T' ++ T'.map Prod.swap
  let ew := eulerCircuit H_mult sink
  have hew : IsEulerCircuit H_mult sink ew := isEulerCircuit_double hT'_u
  have hew_reach : ∀ v ∈ ew, G.Reachable v sink := fun v hv =>
    (reachable_is_equivalence _).eqvGen_iff.mp ((eqvGen_mem_of_isEulerCircuit hew hv).mono
      fun a b hab => (List.mem_append.mp hab).elim
        (fun h => (hT_all_adj (a, b) (List.mem_filter.mp h).1).reachable)
        (fun h => by
          obtain ⟨⟨x, y⟩, hf, hsw⟩ := List.mem_map.mp h
          cases hsw
          exact (hT_all_adj (x, y) (List.mem_filter.mp hf).1).symm.reachable))
  have hew_cost : (ew.consecutivePairs.map fun e => graphDist G edgeCost e.1 e.2).sum ≤
      2 * ∑ e ∈ F, edgeCost e := by
    rw [sum_map_consecutivePairs_eq (graphDist_symm hc) hew,
      sum_map_double (graphDist_symm hc), two_nsmul, two_mul]
    have hT'_cost : (T'.map fun e => graphDist G edgeCost e.1 e.2).sum ≤
        (T_all.map fun e => graphDist G edgeCost e.1 e.2).sum :=
      List.Sublist.sum_le_sum (List.filter_sublist.map _) fun _ hx =>
        (List.mem_map.mp hx).elim fun e h => h.2 ▸ graphDist_nonneg hc e.1 e.2
    linarith [hT_all_cost]
  -- Shortcut `ew` to the duplicate-free sublist `L_raw` of terminals in `U`.
  let L_raw : List V := ew.dedup.filter fun x => decide (x ∈ U)
  let L : List ↥U := L_raw.attachWith (· ∈ U) fun _ hx =>
    of_decide_eq_true (List.mem_filter.mp hx).2
  have hL_map : L.map Subtype.val = L_raw := by simp [L]
  obtain ⟨T, hT_span, hT_wt⟩ := exists_path_spanningTree_of_nodup_cover wU L
    (List.Nodup.of_map Subtype.val
      (hL_map.symm ▸ (List.nodup_dedup ew).sublist List.filter_sublist))
    fun ⟨u, hu⟩ => List.mem_pmap.mpr ⟨u, List.mem_filter.mpr ⟨List.mem_dedup.mpr
      (mem_of_isEulerCircuit hew
        ((let heqv := Cslib.Algorithms.Lean.SteinerTree.eqvGen_of_reachable (hFconn u hu)
          Cslib.Algorithms.Lean.SteinerTree.eqvGen_filter_component heqv heqv).mono
          fun _ _ => List.mem_append_left _)),
      decide_eq_true hu⟩, rfl⟩
  refine ⟨T, hT_span, hT_wt.trans_le ?_⟩
  have hL_sum_eq : (L.consecutivePairs.map fun e => wU s(e.1, e.2)).sum =
      (L_raw.consecutivePairs.map fun e => graphDist G edgeCost e.1 e.2).sum := by
    rw [← hL_map, List.consecutivePairs_map, List.map_map]
    rfl
  rw [hL_sum_eq]
  exact (sum_consecutivePairs_le_of_sublist hc sink
    (List.filter_sublist.trans (List.dedup_sublist ew)) hew_reach).trans hew_cost

end SingleSinkSteiner

end Cslib.GameTheory
