/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.GameTheory.Mechanism.FacilityLocation.GeneralCycle
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Arbitrary-cycle Schummer–Vohra dictatorship: checked clients and boundaries

Non-vacuous checked witnesses for `CslibFrontier/GameTheory/Mechanism/FacilityLocation/GeneralCycle`
([SchummerVohra2002], Theorem 2; [SchummerVohra2007], §10.6, p. 263) on a `7`-vertex weighted
barbell-plus-tail graph `barbellTail`:

* Triangle `A` (`0-1-2`, edge weight `1`, perimeter `3`);
* Bridge edge `2-3` (weight `1`) connecting the two triangles without belonging to any cycle;
* Triangle `B` (`3-4-5`, edge weight `2`, perimeter `6`), which is a **non-shortest** cycle
  (`¬ IsShortestCycle barbellTail triB`), strictly outside the shortest-cycle step of `Cycle.lean`;
* Degree-`1` tail edge `0-6` (weight `1`), lying strictly outside `InCycleCore barbellTail` and
  `cycleCore barbellTail`.

Checked witnesses verify:
1. `triB_isCycle` and `not_isShortestCycle_triB`.
2. `bridge_inCycleCore` together with `bridge_not_mem_any_cycle` (the cycle core strictly includes
   paths between disjoint cycles, not just cycle edges).
3. `tail_not_inCycleCore` and `tailMid_not_mem_cycleCore` (boundary exclusion of acyclic tails).
4. `isConvex_cycleCore`, `exists_cycleDictator` on the non-shortest cycle `triB`,
   `exists_cycleDictator_forall` (single shared dictator across the vertex-disjoint cycles `triA`
   and `triB`), and `exists_cycleCoreDictator` (including on the non-cycle bridge edge `2-3`).
-/

set_option linter.privateModule false
namespace CslibFrontierTests.GameTheory.GeneralCycle

open SimpleGraph SimpleGraph.MetricGraph Cslib.ForMathlib.SimpleGraph.MetricGraph
open Cslib.GameTheory Cslib.GameTheory.FacilityLocation

noncomputable local instance {V : Type*} (W : WeightedGraph V) [Finite V] :
    MeasurableSpace (MetricGraph W) := borel _

local instance {V : Type*} (W : WeightedGraph V) [Finite V] :
    BorelSpace (MetricGraph W) := ⟨rfl⟩

/-! ### 1. Barbell-plus-tail weighted graph (`Fin 7`) -/

private def barbellTailGraph : SimpleGraph (Fin 7) where
  Adj u v :=
    s(u, v) = s(0, 1) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(2, 0) ∨
    s(u, v) = s(2, 3) ∨
    s(u, v) = s(3, 4) ∨ s(u, v) = s(4, 5) ∨ s(u, v) = s(5, 3) ∨
    s(u, v) = s(0, 6)
  symm := ⟨fun _ _ h => by simpa only [Sym2.eq_swap] using h⟩
  loopless := ⟨fun u h => by fin_cases u <;> simp at h⟩

private instance : DecidableRel barbellTailGraph.Adj := fun u v =>
  inferInstanceAs (Decidable (
    s(u, v) = s(0, 1) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(2, 0) ∨
    s(u, v) = s(2, 3) ∨
    s(u, v) = s(3, 4) ∨ s(u, v) = s(4, 5) ∨ s(u, v) = s(5, 3) ∨
    s(u, v) = s(0, 6)))

private theorem barbellTailGraph_connected : barbellTailGraph.Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨0, fun v => ?_⟩
  have h02 : barbellTailGraph.Reachable 0 2 := Adj.reachable (by decide)
  have h03 : barbellTailGraph.Reachable 0 3 :=
    h02.trans (Adj.reachable (by decide : barbellTailGraph.Adj 2 3))
  fin_cases v
  · exact Reachable.refl 0
  · exact Adj.reachable (by decide)
  · exact h02
  · exact h03
  · exact h03.trans (Adj.reachable (by decide : barbellTailGraph.Adj 3 4))
  · exact h03.trans (Adj.reachable (by decide : barbellTailGraph.Adj 3 5))
  · exact Adj.reachable (by decide)

private def isTriBEdge (e : Sym2 (Fin 7)) : Bool :=
  decide (e = s(3, 4) ∨ e = s(4, 5) ∨ e = s(5, 3))

private def barbellWeight (e : Sym2 (Fin 7)) : ℝ :=
  if isTriBEdge e then 2 else 1

private noncomputable def barbellTail : WeightedGraph (Fin 7) where
  graph := barbellTailGraph
  connected := barbellTailGraph_connected
  weight := barbellWeight
  weight_pos _ _ := by
    unfold barbellWeight
    split_ifs <;> norm_num

/-! ### 2. Cycles `triA` (length 3) and non-shortest `triB` (length 6) -/

private def triA : barbellTail.graph.Walk 0 0 :=
  Walk.cons (by decide : barbellTailGraph.Adj 0 1)
    (Walk.cons (by decide : barbellTailGraph.Adj 1 2)
      (Walk.cons (by decide : barbellTailGraph.Adj 2 0) .nil))

private def triA2 : barbellTail.graph.Walk 2 2 :=
  Walk.cons (by decide : barbellTailGraph.Adj 2 0)
    (Walk.cons (by decide : barbellTailGraph.Adj 0 1)
      (Walk.cons (by decide : barbellTailGraph.Adj 1 2) .nil))

private def triB : barbellTail.graph.Walk 3 3 :=
  Walk.cons (by decide : barbellTailGraph.Adj 3 4)
    (Walk.cons (by decide : barbellTailGraph.Adj 4 5)
      (Walk.cons (by decide : barbellTailGraph.Adj 5 3) .nil))

private theorem triA_isCycle : triA.IsCycle := by
  rw [Walk.isCycle_def]
  exact ⟨by rw [Walk.isTrail_def]; decide, by decide, by decide⟩

private theorem triA2_isCycle : triA2.IsCycle := by
  rw [Walk.isCycle_def]
  exact ⟨by rw [Walk.isTrail_def]; decide, by decide, by decide⟩

private theorem triB_isCycle : triB.IsCycle := by
  rw [Walk.isCycle_def]
  exact ⟨by rw [Walk.isTrail_def]; decide, by decide, by decide⟩

private theorem barbellTail_not_isAcyclic : ¬ barbellTail.graph.IsAcyclic :=
  fun h => h triA triA_isCycle

private theorem walkLength_triA : walkLength barbellTail.weight triA = 3 := by
  change barbellWeight s(0, 1) + (barbellWeight s(1, 2) + (barbellWeight s(2, 0) + 0)) = 3
  have h1 : isTriBEdge s(0, 1) = false := by decide
  have h2 : isTriBEdge s(1, 2) = false := by decide
  have h3 : isTriBEdge s(2, 0) = false := by decide
  simp only [barbellWeight, h1, h2, h3, Bool.false_eq_true, ↓reduceIte]
  norm_num

private theorem walkLength_triB : walkLength barbellTail.weight triB = 6 := by
  change barbellWeight s(3, 4) + (barbellWeight s(4, 5) + (barbellWeight s(5, 3) + 0)) = 6
  have h1 : isTriBEdge s(3, 4) = true := by decide
  have h2 : isTriBEdge s(4, 5) = true := by decide
  have h3 : isTriBEdge s(5, 3) = true := by decide
  simp only [barbellWeight, h1, h2, h3, ↓reduceIte]
  norm_num

/-- `triB` is a genuine cycle of perimeter `6`, strictly longer than `triA` (perimeter `3`), so it
is **not** a shortest cycle and is outside the scope of `exists_cycleDictator_of_isShortestCycle`.
-/
private theorem not_isShortestCycle_triB : ¬ IsShortestCycle barbellTail triB := by
  intro hshort
  have hle := hshort.2 triA triA_isCycle
  rw [walkLength_triB, walkLength_triA] at hle
  linarith

/-! ### 3. Bridge in `InCycleCore` (not in any cycle) and tail outside `InCycleCore` -/

private def dart23 : barbellTail.graph.Dart :=
  ⟨(2, 3), show barbellTailGraph.Adj 2 3 by decide⟩

private def dart34 : barbellTail.graph.Dart :=
  ⟨(3, 4), show barbellTailGraph.Adj 3 4 by decide⟩

private def dart06 : barbellTail.graph.Dart :=
  ⟨(0, 6), show barbellTailGraph.Adj 0 6 by decide⟩

private theorem bridge_inCycleCore : InCycleCore barbellTail s(2, 3) :=
  ⟨2, 3, triA2, triB, Walk.cons (by decide : barbellTailGraph.Adj 2 3) .nil,
    triA2_isCycle, triB_isCycle,
    Walk.IsPath.cons Walk.IsPath.nil (by decide),
    List.mem_cons_self ..⟩

private def onLeftSide (v : Fin 7) : Bool :=
  decide (v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 6)

private theorem onLeftSide_eq_of_adj_ne_bridge {u v : Fin 7}
    (hadj : barbellTailGraph.Adj u v) (hne : s(u, v) ≠ s(2, 3)) :
    onLeftSide u = onLeftSide v := by
  revert u v hadj hne
  decide

private theorem onLeftSide_xor_bridge {u v : Fin 7} (he : s(u, v) = s(2, 3)) :
    onLeftSide u ≠ onLeftSide v := by
  revert u v he
  decide

private theorem onLeftSide_eq_of_not_mem_edges {u v : Fin 7} (p : barbellTail.graph.Walk u v)
    (hnot : s(2, 3) ∉ p.edges) : onLeftSide u = onLeftSide v := by
  induction p with
  | nil => rfl
  | @cons a b c hadj q ih =>
    rw [Walk.edges_cons, List.mem_cons, not_or] at hnot
    exact (onLeftSide_eq_of_adj_ne_bridge hadj (Ne.symm hnot.1)).trans (ih hnot.2)

/-- The bridge edge `s(2, 3)` belongs to **no** cycle of `barbellTailGraph`, even though it lies in
`InCycleCore barbellTail`. -/
private theorem bridge_not_mem_any_cycle {v : Fin 7} (c : barbellTail.graph.Walk v v)
    (hc : c.IsCycle) : s(2, 3) ∉ c.edges := by
  intro hmem
  have hnd : c.edges.Nodup := hc.edges_nodup
  suffices ∀ {a b : Fin 7} (p : barbellTail.graph.Walk a b),
      p.edges.Nodup → s(2, 3) ∈ p.edges → onLeftSide a ≠ onLeftSide b from
    this c hnd hmem rfl
  intro a b p hndp hp
  induction p with
  | nil => simp at hp
  | @cons x y z hadj q ih =>
    rw [Walk.edges_cons, List.nodup_cons] at hndp
    rw [Walk.edges_cons, List.mem_cons] at hp
    rcases hp with hxy | hq
    · have hneq : onLeftSide x ≠ onLeftSide y := onLeftSide_xor_bridge hxy.symm
      have hyz : onLeftSide y = onLeftSide z :=
        onLeftSide_eq_of_not_mem_edges q (hxy ▸ hndp.1)
      rwa [← hyz]
    · have hne : s(x, y) ≠ s(2, 3) := fun h => hndp.1 (h ▸ hq)
      rw [onLeftSide_eq_of_adj_ne_bridge hadj hne]
      exact ih hndp.2 hq

private theorem barbellTail_adj_six {u : Fin 7} (h : barbellTailGraph.Adj 6 u) : u = 0 := by
  revert u h
  decide

private theorem six_not_mem_cycle_support {v : Fin 7} (c : barbellTail.graph.Walk v v)
    (hc : c.IsCycle) : (6 : Fin 7) ∉ c.support := by
  intro h6
  let c' := c.rotate 6 h6
  have hc' : c'.IsCycle := (c.isCycle_rotate h6).mpr hc
  have hlen : 3 ≤ c'.length := hc'.three_le_length
  have hnd : c'.edges.Nodup := hc'.edges_nodup
  cases hc'eq : c' with
  | nil => rw [hc'eq] at hlen; simp at hlen
  | @cons _ b _ hadj q =>
    have hb0 : b = 0 := barbellTail_adj_six hadj
    subst hb0
    rw [hc'eq, Walk.edges_cons, List.nodup_cons] at hnd
    cases hqr : q.reverse with
    | @cons _ w _ hadj_last r =>
      have hw0 : w = 0 := barbellTail_adj_six hadj_last
      subst hw0
      have hmem_rev : s((6 : Fin 7), 0) ∈ q.reverse.edges := by
        rw [hqr, Walk.edges_cons]
        exact List.mem_cons_self ..
      have hmem_q : s((6 : Fin 7), 0) ∈ q.edges := by
        rw [← List.mem_reverse, ← Walk.edges_reverse]
        exact hmem_rev
      exact hnd.1 hmem_q

private theorem path_not_mem_tail {u v : Fin 7} (hu : u ≠ 6) (hv : v ≠ 6)
    (p : barbellTail.graph.Walk u v) (hp : p.IsPath) : s(0, 6) ∉ p.edges := by
  induction p with
  | nil => simp
  | @cons a b c hadj q ih =>
    rw [Walk.edges_cons, List.mem_cons]
    have hq_path : q.IsPath := hp.of_cons
    have ha_not_q : a ∉ q.support := by
      have hnd := hp.support_nodup
      rw [Walk.support_cons, List.nodup_cons] at hnd
      exact hnd.1
    rintro (hab | hq_mem)
    · have hb6 : b = 6 := by
        rcases Sym2.eq_iff.mp hab.symm with ⟨_, rfl⟩ | ⟨rfl, _⟩
        · rfl
        · exact absurd rfl hu
      subst hb6
      cases q with
      | nil => exact hv rfl
      | @cons _ w _ hadj2 r =>
        have hw0 : w = 0 := barbellTail_adj_six hadj2
        subst hw0
        have ha0 : a = 0 := barbellTail_adj_six hadj.symm
        subst ha0
        exact ha_not_q (by
          rw [Walk.support_cons]
          exact List.mem_cons_of_mem 6 (Walk.start_mem_support r))
    · by_cases hb6 : b = 6
      · subst hb6
        cases q with
        | nil => exact hv rfl
        | @cons _ w _ hadj2 r =>
          have hw0 : w = 0 := barbellTail_adj_six hadj2
          subst hw0
          have ha0 : a = 0 := barbellTail_adj_six hadj.symm
          subst ha0
          exact ha_not_q (by
            rw [Walk.support_cons]
            exact List.mem_cons_of_mem 6 (Walk.start_mem_support r))
      · exact ih hb6 hv hq_path hq_mem

/-- The degree-`1` tail edge `s(0, 6)` does **not** belong to `InCycleCore barbellTail`. -/
private theorem tail_not_inCycleCore : ¬ InCycleCore barbellTail s(0, 6) := by
  rintro ⟨u, v, c₁, c₂, p, hc₁, hc₂, hp, hmem⟩
  have hu : u ≠ 6 := fun h => six_not_mem_cycle_support c₁ hc₁ (h ▸ Walk.start_mem_support c₁)
  have hv : v ≠ 6 := fun h => six_not_mem_cycle_support c₂ hc₂ (h ▸ Walk.start_mem_support c₂)
  exact path_not_mem_tail hu hv p hp hmem

private noncomputable def halfIcc : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

/-- The interior midpoint of tail edge `0-6` lies strictly outside `cycleCore barbellTail`. -/
private theorem tailMid_not_mem_cycleCore :
    (edgePoint dart06 halfIcc : MetricGraph barbellTail) ∉ cycleCore barbellTail := by
  rintro ⟨d, t, hcore, heq⟩
  rcases edgePoint_eq_edgePoint_iff.mp heq with ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨_, _, _, _, hcase⟩
  · have : (1 / 2 : ℝ) = 0 := congrArg Subtype.val h0
    norm_num at this
  · have : (1 / 2 : ℝ) = 1 := congrArg Subtype.val h1
    norm_num at this
  · rcases hcase with ⟨rfl, _⟩ | ⟨hds, _⟩
    · exact tail_not_inCycleCore hcore
    · have hed : d.edge = dart06.edge := by
        rw [← Dart.edge_symm, ← hds]
      rw [hed] at hcore
      exact tail_not_inCycleCore hcore

/-! ### 4. Checked theorem clients: non-shortest cycle, simultaneous cycles, cycle core -/

/-- Checked structural summary on `barbellTail`: `triB` is a non-shortest cycle, bridge `s(2, 3)`
is in `InCycleCore` without lying on any cycle, tail `s(0, 6)` is outside `InCycleCore`, and
`cycleCore barbellTail` is geodesically convex (so every point on a geodesic between `vertex 0`
and `vertex 4` lies in `cycleCore barbellTail`). -/
example :
    triB.IsCycle ∧
    ¬ IsShortestCycle barbellTail triB ∧
    InCycleCore barbellTail s(2, 3) ∧
    (∀ {v : Fin 7} (c : barbellTail.graph.Walk v v), c.IsCycle → s(2, 3) ∉ c.edges) ∧
    ¬ InCycleCore barbellTail s(0, 6) ∧
    (edgePoint dart06 halfIcc : MetricGraph barbellTail) ∉ cycleCore barbellTail ∧
    interval (vertex 0 : MetricGraph barbellTail) (vertex 4) ⊆ cycleCore barbellTail := by
  refine ⟨triB_isCycle, not_isShortestCycle_triB, bridge_inCycleCore,
    fun c hc => bridge_not_mem_any_cycle c hc, tail_not_inCycleCore, tailMid_not_mem_cycleCore, ?_⟩
  have h0 : (vertex 0 : MetricGraph barbellTail) ∈ cycleCore barbellTail :=
    range_circleMap_subset_cycleCore triA_isCycle ⟨0, circleMap_zero triA_isCycle⟩
  have h4 : (vertex 4 : MetricGraph barbellTail) ∈ cycleCore barbellTail := by
    have h34 : InCycleCore barbellTail s(3, 4) :=
      inCycleCore_of_mem_cycle triB_isCycle (List.mem_cons_self ..)
    exact ⟨dart34, 1, h34, (edgePoint_one dart34).symm⟩
  intro z hz
  exact isConvex_cycleCore h0 h4 hz

/-- Any deterministic strategyproof onto mechanism on `barbellTail` has a dictator on the
**non-shortest** cycle `triB` (`exists_cycleDictator`), a single shared dictator across BOTH
vertex-disjoint cycles `triA` and `triB` (`exists_cycleDictator_forall`), and in fact a dictator
on the entire `cycleCore barbellTail` including the bridge edge `2-3` (`exists_cycleCoreDictator`).
-/
example {f : (Fin 3 → MetricGraph barbellTail) → MetricGraph barbellTail}
    (hf_sp : (Mechanism.deterministic f).IsStrategyProof)
    (hf_onto : Function.Surjective f) :
    (∃ i₀ : Fin 3, ∀ x, (∀ i, x i ∈ Set.range (circleMap triB_isCycle)) → f x = x i₀) ∧
    (∃ i₀ : Fin 3,
      (∀ x, (∀ i, x i ∈ Set.range (circleMap triA_isCycle)) → f x = x i₀) ∧
      (∀ x, (∀ i, x i ∈ Set.range (circleMap triB_isCycle)) → f x = x i₀) ∧
      (∀ x, (∀ i, x i ∈ cycleCore barbellTail) → f x = x i₀)) := by
  refine ⟨exists_cycleDictator barbellTail triB_isCycle hf_sp hf_onto, ?_⟩
  obtain ⟨i₀, hi₀⟩ := exists_cycleCoreDictator barbellTail barbellTail_not_isAcyclic hf_sp hf_onto
  exact ⟨i₀,
    fun x hx => hi₀ x fun i => range_circleMap_subset_cycleCore triA_isCycle (hx i),
    fun x hx => hi₀ x fun i => range_circleMap_subset_cycleCore triB_isCycle (hx i),
    hi₀⟩

/-- Non-vacuous concrete instantiation on `barbellTail`: player `1`'s dictatorship is strategyproof
and surjective, and `exists_cycleDictator` on the non-shortest cycle `triB` identifies dictator `1`
(separating `vertex 3` from `vertex 4` on `triB`, and checking agreement at bridge midpoint
`edgePoint dart23 halfIcc ∈ cycleCore barbellTail`). -/
example :
    let f : (Fin 3 → MetricGraph barbellTail) → MetricGraph barbellTail := fun x => x 1
    (Mechanism.deterministic f).IsStrategyProof ∧
    Function.Surjective f ∧
    (edgePoint dart23 halfIcc : MetricGraph barbellTail) ∈ cycleCore barbellTail ∧
    (∃ i₀ : Fin 3,
      i₀ = 1 ∧
      ∀ x, (∀ i, x i ∈ Set.range (circleMap triB_isCycle)) → f x = x i₀) := by
  intro f
  have hsp : (Mechanism.deterministic f).IsStrategyProof :=
    (dictatorship_isGroupStrategyProof (ι := Fin 3) (G := MetricGraph barbellTail) 1)
      |>.isStrategyProof
  have honto : Function.Surjective f := fun y => ⟨fun _ => y, rfl⟩
  have hbridge_mem : (edgePoint dart23 halfIcc : MetricGraph barbellTail) ∈ cycleCore barbellTail :=
    ⟨dart23, halfIcc, bridge_inCycleCore, rfl⟩
  obtain ⟨i₀, hi₀⟩ := exists_cycleDictator barbellTail triB_isCycle hsp honto
  have hv3 : (vertex 3 : MetricGraph barbellTail) ∈ Set.range (circleMap triB_isCycle) :=
    ⟨0, circleMap_zero triB_isCycle⟩
  have hv4 : (vertex 4 : MetricGraph barbellTail) ∈ Set.range (circleMap triB_isCycle) := by
    refine ⟨2, ?_⟩
    let p34 : barbellTail.graph.Walk 3 4 := Adj.toWalk (by decide : barbellTailGraph.Adj 3 4)
    let q43 : barbellTail.graph.Walk 4 3 :=
      Walk.cons (by decide : barbellTailGraph.Adj 4 5)
        (Walk.cons (by decide : barbellTailGraph.Adj 5 3) .nil)
    have hlen34 : walkLength barbellTail.weight p34 = 2 := by
      change barbellWeight s(3, 4) + 0 = 2
      have h1 : isTriBEdge s(3, 4) = true := by decide
      simp only [barbellWeight, h1, ↓reduceIte]
      norm_num
    have htri : triB = p34.append q43 := rfl
    rw [circleMap_eq_walkPoint triB_isCycle (by norm_num) (by rw [walkLength_triB]; norm_num),
      htri, walkPoint_append_of_le p34 q43 (hlen34 ▸ le_rfl), walkPoint_ge p34 (hlen34 ▸ le_rfl)]
  have hi₀_eq : i₀ = 1 := by
    let x : Fin 3 → MetricGraph barbellTail := ![vertex 3, vertex 4, vertex 3]
    have hx : ∀ i, x i ∈ Set.range (circleMap triB_isCycle) := by
      intro i
      fin_cases i
      · exact hv3
      · exact hv4
      · exact hv3
    have hval := hi₀ x hx
    fin_cases i₀
    · exfalso
      exact vertex_inj.ne.mpr (by decide : (4 : Fin 7) ≠ 3) hval
    · rfl
    · exfalso
      exact vertex_inj.ne.mpr (by decide : (4 : Fin 7) ≠ 3) hval
  exact ⟨hsp, honto, hbridge_mem, i₀, hi₀_eq, hi₀⟩

end CslibFrontierTests.GameTheory.GeneralCycle
