/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Foundations.Combinatorics.SimpleGraph.MetricGraph.Bipartite
import CslibFrontier.GameTheory.SocialChoice.SinglePeaked.Tree
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Ordinal single-peaked social choice on tree metric graphs: checked clients

Non-vacuous checked instances and boundary/separation witnesses for
`CslibFrontier/GameTheory/SocialChoice/SinglePeaked/Tree.lean` ([SchummerVohra2007], Exercise 10.5,
p. 265):

1. **Asymmetric vs. symmetric ordinal tree-single-peaked preferences** at the center of the unit
   `3`-star `tripodGraph`: `Preference.preferStar` prioritizing leg `0` strictly prefers `leaf 0`
   over `leaf 1`, whereas `Preference.symmetric center` is indifferent between them.
2. **Tree Lemma 10.1**: positive check on `ofThreeLeafScheme` and negative witnesses (a constant
   rule failing surjectivity and Pareto-optimality; a non-strategy-proof unanimous rule failing
   Pareto-optimality).
3. **Closed convex option sets and peaks-only invariance** across genuinely asymmetric ordinal
   preferences at the same peak.
4. **Full ordinal Exercise 10.5 characterization**
   (`isStrategyProof_surjective_anonymous_iff_threeLeafScheme`) exercised on both branches of
   `ThreeLeafScheme.dichotomy` (Family I single-leg two-phantom rule and Family II three-leg-cap
   rule), plus separation from non-anonymous ordinal dictatorship (which satisfies
   `isStrategyProof_and_surjective_iff_exists_treeEMVS` yet not
   `isStrategyProof_surjective_anonymous_iff_threeLeafScheme`).
-/

set_option linter.privateModule false
namespace CslibFrontierTests.GameTheory.SinglePeakedTree

open Cslib.GameTheory.SocialChoice.SinglePeaked.Tree
open Cslib.GameTheory.FacilityLocation SimpleGraph SimpleGraph.MetricGraph

private def tripodAdj (u v : Fin 4) : Prop :=
  (u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0)

private def tripodGraph : SimpleGraph (Fin 4) where
  Adj := tripodAdj
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by rcases h with ⟨rfl, hne⟩ | ⟨rfl, hne⟩ <;> exact hne rfl⟩

private theorem tripodGraph_connected : tripodGraph.Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨0, fun v => ?_⟩
  by_cases hv : v = 0
  · subst hv; exact Reachable.refl 0
  · exact Adj.reachable (Or.inl ⟨rfl, hv⟩)

private theorem tripodGraph_isAcyclic : tripodGraph.IsAcyclic := by
  intro v c hc
  have hlen := hc.three_le_length
  have hnd := hc.support_nodup
  rcases c with _ | ⟨h1, _ | ⟨h2, _ | ⟨h3, q⟩⟩⟩
  · simp at hlen
  · simp at hlen
  · simp at hlen
  · rw [Walk.support_cons, List.tail_cons, Walk.support_cons, List.nodup_cons] at hnd
    rcases h1 with ⟨rfl, hb⟩ | ⟨rfl, _⟩
    · rcases h2 with ⟨hbw, _⟩ | ⟨rfl, _⟩
      · exact hb hbw
      · rw [Walk.support_cons, List.nodup_cons] at hnd
        exact hnd.2.1 (Walk.end_mem_support q)
    · rcases h2 with ⟨_, hw⟩ | ⟨_, hne0⟩
      · rcases h3 with ⟨hwz, _⟩ | ⟨rfl, _⟩
        · exact hw hwz
        · exact hnd.1 (List.mem_cons_of_mem _ (Walk.start_mem_support q))
      · exact hne0 rfl

private noncomputable def unitStar : WeightedGraph (Fin 4) :=
  equalLength tripodGraph tripodGraph_connected 1 one_pos

private theorem unitStar_isTree : unitStar.graph.IsTree :=
  ⟨tripodGraph_connected, tripodGraph_isAcyclic⟩

private theorem unitStar_dist_leaf (r : Fin 3) :
    dist (vertex 0 : MetricGraph unitStar) (vertex r.succ) = 1 := by
  rw [dist_vertex, vertexDist_adj unitStar_isTree (Or.inl ⟨rfl, Fin.succ_ne_zero r⟩)]
  rfl

private noncomputable def unitTripod : Tripod unitStar where
  center := vertex 0
  leaf r := vertex r.succ
  leaf_ne_center r h := Fin.succ_ne_zero r (vertex_injective h)
  cover x := by
    induction x using MetricGraph.ind with
    | vertex v =>
      cases v using Fin.cases with
      | zero => exact ⟨0, left_mem_interval _ _⟩
      | succ r => exact ⟨r, right_mem_interval _ _⟩
    | edgePoint d t =>
      rcases d.adj with ⟨h0, hv⟩ | ⟨h0, hu⟩
      · obtain ⟨r, hr⟩ := Fin.exists_succ_eq.mpr hv
        exact ⟨r, by simpa only [h0, ← hr] using edgePoint_mem_interval_vertex unitStar_isTree d t⟩
      · obtain ⟨r, hr⟩ := Fin.exists_succ_eq.mpr hu
        refine ⟨r, ?_⟩
        rw [interval_comm]
        have hd : d.fst = r.succ ∧ d.snd = 0 := ⟨hr.symm, h0⟩
        simpa only [hd.1, hd.2] using edgePoint_mem_interval_vertex unitStar_isTree d t
  inter_eq {r s} hrs := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨hr, hs⟩ => by_contra fun hx0 => ?_,
      fun h => h ▸ ⟨left_mem_interval _ _, left_mem_interval _ _⟩⟩
    have hbr (k : Fin 3) (hk : x ∈ interval (vertex 0 : MetricGraph unitStar) (vertex k.succ)) :
        x ∈ branch (vertex 0 : MetricGraph unitStar) (vertex k.succ) := fun h0 => by
      rw [mem_interval_iff] at hk h0
      have h1 := _root_.dist_comm (vertex k.succ : MetricGraph unitStar) (vertex 0)
      have h2 := _root_.dist_comm (vertex k.succ : MetricGraph unitStar) x
      linarith [dist_pos.mpr (Ne.symm hx0)]
    exact Set.disjoint_left.mp
      (disjoint_branch_vertex_of_adj unitStar_isTree (Or.inl ⟨rfl, Fin.succ_ne_zero r⟩)
        (Or.inl ⟨rfl, Fin.succ_ne_zero s⟩) fun h => hrs (Fin.succ_injective _ h))
      (hbr r hr) (hbr s hs)

private noncomputable def preferLeg0 : Preference unitStar :=
  Preference.preferStar unitTripod.center (interval unitTripod.center (unitTripod.leaf 0))
    (fun _ hx => interval_subset_of_mem unitStar_isTree (left_mem_interval _ _) hx)

/-! ### 1. Ordinal vs. symmetric preferences at the center -/

/-- `preferLeg0` and `Preference.symmetric center` share the same peak `vertex 0`, yet `preferLeg0`
strictly prefers `leaf 0` over `leaf 1`, whereas `symmetric center` is indifferent between them. -/
example :
    preferLeg0.peak = (Preference.symmetric unitTripod.center).peak ∧
    preferLeg0.Prefers (unitTripod.leaf 0) (unitTripod.leaf 1) ∧
    (Preference.symmetric unitTripod.center).AtLeast (unitTripod.leaf 1) (unitTripod.leaf 0) ∧
    preferLeg0 ≠ Preference.symmetric unitTripod.center := by
  have hnot : unitTripod.leaf 1 ∉ interval unitTripod.center (unitTripod.leaf 0) := fun hm =>
    unitTripod.leaf_ne_center 1 (Set.mem_singleton_iff.mp
      (unitTripod.inter_eq (show (0 : Fin 3) ≠ 1 by decide) ▸ ⟨hm, right_mem_interval _ _⟩))
  have hpref : preferLeg0.Prefers (unitTripod.leaf 0) (unitTripod.leaf 1) :=
    Preference.preferStar_prefers_of_mem_of_notMem (right_mem_interval _ _) hnot
  have hind : (Preference.symmetric unitTripod.center).AtLeast
      (unitTripod.leaf 1) (unitTripod.leaf 0) := by
    rw [Preference.symmetric_atLeast_iff, _root_.dist_comm (unitTripod.leaf 1),
      _root_.dist_comm (unitTripod.leaf 0)]
    dsimp only [unitTripod]
    rw [unitStar_dist_leaf 1, unitStar_dist_leaf 0]
  refine ⟨by simp [preferLeg0], hpref, hind, fun heq => ?_⟩
  rw [heq] at hpref
  exact hpref hind

/-! ### 2. Schemes, peaks-only invariance, option sets, and Exercise 10.5 -/

private noncomputable def singleLegScheme : ThreeLeafScheme unitTripod where
  low := ![1 / 3, 0, 0]
  high := ![2 / 3, 0, 0]
  low_nonneg r := by fin_cases r <;> norm_num
  low_le_high r := by fin_cases r <;> norm_num
  high_le_dist r := by
    dsimp only [unitTripod]; rw [unitStar_dist_leaf]; fin_cases r <;> norm_num
  exclusive_legs {r s} hrs hr := by fin_cases r <;> fin_cases s <;> simp at hrs hr ⊢

private noncomputable def threeCapScheme : ThreeLeafScheme unitTripod where
  low := ![0, 0, 0]
  high := ![1 / 2, 1 / 2, 1 / 2]
  low_nonneg r := by fin_cases r <;> norm_num
  low_le_high r := by fin_cases r <;> norm_num
  high_le_dist r := by
    dsimp only [unitTripod]; rw [unitStar_dist_leaf]; fin_cases r <;> norm_num
  exclusive_legs {r s} _ hr := by fin_cases r <;> norm_num at hr

/-- Full ordinal Exercise 10.5 check on both `ThreeLeafScheme.dichotomy` families, including
strong group strategy-proofness, Pareto-optimality, closed convex option sets, gate evaluation, and
peaks-only invariance across asymmetric (`preferLeg0`) vs. symmetric (`symmetric center`)
reports. -/
example :
    let f₁ : Rule unitStar (Fin 3) := ofThreeLeafScheme unitStar_isTree singleLegScheme
    let f₂ : Rule unitStar (Fin 3) := ofThreeLeafScheme unitStar_isTree threeCapScheme
    let P_asym : Profile unitStar (Fin 3) :=
      ![preferLeg0, Preference.symmetric (unitTripod.leaf 0),
        Preference.symmetric (unitTripod.leaf 1)]
    let P_sym : Profile unitStar (Fin 3) :=
      ![Preference.symmetric unitTripod.center, Preference.symmetric (unitTripod.leaf 0),
        Preference.symmetric (unitTripod.leaf 1)]
    f₁.IsGroupStrategyProof ∧ f₂.IsGroupStrategyProof ∧
    (f₂.IsStrategyProof ∧ Function.Surjective f₂ ∧ f₂.IsAnonymous) ∧
    f₂.IsParetoOptimal ∧
    IsClosed (f₂.optionSet P_asym 0) ∧
    IsConvex (f₂.optionSet P_asym 0) ∧
    f₂ P_asym = gate (f₂.optionSet P_asym 0) (P_asym 0).peak ∧
    f₂ P_asym = f₂ P_sym := by
  intro f₁ f₂ P_asym P_sym
  have hII :=
    (isStrategyProof_surjective_anonymous_iff_threeLeafScheme unitStar_isTree f₂).mpr
      ⟨threeCapScheme, rfl⟩
  have hPO : f₂.IsParetoOptimal :=
    (hII.1.surjective_iff_isParetoOptimal unitStar_isTree).mp hII.2.1
  have hPeaks : f₂.IsPeaksOnly := hII.1.isPeaksOnly_of_surjective unitStar_isTree hII.2.1
  refine ⟨ofThreeLeafScheme_isGroupStrategyProof unitStar_isTree singleLegScheme,
    ofThreeLeafScheme_isGroupStrategyProof unitStar_isTree threeCapScheme,
    hII, hPO,
    hII.1.isClosed_optionSet unitStar_isTree P_asym 0,
    hII.1.isConvex_optionSet unitStar_isTree hII.2.1 P_asym 0,
    hII.1.apply_eq_gate_optionSet unitStar_isTree hII.2.1 P_asym 0,
    hPeaks P_asym P_sym fun i => by fin_cases i <;> simp [P_asym, P_sym, preferLeg0]⟩

/-- Separation between general ordinal `TreeEMVS`
(`isStrategyProof_and_surjective_iff_exists_treeEMVS`) and anonymous Exercise 10.5
(`isStrategyProof_surjective_anonymous_iff_threeLeafScheme`), plus a constant-rule boundary witness
failing surjectivity and Pareto-optimality. -/
example :
    let dict0 : Rule unitStar (Fin 3) := fun P => (P 0).peak
    let constC : Rule unitStar (Fin 3) := fun _ => unitTripod.center
    (∃ E : TreeEMVS unitStar (Fin 3), dict0 = ofTreeEMVS unitStar_isTree E) ∧
    (¬ ∃ P : ThreeLeafScheme unitTripod, dict0 = ofThreeLeafScheme unitStar_isTree P) ∧
    constC.IsGroupStrategyProof ∧ ¬ Function.Surjective constC ∧ ¬ constC.IsParetoOptimal := by
  intro dict0 constC
  have hdict_sp : dict0.IsStrategyProof := fun P Q i hPQ => by
    by_cases hi : i = 0
    · subst hi; exact (P 0).atLeast_peak _
    · change (P i).AtLeast (P 0).peak (Q 0).peak
      rw [hPQ 0 (Ne.symm hi)]
      exact (P i).refl _
  have hdict_onto : Function.Surjective dict0 := fun x =>
    ⟨fun _ => Preference.symmetric x, Preference.symmetric_peak x⟩
  have hdict_not_anon : ¬ dict0.IsAnonymous := fun hanon => by
    let P : Profile unitStar (Fin 3) :=
      ![Preference.symmetric (unitTripod.leaf 0), Preference.symmetric (unitTripod.leaf 1),
        Preference.symmetric (unitTripod.leaf 0)]
    have h := hanon (Equiv.swap 0 1) P
    have h01 : (vertex (Fin.succ 1) : MetricGraph unitStar) = vertex (Fin.succ 0) := by
      simpa only [dict0, Function.comp_apply, Equiv.swap_apply_left, P, Matrix.cons_val_one,
        Matrix.cons_val_zero, Preference.symmetric_peak, unitTripod] using h
    exact absurd (vertex_injective h01) (by decide)
  have hconst_gsp : constC.IsGroupStrategyProof := fun P _ _ _ ⟨_, i, _, hlt⟩ =>
    (P i).prefers_irrefl _ hlt
  have hconst_not_surj : ¬ Function.Surjective constC := fun hs => by
    obtain ⟨P, hP⟩ := hs (unitTripod.leaf 0)
    exact unitTripod.leaf_ne_center 0 hP.symm
  refine ⟨(isStrategyProof_and_surjective_iff_exists_treeEMVS unitStar_isTree dict0).mp
      ⟨hdict_sp, hdict_onto⟩,
    fun hex => hdict_not_anon
      ((isStrategyProof_surjective_anonymous_iff_threeLeafScheme
        unitStar_isTree dict0).mpr hex).2.2,
    hconst_gsp, hconst_not_surj,
    fun hPO => hconst_not_surj
      ((hconst_gsp.isStrategyProof.surjective_iff_isParetoOptimal unitStar_isTree).mpr hPO)⟩

end CslibFrontierTests.GameTheory.SinglePeakedTree
