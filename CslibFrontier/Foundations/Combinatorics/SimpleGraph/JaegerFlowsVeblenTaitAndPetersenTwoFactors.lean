/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.JaegerFlowsVeblenTaitAndPetersenTwoFactors.Multigraph
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.JaegerFlowsVeblenTaitAndPetersenTwoFactors.PetersenSnark
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.JaegerFlowsVeblenTaitAndPetersenTwoFactors.TaitAndTwoFactors
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.JaegerFlowsVeblenTaitAndPetersenTwoFactors.Veblen

import CslibFrontier.Algorithms.Lean.Matroid.Union
import CslibFrontier.Foundations.Combinatorics.Matroid.Graphic
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.JaegerFlowsVeblenTaitAndPetersenTwoFactors.Internal.Connectivity
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.JaegerFlowsVeblenTaitAndPetersenTwoFactors.Internal.EightFlowReduction
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.JaegerFlowsVeblenTaitAndPetersenTwoFactors.Internal.Flows
import Mathlib.Tactic.Ring.RingNF

/-!
# Jaeger's 4-Flow and 8-Flow Theorems, Veblen, Tait, Petersen's Snark, and 2-Factorizations

Umbrella module developing computable finite-multigraph nowhere-zero flow theory and even-regular
factorization without `Real` or `Complex` (`assert_not_exists Real`, `assert_not_exists Complex`)
and with all public definitions computable:

* `Multigraph`: `FinLoopMultigraph`, `ofSimpleGraphMulti` (`ofSimpleGraphMulti_loopless_and_card`),
  reachability, components, forests, partitions, cuts, Kirchhoff flows, edge colorings, and
  `r`-factors with computable `Decidable` instances.
* `Veblen`: orientation invariance and the bridge obstruction
  (`nowhereZeroFlow_flip_and_not_bridge`) and Veblen's even-degree `2`-flow theorem
  (`veblen_two_flow_iff_even_degree`).
* `TaitAndTwoFactors`: Tait's cubic `4`-flow / `3`-edge-coloring equivalence
  (`tait_cubic_four_flow_iff_three_edge_colorable`) and Petersen's `2`-factorization theorem
  (`petersen_even_regular_two_factorization`).
* `PetersenSnark`: the `10`-vertex Petersen snark (`petersenSnarkMulti`), explicit `5`-flow
  (`petersenFiveFlow`), and exact flow sharpness (`petersenSnarkMulti_flow_sharpness`).
* This module re-exports all four submodules and proves forest acyclicity
  (`isMultiForest_iff_acyclic`), multigraph Nash-Williams–Tutte spanning-tree packing
  (`nash_williams_tutte_tree_packing_iff`, `spanning_trees_of_two_mul_edgeConn`), and Jaeger's
  `4`-flow (`jaeger_four_flow_theorem`) and universal `8`-flow (`jaeger_eight_flow_iff_bridgeless`)
  theorems.

## Main results

* `isMultiForest_iff_acyclic`: `IsMultiForest G F` iff deleting any `e ∈ F` disconnects its
  endpoints.
* `nash_williams_tutte_tree_packing_iff`: multigraph Nash-Williams–Tutte spanning-tree packing
  theorem (`1 ≤ n`).
* `spanning_trees_of_two_mul_edgeConn`: every `2 k`-edge-connected multigraph on `n ≥ 1` vertices
  contains `k` pairwise edge-disjoint spanning trees.
* `jaeger_four_flow_theorem`: Jaeger's `4`-flow theorem on `4`-edge-connected multigraphs.
* `jaeger_eight_flow_iff_bridgeless`: Jaeger's universal `8`-flow theorem characterizing
  bridgeless multigraphs via `(ZMod 2)^3`-flows and integer `8`-flows.

## References

* P. G. Tait, *On the colouring of maps*, Proc. Roy. Soc. Edinburgh 10 (1880), 501–503;
  *Note on a theorem in geometry of position*, Trans. Roy. Soc. Edinburgh 29 (1880), 657–660.
* J. Petersen, *Die Theorie der regulären graphs*, Acta Math. 15 (1891), 193–220.
* J. Petersen, *Sur le théorème de Tait*, Interméd. Math. 5 (1898), 225–227.
* O. Veblen, *An application of modular equations in analysis situs*,
  Ann. of Math. (2) 14 (1912–1913), 86–94.
* C. St. J. A. Nash-Williams, *Edge-disjoint spanning trees of finite graphs*,
  J. London Math. Soc. 36 (1961), 445–450.
* W. T. Tutte, *On the problem of decomposing a graph into n connected factors*,
  J. London Math. Soc. 36 (1961), 221–230.
* F. Jaeger, *On nowhere-zero flows in multigraphs*, in Proc. Fifth British Combinatorial Conf.
  (Aberdeen, 1975), Congr. Numer. XV, Utilitas Math., Winnipeg (1976), 373–378.
* F. Jaeger, *Flows and generalized coloring theorems in graphs*,
  J. Combin. Theory Ser. B 26 (1979), no. 2, 205–216.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Combinatorics.SimpleGraph.JaegerFlowsAndTwoFactors

open scoped BigOperators
open Internal
open Cslib.ForMathlib.SimpleGraph (cycleMatroid cycleMatroid_eRk)

/-! ### 1. Forest acyclicity and Nash-Williams–Tutte spanning-tree packing -/

/-- A finite edge set `F` is a forest in `G` iff deleting any edge of `F` disconnects its
endpoints. -/
theorem isMultiForest_iff_acyclic {n m : ℕ} (G : FinLoopMultigraph n m) (F : Finset (Fin m)) :
    IsMultiForest G F ↔ ∀ e ∈ F, ¬ MultiEdgeConn G (F.erase e) (G.tail e) (G.head e) := by
  constructor
  · exact fun hF _ he => isMultiForest_acyclic hF he
  · induction F using Finset.induction_on with
    | empty =>
      intro _
      unfold IsMultiForest
      rw [Finset.card_empty, multiCompCount_empty, zero_add]
    | insert e s he ih =>
      intro hacyc
      rw [isMultiForest_insert_iff G he]
      refine ⟨ih fun e' he' => ?_, ?_⟩
      · have hsub : s.erase e' ⊆ (insert e s).erase e' := fun x hx =>
          Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).left,
            Finset.mem_insert_of_mem (Finset.mem_erase.mp hx).right⟩
        exact fun hc => hacyc e' (Finset.mem_insert_of_mem he') (multiEdgeConn_mono hsub hc)
      · simpa only [Finset.erase_insert he] using hacyc e (Finset.mem_insert_self e s)

private theorem multiEdgeConn_iff_fromEdgeSet_reachable {n m : ℕ} (G : FinLoopMultigraph n m)
    (F : Finset (Fin m)) (u v : Fin n) :
    MultiEdgeConn G F u v ↔
      (SimpleGraph.fromEdgeSet
        ((fun e : Fin m => s(G.tail e, G.head e)) '' (F : Set (Fin m)))).Reachable u v := by
  let H := SimpleGraph.fromEdgeSet
    ((fun e : Fin m => s(G.tail e, G.head e)) '' (F : Set (Fin m)))
  constructor
  · exact multiEdgeConn_ind (P := fun a b => H.Reachable a b) (fun _ => SimpleGraph.Reachable.rfl)
      fun {x w y} ih ⟨e, he, hend⟩ => by
        by_cases hwy : w = y
        · exact hwy ▸ ih
        · have hadj : H.Adj w y := by
            rw [SimpleGraph.fromEdgeSet_adj]
            exact ⟨⟨e, he, Sym2.eq_iff.mpr hend⟩, hwy⟩
          exact ih.trans hadj.reachable
  · rintro ⟨p⟩
    induction p with
    | nil => exact multiEdgeConn_refl G F _
    | @cons _ _ _ hadj _ ih =>
      rw [SimpleGraph.fromEdgeSet_adj] at hadj
      rcases hadj.left with ⟨e, he, hs⟩
      exact multiEdgeConn_trans (multiEdgeConn_of_adj ⟨e, he, Sym2.eq_iff.mp hs⟩) ih

private theorem multiCycleMatroid_eRk {n m : ℕ} (G : FinLoopMultigraph n m)
    (F : Finset (Fin m)) :
    ((cycleMatroid (⊤ : SimpleGraph (Fin n))).comapOn Set.univ
        (fun e : Fin m => s(G.tail e, G.head e))).eRk (F : Set (Fin m)) =
      ((n - multiCompCount G F : ℕ) : ℕ∞) := by
  rw [Matroid.comapOn, Matroid.restrict_eRk_eq _ (Set.subset_univ _), Matroid.eRk_comap,
    cycleMatroid_eRk, inf_top_eq, Nat.card_fin]
  let H := SimpleGraph.fromEdgeSet
    ((fun e : Fin m => s(G.tail e, G.head e)) '' (F : Set (Fin m)))
  have hcc : Nat.card H.ConnectedComponent = multiCompCount G F := by
    rw [multiCompCount_eq_card_compReps, ← Fintype.card_coe (compReps G F),
      ← Nat.card_eq_fintype_card]
    refine Nat.card_congr (Equiv.ofBijective
      (fun c : H.ConnectedComponent =>
        c.lift (fun v => (⟨multiCompRep G F v, multiCompRep_mem_compReps G F v⟩ :
            {r // r ∈ compReps G F}))
          fun u v p _ => Subtype.ext (multiCompRep_eq_of_conn
            ((multiEdgeConn_iff_fromEdgeSet_reachable G F u v).mpr ⟨p⟩)))
      ⟨fun c₁ c₂ => SimpleGraph.ConnectedComponent.ind₂ (fun u v h =>
          SimpleGraph.ConnectedComponent.sound
            ((multiEdgeConn_iff_fromEdgeSet_reachable G F u v).mp
              (multiCompRep_eq_iff.mp (congrArg Subtype.val h)))) c₁ c₂,
       fun ⟨r, hr⟩ => ⟨H.connectedComponentMk r, Subtype.ext (mem_compReps_iff.mp hr)⟩⟩)
  exact congrArg (fun c : ℕ => ((n - c : ℕ) : ℕ∞)) hcc

private theorem hasDisjointSpanningTrees_of_comp_bound {n m k : ℕ} (hn : 1 ≤ n) (hk : 0 < k)
    (G : FinLoopMultigraph n m)
    (hcut : ∀ A : Finset (Fin m), k * (multiCompCount G A - 1) ≤ (Finset.univ \ A).card) :
    HasDisjointSpanningTrees G k := by
  let M : Matroid (Fin m) :=
    (cycleMatroid (⊤ : SimpleGraph (Fin n))).comapOn Set.univ
      (fun e => s(G.tail e, G.head e))
  have huniv_one : multiCompCount G Finset.univ = 1 := by
    have h0 := hcut Finset.univ
    rw [Finset.sdiff_self, Finset.card_empty] at h0
    have hpos := multiCompCount_pos hn G Finset.univ
    have hsub0 : multiCompCount G Finset.univ - 1 = 0 :=
      (Nat.mul_eq_zero.mp (Nat.eq_zero_of_le_zero h0)).resolve_left (Nat.ne_of_gt hk)
    omega
  have hRank : M.eRank = ((n - 1 : ℕ) : ℕ∞) := by
    rw [Matroid.eRank_def, Matroid.comapOn_ground_eq, ← Finset.coe_univ,
      multiCycleMatroid_eRk G Finset.univ, huniv_one]
  have hpack : ∀ T ⊆ M.E, (k : ℕ∞) * M.eRank ≤ (M.E \ T).encard + (k : ℕ∞) * M.eRk T := by
    intro T _
    let A : Finset (Fin m) := (Set.toFinite T).toFinset
    have hTA : T = (A : Set (Fin m)) := (Set.toFinite T).coe_toFinset.symm
    rw [hRank, Matroid.comapOn_ground_eq, hTA, ← Finset.coe_univ, ← Finset.coe_sdiff,
      Set.encard_coe_eq_coe_finsetCard, multiCycleMatroid_eRk G A]
    have hApos := multiCompCount_pos hn G A
    have hAle := multiCompCount_le G A
    have hAb := hcut A
    have hsplit : k * (n - 1) =
        k * (multiCompCount G A - 1) + k * (n - multiCompCount G A) := by
      rw [← Nat.mul_add]
      congr 1
      omega
    exact_mod_cast (show k * (n - 1) ≤ (Finset.univ \ A).card + k * (n - multiCompCount G A)
      by omega)
  obtain ⟨B, hB, hdisj⟩ :=
    (Cslib.Algorithms.Lean.Matroid.exists_disjoint_isBase_iff M (Set.toFinite M.E) k).mpr hpack
  refine ⟨fun i => (Set.toFinite (B i)).toFinset, fun i => ?_, fun i j hij => ?_⟩
  · set Ti := (Set.toFinite (B i)).toFinset
    have hcard : Ti.card = n - 1 := by
      have hc := (hB i).encard_eq_eRank
      rw [hRank, ← (Set.toFinite (B i)).coe_toFinset, Set.encard_coe_eq_coe_finsetCard] at hc
      exact_mod_cast hc
    have hrk : n - multiCompCount G Ti = Ti.card := by
      have hr := (hB i).indep.eRk_eq_encard
      rw [← (Set.toFinite (B i)).coe_toFinset, multiCycleMatroid_eRk,
        Set.encard_coe_eq_coe_finsetCard] at hr
      exact_mod_cast hr
    have hle := multiCompCount_le G Ti
    exact ⟨show Ti.card + multiCompCount G Ti = n by omega,
      show multiCompCount G Ti = 1 by omega⟩
  · rw [← Finset.disjoint_coe, Set.Finite.coe_toFinset, Set.Finite.coe_toFinset]
    exact hdisj hij

/-- Multigraph Nash-Williams–Tutte spanning-tree packing theorem (1961, `1 ≤ n`), powering the
doubled-multigraph `2G` construction in Jaeger's `8`-flow theorem. -/
theorem nash_williams_tutte_tree_packing_iff {n m : ℕ} (hn : 1 ≤ n)
    (G : FinLoopMultigraph n m) (k : ℕ) :
    HasDisjointSpanningTrees G k ↔
      ∀ P : Finset (Finset (Fin n)), IsFinVertPartition n P →
        k * (P.card - 1) ≤ crossMultiEdgeCount G P := by
  constructor
  · rintro ⟨T, hT, hdisj⟩ P hP
    have hsum_le : ∑ i : Fin k, (T i ∩ crossMultiEdgeSet G P).card ≤ crossMultiEdgeCount G P := by
      unfold crossMultiEdgeCount
      rw [← Finset.card_biUnion]
      · refine Finset.card_le_card fun e he => ?_
        rcases Finset.mem_biUnion.mp he with ⟨_, _, hi⟩
        exact (Finset.mem_inter.mp hi).right
      · exact fun i _ j _ hij =>
          Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left (hdisj i j hij)
    calc
      k * (P.card - 1) = ∑ _i : Fin k, (P.card - 1) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      _ ≤ ∑ i : Fin k, (T i ∩ crossMultiEdgeSet G P).card :=
        Finset.sum_le_sum fun i _ => tree_cross_ge_of_partition (hT i) hP
      _ ≤ crossMultiEdgeCount G P := hsum_le
  · intro hpart
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
    · refine hasDisjointSpanningTrees_of_comp_bound hn hk G fun A => ?_
      rcases compPartition_spec G A with ⟨hPpart, hPcard, hcross_sub⟩
      exact hPcard ▸ le_trans (hpart _ hPpart) (Finset.card_le_card hcross_sub)

/-- Every `2 k`-edge-connected multigraph on `n ≥ 1` vertices has `k` pairwise edge-disjoint
spanning trees. -/
theorem spanning_trees_of_two_mul_edgeConn {n m : ℕ} (hn : 1 ≤ n)
    (G : FinLoopMultigraph n m) {k : ℕ} (hc : IsMultiKEdgeConn G (2 * k)) :
    HasDisjointSpanningTrees G k := by
  rw [nash_williams_tutte_tree_packing_iff hn G k]
  intro P hP
  by_cases hP1 : P.card ≤ 1
  · rw [show P.card - 1 = 0 by omega, Nat.mul_zero]
    exact Nat.zero_le _
  · rcases hP with ⟨hPne, hPdisj, hPcov⟩
    have hge : ∀ B ∈ P, 2 * k ≤ cutMultiEdgeCount G B := fun B hB =>
      hc B (hPne B hB) fun hBuniv => by
        have hcard_er := Finset.card_erase_of_mem hB
        rcases Finset.card_pos.mp (by omega : 0 < (P.erase B).card) with ⟨B', hB'⟩
        rcases hPne B' (Finset.mem_erase.mp hB').right with ⟨v, hvB'⟩
        exact Finset.disjoint_left.mp
          (hPdisj B hB B' (Finset.mem_erase.mp hB').right (Finset.mem_erase.mp hB').left.symm)
          (hBuniv.symm ▸ Finset.mem_univ v) hvB'
    have hsum_cut : P.card * (2 * k) ≤ ∑ B ∈ P, cutMultiEdgeCount G B := by
      simpa only [Finset.sum_const, smul_eq_mul] using Finset.sum_le_sum hge
    have hdouble := sum_cutMultiEdgeCount_eq_two_mul_cross G ⟨hPne, hPdisj, hPcov⟩
    have h1 : 2 * (k * (P.card - 1)) ≤ P.card * (2 * k) :=
      (by ring : 2 * (k * (P.card - 1)) = (P.card - 1) * (2 * k)) ▸
        Nat.mul_le_mul_right _ (Nat.sub_le P.card 1)
    omega

/-! ### 2. Jaeger's `4`-flow and universal `8`-flow theorems -/

/-- F. Jaeger's `4`-flow theorem (1976): every `4`-edge-connected multigraph admits both a
nowhere-zero `ZMod 2 × ZMod 2` flow and a nowhere-zero integer `4`-flow. -/
theorem jaeger_four_flow_theorem {n m : ℕ} (G : FinLoopMultigraph n m)
    (hconn : IsMultiKEdgeConn G 4) :
    HasNowhereZeroGroupFlow G (ZMod 2 × ZMod 2) ∧ HasNowhereZeroIntFlow G 4 := by
  have hgrp : HasNowhereZeroGroupFlow G (ZMod 2 × ZMod 2) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨fun e => Fin.elim0 (G.tail e), fun v => Fin.elim0 v, fun e => Fin.elim0 (G.tail e)⟩
    · rcases spanning_trees_of_two_mul_edgeConn hn G (k := 2) hconn with ⟨T, hT, hdisj⟩
      rcases exists_cotree_zmod2_flow (hT 0) with ⟨φ₀, hK₀, hnz₀⟩
      rcases exists_cotree_zmod2_flow (hT 1) with ⟨φ₁, hK₁, hnz₁⟩
      refine ⟨fun e => (φ₀ e, φ₁ e), isKirchhoffFlow_prod hK₀ hK₁, fun e h0 => ?_⟩
      by_cases he0 : e ∈ T 0
      · have he1 : e ∉ T 1 := Finset.disjoint_left.mp (hdisj 0 1 (by decide)) he0
        exact absurd ((congrArg Prod.snd h0).symm.trans (hnz₁ e he1)) (by decide)
      · exact absurd ((congrArg Prod.fst h0).symm.trans (hnz₀ e he0)) (by decide)
  exact ⟨hgrp, exists_int_four_flow_of_zmod2_prod hgrp⟩

/-- F. Jaeger's universal `8`-flow theorem (1979): a finite multigraph admits a nowhere-zero
`8`-flow (equivalently a `(ZMod 2)^3`-flow) if and only if it is bridgeless. -/
theorem jaeger_eight_flow_iff_bridgeless {n m : ℕ} (G : FinLoopMultigraph n m) :
    (IsBridgelessMulti G ↔ HasNowhereZeroGroupFlow G (ZMod 2 × ZMod 2 × ZMod 2)) ∧
      (IsBridgelessMulti G ↔ HasNowhereZeroIntFlow G 8) := by
  have h3conn : ∀ {n' m' : ℕ}, 1 ≤ n' → ∀ (H : FinLoopMultigraph n' m'),
      IsMultiKEdgeConn H 3 → HasNowhereZeroGroupFlow H Z2Cube := fun hn' H hconn => by
    have hconn2 : IsMultiKEdgeConn (doubleMulti H) (2 * 3) := fun S hSne hSuniv => by
      rw [cutMultiEdgeCount_doubleMulti]
      have := hconn S hSne hSuniv
      omega
    exact jaeger_eight_flow_of_double_trees H (spanning_trees_of_two_mul_edgeConn hn' _ hconn2)
  have h1 : IsBridgelessMulti G → HasNowhereZeroGroupFlow G Z2Cube :=
    fun hbr => jaeger_eight_flow_strong_ind h3conn (n + m) G le_rfl hbr
  have h2 : HasNowhereZeroGroupFlow G Z2Cube → IsBridgelessMulti G :=
    (nowhereZeroFlow_flip_and_not_bridge G ∅ Z2Cube 8).right.right
  have h3 : HasNowhereZeroIntFlow G 8 → IsBridgelessMulti G := fun ⟨φ, hK, hbd⟩ =>
    (nowhereZeroFlow_flip_and_not_bridge G ∅ ℤ 8).right.right
      ⟨φ, hK, fun e h0 => absurd (h0 ▸ (hbd e).left) (by decide)⟩
  exact ⟨⟨h1, h2⟩, ⟨fun hbr => exists_int_eight_flow_of_z2Cube (h1 hbr), h3⟩⟩

end Cslib.Combinatorics.SimpleGraph.JaegerFlowsAndTwoFactors
