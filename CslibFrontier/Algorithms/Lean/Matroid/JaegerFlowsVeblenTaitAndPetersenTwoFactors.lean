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
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.JaegerFlowsVeblenTaitAndPetersenTwoFactors.Internal.EightFlowReduction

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
    IsMultiForest G F ↔ ∀ e ∈ F, ¬ MultiEdgeConn G (F.erase e) (G.tail e) (G.head e) :=
  ⟨fun hF _ he => isMultiForest_acyclic hF he,
   Finset.induction_on F (fun _ => by simp [IsMultiForest, multiCompCount_empty])
     fun e s he ih hacyc => (isMultiForest_insert_iff G he).mpr
       ⟨ih fun e' he' hc => hacyc e' (Finset.mem_insert_of_mem he')
           (multiEdgeConn_mono (Finset.erase_subset_erase e' (Finset.subset_insert e s)) hc),
         by simpa only [Finset.erase_insert he] using hacyc e (Finset.mem_insert_self e s)⟩⟩

private theorem multiEdgeConn_iff_fromEdgeSet_reachable {n m : ℕ} (G : FinLoopMultigraph n m)
    (F : Finset (Fin m)) (u v : Fin n) :
    MultiEdgeConn G F u v ↔
      (SimpleGraph.fromEdgeSet
        ((fun e : Fin m => s(G.tail e, G.head e)) '' (F : Set (Fin m)))).Reachable u v :=
  ⟨multiEdgeConn_ind (fun _ => .rfl) fun {x w y} ih ⟨e, he, hend⟩ =>
      if hwy : w = y then hwy ▸ ih else
        ih.trans (SimpleGraph.Adj.reachable (by
          rw [SimpleGraph.fromEdgeSet_adj]
          exact ⟨⟨e, he, Sym2.eq_iff.mpr hend⟩, hwy⟩)),
   fun ⟨p⟩ => p.rec (multiEdgeConn_refl G F _) fun {a b c} hadj _ ih =>
      let ⟨⟨e, he, hs⟩, _⟩ := (SimpleGraph.fromEdgeSet_adj _).mp hadj
      multiEdgeConn_trans (multiEdgeConn_of_adj ⟨e, he, Sym2.eq_iff.mp hs⟩) ih⟩

private theorem multiCycleMatroid_eRk {n m : ℕ} (G : FinLoopMultigraph n m)
    (F : Finset (Fin m)) :
    ((cycleMatroid (⊤ : SimpleGraph (Fin n))).comapOn Set.univ
        (fun e : Fin m => s(G.tail e, G.head e))).eRk (F : Set (Fin m)) =
      ((n - multiCompCount G F : ℕ) : ℕ∞) := by
  rw [Matroid.comapOn, Matroid.restrict_eRk_eq _ (Set.subset_univ _), Matroid.eRk_comap,
    cycleMatroid_eRk, inf_top_eq, Nat.card_fin]
  refine congrArg (fun c : ℕ => ((n - c : ℕ) : ℕ∞)) ?_
  rw [multiCompCount_eq_card_compReps, ← Fintype.card_coe (compReps G F),
    ← Nat.card_eq_fintype_card]
  exact Nat.card_congr <| Equiv.ofBijective
    (SimpleGraph.ConnectedComponent.lift
      (fun v => ⟨multiCompRep G F v, multiCompRep_mem_compReps G F v⟩)
      fun u v p _ => Subtype.ext (multiCompRep_eq_of_conn
        ((multiEdgeConn_iff_fromEdgeSet_reachable G F u v).mpr ⟨p⟩)))
    ⟨SimpleGraph.ConnectedComponent.ind₂ fun u v h => SimpleGraph.ConnectedComponent.sound
        ((multiEdgeConn_iff_fromEdgeSet_reachable G F u v).mp
          (multiCompRep_eq_iff.mp (congrArg Subtype.val h))),
     fun ⟨r, hr⟩ => ⟨SimpleGraph.connectedComponentMk _ r, Subtype.ext (mem_compReps_iff.mp hr)⟩⟩

private theorem hasDisjointSpanningTrees_of_comp_bound {n m k : ℕ} (hn : 1 ≤ n) (hk : 0 < k)
    (G : FinLoopMultigraph n m)
    (hcut : ∀ A : Finset (Fin m), k * (multiCompCount G A - 1) ≤ (Finset.univ \ A).card) :
    HasDisjointSpanningTrees G k := by
  let M : Matroid (Fin m) :=
    (cycleMatroid (⊤ : SimpleGraph (Fin n))).comapOn Set.univ (fun e => s(G.tail e, G.head e))
  have huniv_one : multiCompCount G Finset.univ = 1 := by
    have h0 := Nat.mul_eq_zero.mp (Nat.eq_zero_of_le_zero
      (by simpa only [Finset.sdiff_self, Finset.card_empty] using hcut Finset.univ))
    have := multiCompCount_pos hn G Finset.univ
    omega
  have hRank : M.eRank = ((n - 1 : ℕ) : ℕ∞) := by
    rw [Matroid.eRank_def, Matroid.comapOn_ground_eq, ← Finset.coe_univ, multiCycleMatroid_eRk,
      huniv_one]
  have hpk : ∀ T ⊆ M.E, (k : ℕ∞) * M.eRank ≤ (M.E \ T).encard + (k : ℕ∞) * M.eRk T := fun T _ => by
    let A := (Set.toFinite T).toFinset
    have hTA : T = (A : Set (Fin m)) := (Set.toFinite T).coe_toFinset.symm
    rw [hRank, Matroid.comapOn_ground_eq, hTA, ← Finset.coe_univ, ← Finset.coe_sdiff,
      Set.encard_coe_eq_coe_finsetCard, multiCycleMatroid_eRk]
    have := multiCompCount_pos hn G A
    have := multiCompCount_le G A
    have := hcut A
    norm_cast
    rw [show n - 1 = (multiCompCount G A - 1) + (n - multiCompCount G A) by omega, Nat.mul_add]
    omega
  obtain ⟨B, hB, hdisj⟩ :=
    (Cslib.Algorithms.Lean.Matroid.exists_disjoint_isBase_iff M (Set.toFinite M.E) k).mpr hpk
  refine ⟨fun i => (Set.toFinite (B i)).toFinset, fun i => ?_, fun i j hij =>
    by simpa only [← Finset.disjoint_coe, Set.Finite.coe_toFinset] using hdisj hij⟩
  set Ti := (Set.toFinite (B i)).toFinset
  have hBi : B i = (Ti : Set (Fin m)) := (Set.toFinite (B i)).coe_toFinset.symm
  have hcard : Ti.card = n - 1 := by
    simpa only [hRank, hBi, Set.encard_coe_eq_coe_finsetCard, Nat.cast_inj] using
      (hB i).encard_eq_eRank
  have hrk : n - multiCompCount G Ti = Ti.card := by
    simpa only [M, hBi, multiCycleMatroid_eRk, Set.encard_coe_eq_coe_finsetCard, Nat.cast_inj] using
      (hB i).indep.eRk_eq_encard
  have := multiCompCount_le G Ti
  exact ⟨show Ti.card + multiCompCount G Ti = n by omega, show multiCompCount G Ti = 1 by omega⟩

/-- Multigraph Nash-Williams–Tutte spanning-tree packing theorem (1961, `1 ≤ n`), powering the
doubled-multigraph `2G` construction in Jaeger's `8`-flow theorem. -/
theorem nash_williams_tutte_tree_packing_iff {n m : ℕ} (hn : 1 ≤ n)
    (G : FinLoopMultigraph n m) (k : ℕ) :
    HasDisjointSpanningTrees G k ↔
      ∀ P : Finset (Finset (Fin n)), IsFinVertPartition n P →
        k * (P.card - 1) ≤ crossMultiEdgeCount G P :=
  ⟨fun ⟨T, hT, hdisj⟩ P hP => calc
    k * (P.card - 1) = ∑ _i : Fin k, (P.card - 1) := by simp
    _ ≤ ∑ i : Fin k, (T i ∩ crossMultiEdgeSet G P).card :=
      Finset.sum_le_sum fun i _ => tree_cross_ge_of_partition (hT i) hP
    _ = (Finset.univ.biUnion fun i => T i ∩ crossMultiEdgeSet G P).card :=
      (Finset.card_biUnion fun i _ j _ hij =>
        Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left (hdisj i j hij)).symm
    _ ≤ crossMultiEdgeCount G P :=
      Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ => Finset.inter_subset_right),
   fun hpart => (Nat.eq_zero_or_pos k).elim
     (fun hk => hk ▸ ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩)
     fun hk => hasDisjointSpanningTrees_of_comp_bound hn hk G fun A =>
       let ⟨hPpart, hPcard, hcross_sub⟩ := compPartition_spec G A
       hPcard ▸ (hpart _ hPpart).trans (Finset.card_le_card hcross_sub)⟩

/-- Every `2 k`-edge-connected multigraph on `n ≥ 1` vertices has `k` pairwise edge-disjoint
spanning trees. -/
theorem spanning_trees_of_two_mul_edgeConn {n m : ℕ} (hn : 1 ≤ n)
    (G : FinLoopMultigraph n m) {k : ℕ} (hc : IsMultiKEdgeConn G (2 * k)) :
    HasDisjointSpanningTrees G k :=
  (nash_williams_tutte_tree_packing_iff hn G k).mpr fun P ⟨hPne, hPdisj, hPcov⟩ =>
    if hP1 : P.card ≤ 1 then by simp [Nat.sub_eq_zero_of_le hP1] else by
      have hsum_cut : P.card * (2 * k) ≤ ∑ B ∈ P, cutMultiEdgeCount G B := by
        simpa only [Finset.sum_const, smul_eq_mul] using Finset.sum_le_sum fun B hB =>
          hc B (hPne B hB) fun hBuniv =>
            let ⟨B', hB'P, hne⟩ := Finset.exists_mem_ne (by omega : 1 < P.card) B
            let ⟨v, hvB'⟩ := hPne B' hB'P
            Finset.disjoint_left.mp (hPdisj B hB B' hB'P hne.symm)
              (hBuniv.symm ▸ Finset.mem_univ v) hvB'
      have := sum_cutMultiEdgeCount_eq_two_mul_cross G ⟨hPne, hPdisj, hPcov⟩
      have : 2 * (k * (P.card - 1)) ≤ P.card * (2 * k) :=
        ((Nat.mul_assoc 2 k _).symm.trans (Nat.mul_comm _ _)).trans_le
          (Nat.mul_le_mul_right _ (Nat.sub_le P.card 1))
      omega

/-! ### 2. Jaeger's `4`-flow and universal `8`-flow theorems -/

/-- F. Jaeger's `4`-flow theorem (1976): every `4`-edge-connected multigraph admits both a
nowhere-zero `ZMod 2 × ZMod 2` flow and a nowhere-zero integer `4`-flow. -/
theorem jaeger_four_flow_theorem {n m : ℕ} (G : FinLoopMultigraph n m)
    (hconn : IsMultiKEdgeConn G 4) :
    HasNowhereZeroGroupFlow G (ZMod 2 × ZMod 2) ∧ HasNowhereZeroIntFlow G 4 :=
  have hgrp : HasNowhereZeroGroupFlow G (ZMod 2 × ZMod 2) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨fun e => (G.tail e).elim0, fun v => v.elim0, fun e => (G.tail e).elim0⟩
    · obtain ⟨T, hT, hdisj⟩ := spanning_trees_of_two_mul_edgeConn hn G (k := 2) hconn
      obtain ⟨φ₀, hK₀, hnz₀⟩ := exists_cotree_zmod2_flow (hT 0)
      obtain ⟨φ₁, hK₁, hnz₁⟩ := exists_cotree_zmod2_flow (hT 1)
      exact ⟨fun e => (φ₀ e, φ₁ e), isKirchhoffFlow_prod hK₀ hK₁, fun e h0 =>
        if he0 : e ∈ T 0 then absurd ((congrArg Prod.snd h0).symm.trans
          (hnz₁ e (Finset.disjoint_left.mp (hdisj 0 1 (by decide)) he0))) (by decide)
        else absurd ((congrArg Prod.fst h0).symm.trans (hnz₀ e he0)) (by decide)⟩
  ⟨hgrp, exists_int_four_flow_of_zmod2_prod hgrp⟩

/-- F. Jaeger's universal `8`-flow theorem (1979): a finite multigraph admits a nowhere-zero
`8`-flow (equivalently a `(ZMod 2)^3`-flow) if and only if it is bridgeless. -/
theorem jaeger_eight_flow_iff_bridgeless {n m : ℕ} (G : FinLoopMultigraph n m) :
    (IsBridgelessMulti G ↔ HasNowhereZeroGroupFlow G (ZMod 2 × ZMod 2 × ZMod 2)) ∧
      (IsBridgelessMulti G ↔ HasNowhereZeroIntFlow G 8) :=
  let h1 : IsBridgelessMulti G → HasNowhereZeroGroupFlow G Z2Cube :=
    jaeger_eight_flow_strong_ind (fun hn' H hconn =>
      jaeger_eight_flow_of_double_trees H <|
        spanning_trees_of_two_mul_edgeConn hn' _ fun S hne hu =>
          (cutMultiEdgeCount_doubleMulti H S).symm ▸ Nat.mul_le_mul_left 2 (hconn S hne hu))
      (n + m) G le_rfl
  ⟨⟨h1, (nowhereZeroFlow_flip_and_not_bridge G ∅ Z2Cube 8).2.2⟩,
   ⟨fun hbr => exists_int_eight_flow_of_z2Cube (h1 hbr), fun ⟨φ, hK, hbd⟩ =>
     (nowhereZeroFlow_flip_and_not_bridge G ∅ ℤ 8).2.2
       ⟨φ, hK, fun e h0 => absurd (h0 ▸ (hbd e).1) (by decide)⟩⟩⟩

end Cslib.Combinatorics.SimpleGraph.JaegerFlowsAndTwoFactors
