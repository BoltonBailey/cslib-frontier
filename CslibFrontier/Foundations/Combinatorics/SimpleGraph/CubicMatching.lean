/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TutteBerge
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# `7/8` vertex-coverage matchings in `3`-regular simple graphs

From the Tutte–Berge deficiency formula
`Cslib.ForMathlib.SimpleGraph.exists_isMatching_ncard_verts_add_ncard_oddComponents_eq`, every
finite `3`-regular simple graph has a matching covering at least `7/8` of its vertices: in the
Tutte–Berge maximizer `U`, any odd component `C` of `G - U` with a single boundary edge to `U`
satisfies `3 |C| - 1 ≤ |C| (|C| - 1)` with `|C|` odd, forcing `|C| ≥ 5`.

## Main results

* `SimpleGraph.exists_isMatching_mul_eight_ge`: every finite `3`-regular simple graph admits a
  matching `M` with `7 * Nat.card V ≤ 8 * M.verts.ncard`.
-/

public section

/-! ### `7/8` vertex-coverage matchings in `3`-regular simple graphs -/

namespace SimpleGraph

open Cslib.ForMathlib.SimpleGraph (exists_isMatching_ncard_verts_add_ncard_oddComponents_eq)

private theorem sum_adj_even_and_le {V : Type*} (H : SimpleGraph V)
    [DecidableRel H.Adj] (A : Finset V) :
    Even (∑ v ∈ A, ∑ w ∈ A, if H.Adj v w then 1 else 0) ∧
      (∑ v ∈ A, ∑ w ∈ A, if H.Adj v w then 1 else 0) ≤ A.card * (A.card - 1) := by
  classical
  induction A using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha, H.loopless.irrefl, ↓reduceIte, zero_add,
      Finset.sum_add_distrib, Finset.card_insert_of_notMem ha, Nat.add_sub_cancel]
    rw [Finset.sum_congr rfl fun _ _ => if_congr (H.adj_comm _ _) rfl rfl,
      ← add_assoc, ← two_mul]
    have hle : ∑ x ∈ s, (if H.Adj x a then 1 else 0) ≤ s.card :=
      Finset.card_filter (H.Adj · a) s ▸ Finset.card_filter_le s _
    have hbound : 2 * s.card + s.card * (s.card - 1) = (s.card + 1) * s.card :=
      Nat.casesOn s.card rfl fun n => by simp [Nat.add_mul, Nat.mul_add]; omega
    exact ⟨(even_two_mul _).add ih.1, by omega⟩

/-- **Every finite `3`-regular simple graph has a matching covering at least `7/8` of its
vertices.** In the Tutte–Berge maximizer `U`, every odd component `C` of `G - U` has an odd number
`b_C`
of edges to `U`; when `b_C = 1`, `3 |C| - 1 ≤ |C| (|C| - 1)` with `|C|` odd forces `|C| ≥ 5`. Thus
`q₁ + 3 q₃ ≤ 3 |U|` and `|U| + 5 q₁ + q₃ ≤ |V|`, giving `8 (q₁ + q₃ - |U|) ≤ |V|`. -/
theorem exists_isMatching_mul_eight_ge {V : Type*} [Finite V] (H : SimpleGraph V)
    (h3 : ∀ v : V, (H.neighborSet v).ncard = 3) :
    ∃ M : H.Subgraph, M.IsMatching ∧ 7 * Nat.card V ≤ 8 * M.verts.ncard := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨M, U, hM, hTB⟩ := exists_isMatching_ncard_verts_add_ncard_oddComponents_eq H
  refine ⟨M, hM, ?_⟩
  set G' := ((⊤ : H.Subgraph).deleteVerts U).coe
  set OddC := G'.oddComponents
  have := Fintype.ofFinite OddC
  let Ufin : Finset V := U.toFinset
  let S (c : OddC) : Finset V := (Subtype.val '' c.val.supp).toFinset
  have hS_mem (c : OddC) (v : V) :
      v ∈ S c ↔ ∃ hv : v ∉ U, G'.connectedComponentMk ⟨v, trivial, hv⟩ = c.val := by
    simp only [S, Set.mem_toFinset, Set.mem_image, ConnectedComponent.mem_supp_iff]
    exact ⟨fun ⟨x, hx, hxv⟩ => hxv ▸ ⟨x.property.2, hx⟩,
      fun ⟨hv, hc⟩ => ⟨⟨v, trivial, hv⟩, hc, rfl⟩⟩
  have hS_disj_U (c : OddC) : Disjoint (S c) Ufin :=
    Finset.disjoint_left.mpr fun v hv hvU => ((hS_mem c v).mp hv).1 (Set.mem_toFinset.mp hvU)
  have hS_disj : ((Finset.univ : Finset OddC) : Set OddC).PairwiseDisjoint S :=
    fun c₁ _ c₂ _ hne => Finset.disjoint_left.mpr fun v hv₁ hv₂ =>
      hne <| Subtype.ext <| ((hS_mem c₁ v).mp hv₁).2.symm.trans ((hS_mem c₂ v).mp hv₂).2
  have hdeg_v (v : V) : (∑ w : V, if H.Adj v w then 1 else 0) = 3 := by
    simpa only [← Finset.card_filter, ← Set.ncard_coe_finset, Finset.coe_filter,
      Finset.mem_univ, true_and, neighborSet] using h3 v
  let cut (c : OddC) : ℕ := ∑ v ∈ S c, ∑ u ∈ Ufin, if H.Adj v u then 1 else 0
  have hpt (c : OddC) : 8 ≤ (S c).card + 3 • cut c := by
    have hsum : 3 * (S c).card =
        (∑ v ∈ S c, ∑ w ∈ S c, if H.Adj v w then 1 else 0) + cut c := by
      rw [← Finset.sum_add_distrib, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [← Finset.sum_union (hS_disj_U c), ← hdeg_v v]
      refine (Finset.sum_subset (Finset.subset_univ _) fun w _ hw =>
        ite_eq_right_iff.mpr fun hadj => ?_).symm
      simp only [Finset.mem_union, Ufin, Set.mem_toFinset, not_or] at hw
      let ⟨hvU, hvc⟩ := (hS_mem c v).mp hv
      exact (hw.1 <| (hS_mem c w).mpr ⟨hw.2, (ConnectedComponent.connectedComponentMk_eq_of_adj
        (Subgraph.Adj.coe (Subgraph.deleteVerts_adj.mpr
          ⟨trivial, hvU, trivial, hw.2, hadj⟩))).symm.trans hvc⟩).elim
    obtain ⟨k, hk⟩ : Odd (S c).card := by
      rw [← Set.ncard_eq_toFinset_card', Set.ncard_image_of_injective _ Subtype.val_injective]
      exact c.property
    obtain ⟨⟨m, hm⟩, hle⟩ := sum_adj_even_and_le H (S c)
    rw [hk] at hsum hle
    rcases k with _ | _ | k <;> simp only [smul_eq_mul] <;> omega
  have hcut_tot : ∑ c : OddC, cut c ≤ 3 * U.ncard := by
    calc ∑ c : OddC, cut c
        = ∑ v ∈ Finset.univ.biUnion S, ∑ u ∈ Ufin, if H.Adj v u then 1 else 0 :=
          (Finset.sum_biUnion hS_disj).symm
      _ ≤ ∑ v : V, ∑ u ∈ Ufin, if H.Adj v u then 1 else 0 :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      _ = ∑ u ∈ Ufin, 3 := Finset.sum_comm.trans <| Finset.sum_congr rfl fun u _ =>
          (Finset.sum_congr rfl fun _ _ => if_congr (H.adj_comm _ _) rfl rfl).trans (hdeg_v u)
      _ = 3 * U.ncard := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm, ← Set.ncard_eq_toFinset_card']
  have hvert_tot : U.ncard + ∑ c : OddC, (S c).card ≤ Nat.card V := by
    rw [Set.ncard_eq_toFinset_card', ← Finset.card_biUnion hS_disj, ← Finset.card_union_of_disjoint
      ((Finset.disjoint_biUnion_right _ _ _).2 fun c _ => (hS_disj_U c).symm),
      Nat.card_eq_fintype_card]
    exact Finset.card_le_univ _
  have hq := Finset.card_nsmul_le_sum Finset.univ _ 8 fun c _ => hpt c
  rw [Finset.card_univ, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Finset.sum_add_distrib,
    Finset.sum_nsmul, smul_eq_mul, smul_eq_mul] at hq
  omega

end SimpleGraph
