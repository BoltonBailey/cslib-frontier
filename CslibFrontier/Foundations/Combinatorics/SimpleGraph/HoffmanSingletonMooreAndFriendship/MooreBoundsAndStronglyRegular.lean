/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Rat.Defs

import CslibFrontier.Tactic.FinsetCard
import Mathlib.Algebra.Ring.Fin
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Moore Bounds, Strongly Regular Graphs, and Bose–Mesner Algebra

Pure-Mathlib, strictly zero-`Real` (`assert_not_exists Real`) foundations for diameter-`d` Moore
bounds and strongly regular graphs `SRG(v, k, λ, μ)`.

## Main definitions

* `Cslib.Combinatorics.MooreAndFriendship.mooreBound`: vertex upper bound
  `1 + k * ∑ i ∈ Finset.range d, (k - 1) ^ i` for maximum degree `k` and radius `d`.
* `Cslib.Combinatorics.MooreAndFriendship.commonNeighborCard`: cardinality of common neighbors of
  two vertices.
* `Cslib.Combinatorics.MooreAndFriendship.IsStronglyRegular`: strongly regular graph predicate
  `SRG(v, k, lam, mu)`.
* `Cslib.Combinatorics.MooreAndFriendship.srgDiscriminant`,
  `Cslib.Combinatorics.MooreAndFriendship.srgTraceOrth`: discriminant and `1^⊥`-restricted trace of
  the shifted adjacency operator `2 A + (μ - λ) I`.

## Main results

* `Cslib.Combinatorics.MooreAndFriendship.mooreBound_two`,
  `Cslib.Combinatorics.MooreAndFriendship.card_le_mooreBound_of_forall_edist_le`,
  `Cslib.Combinatorics.MooreAndFriendship.card_le_sq_add_one_of_forall_edist_le_two`,
  `Cslib.Combinatorics.MooreAndFriendship.card_cycleGraph_odd_eq_mooreBound`: general and
  diameter-`2` Moore bounds together with sharpness on odd cycles `C_{2d + 1}`.
* `Cslib.Combinatorics.MooreAndFriendship.IsStronglyRegular.degree_mul_eq_and_compl`: rectangular
  double-counting identity, inclusion–exclusion inequalities, and complement `SRG` parameters.
* `Cslib.Combinatorics.MooreAndFriendship.IsStronglyRegular.adjMatrix_sq_eq`: all-`CommRing`
  Bose–Mesner quadratic identity `A² = (k - μ) I + (λ - μ) A + μ J`.

## Implementation notes

* The general Moore bound counts vertices reachable from a root `r` by shortest walks, indexing
  each non-root vertex by the terminal directed dart `(u, v)` of a shortest walk; non-backtracking
  darts at depth `i` have size at most `k * (k - 1) ^ i`.
* Shared `protected` helpers (`commonNeighborCard_eq_card_inter`,
  `IsStronglyRegular.exists_adj_and_nonadj`, `one_le_degree_of_adj`,
  `degree_add_one_lt_card_of_nonadj`, and the rational Bose–Mesner all-ones matrix identities
  `adjMatrix_row_sum`, `adjMatrix_mul_ones`, `ones_mul_adjMatrix`, `ones_mul_ones`) keep downstream
  spectral, Krein, conference, Hoffman–Singleton, and friendship proofs concise and free of
  repeated matrix-entry boilerplate.

## References

* C. Godsil and G. Royle, *Algebraic Graph Theory* [GodsilRoyle2001].
* A. J. Hoffman and R. R. Singleton, *On Moore graphs with diameters 2 and 3* (1960).
-/

assert_not_exists Real

public section

namespace Cslib.Combinatorics.MooreAndFriendship

open scoped BigOperators Matrix

universe u

/-! ### 1. General diameter-`d` and diameter-`2` Moore bounds -/

/-- The Moore vertex-count upper bound `1 + k * ∑_{i < d} (k - 1) ^ i` for graphs of maximum
degree at most `k` and radius at most `d`. -/
@[expose] def mooreBound (k d : ℕ) : ℕ :=
  1 + k * ∑ i ∈ Finset.range d, (k - 1) ^ i

/-- At diameter `d = 2`, the Moore bound equals `k ^ 2 + 1`. -/
@[simp] theorem mooreBound_two (k : ℕ) : mooreBound k 2 = k ^ 2 + 1 := by
  cases k with
  | zero => decide
  | succ k =>
    simp only [mooreBound, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero,
      pow_one, Nat.add_sub_cancel]
    ring

private def nonBacktrackDarts {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : V) : ℕ → Finset (V × V)
  | 0 => (G.neighborFinset r).image fun v => (r, v)
  | i + 1 => (nonBacktrackDarts G r i).biUnion fun e =>
      ((G.neighborFinset e.snd).erase e.fst).image fun w => (e.snd, w)

private theorem card_nonBacktrackDarts_le {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : V) {k : ℕ} (hdeg : ∀ v : V, G.degree v ≤ k) :
    ∀ i : ℕ, (nonBacktrackDarts G r i).card ≤ k * (k - 1) ^ i
  | 0 => by
    simp only [nonBacktrackDarts, pow_zero, mul_one]
    exact Finset.card_image_le.trans ((G.card_neighborFinset_eq_degree r).trans_le (hdeg r))
  | i + 1 => by
    have hstep : ∀ e ∈ nonBacktrackDarts G r i,
        (((G.neighborFinset e.snd).erase e.fst).image fun w => (e.snd, w)).card ≤ k - 1 := by
      intro e he
      have hadj : G.Adj e.fst e.snd := by
        cases i <;> simp only [nonBacktrackDarts, Finset.mem_biUnion, Finset.mem_image,
          Finset.mem_erase, SimpleGraph.mem_neighborFinset] at he
        · obtain ⟨_, hv, rfl⟩ := he
          exact hv
        · obtain ⟨_, _, _, ⟨_, hw⟩, rfl⟩ := he
          exact hw
      refine Finset.card_image_le.trans ?_
      rw [Finset.card_erase_of_mem ((G.mem_neighborFinset ..).mpr hadj.symm),
        G.card_neighborFinset_eq_degree]
      exact Nat.sub_le_sub_right (hdeg e.snd) 1
    calc
      (nonBacktrackDarts G r (i + 1)).card
        ≤ ∑ _e ∈ nonBacktrackDarts G r i, (k - 1) :=
          Finset.card_biUnion_le.trans (Finset.sum_le_sum hstep)
      _ ≤ (k * (k - 1) ^ i) * (k - 1) := by
          rw [Finset.sum_const, smul_eq_mul]
          exact Nat.mul_le_mul_right _ (card_nonBacktrackDarts_le G r hdeg i)
      _ = k * (k - 1) ^ (i + 1) := by rw [mul_assoc, ← pow_succ]

private theorem mem_nonBacktrackDarts_of_shortest {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : V) :
    ∀ {v u : V} (hadj : G.Adj v u) (q : G.Walk u r),
      ((SimpleGraph.Walk.cons hadj q).length : ℕ∞) = G.edist v r →
      (u, v) ∈ nonBacktrackDarts G r q.length
  | v, _, hadj, .nil, _ =>
    Finset.mem_image.mpr ⟨v, (G.mem_neighborFinset ..).mpr hadj.symm, rfl⟩
  | v, u, hadj, @SimpleGraph.Walk.cons _ _ _ w _ hadj' q', hshort => by
    have hshort_u : ((SimpleGraph.Walk.cons hadj' q').length : ℕ∞) = G.edist u r := by
      refine le_antisymm ?_ (SimpleGraph.edist_le _)
      have htri : (1 : ℕ∞) + ((SimpleGraph.Walk.cons hadj' q').length : ℕ∞) ≤ 1 + G.edist u r := by
        simpa [SimpleGraph.edist_eq_one_iff_adj.mpr hadj, ← hshort, add_comm] using
          (G.edist_triangle (u := v) (v := u) (w := r))
      exact WithTop.le_of_add_le_add_left ENat.one_ne_top htri
    have hvne : v ≠ w := by
      rintro rfl
      have hle : ((SimpleGraph.Walk.cons hadj (.cons hadj' q')).length : ℕ∞) ≤ q'.length :=
        hshort.trans_le (SimpleGraph.edist_le q')
      simp only [SimpleGraph.Walk.length_cons, Nat.cast_le] at hle
      omega
    exact Finset.mem_biUnion.mpr ⟨(w, u), mem_nonBacktrackDarts_of_shortest G r hadj' q' hshort_u,
      Finset.mem_image.mpr
        ⟨v, Finset.mem_erase.mpr ⟨hvne, (G.mem_neighborFinset ..).mpr hadj.symm⟩, rfl⟩⟩

/-- **General diameter-`d` Moore bound:** if every vertex has degree at most `k` and lies within
extended distance `d` of some root `r`, then `Fintype.card V ≤ mooreBound k d`. -/
theorem card_le_mooreBound_of_forall_edist_le {V : Type u} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k d : ℕ} (r : V)
    (hdeg : ∀ v : V, G.degree v ≤ k) (hdist : ∀ v : V, G.edist r v ≤ d) :
    Fintype.card V ≤ mooreBound k d := by
  classical
  let S : Finset V := (Finset.range d).biUnion fun i => (nonBacktrackDarts G r i).image Prod.snd
  have hcov : (Finset.univ : Finset V) ⊆ insert r S := by
    intro v _
    have hvr : G.edist v r ≤ d := SimpleGraph.edist_comm.trans_le (hdist v)
    obtain ⟨p, hp⟩ :=
      SimpleGraph.exists_walk_of_edist_ne_top (ne_top_of_le_ne_top (ENat.natCast_ne_top d) hvr)
    have hplen : p.length ≤ d := Nat.cast_le.mp (hp.trans_le hvr)
    cases p with
    | nil => exact Finset.mem_insert_self r _
    | @cons _ u _ hadj q =>
      simp only [SimpleGraph.Walk.length_cons] at hplen
      exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
        ⟨q.length, Finset.mem_range.mpr (by omega),
          Finset.mem_image.mpr ⟨(u, v), mem_nonBacktrackDarts_of_shortest G r hadj q hp, rfl⟩⟩)
  calc
    Fintype.card V ≤ (insert r S).card := Finset.card_univ.symm.trans_le (Finset.card_le_card hcov)
    _ ≤ 1 + S.card := (Finset.card_insert_le r S).trans_eq (add_comm S.card 1)
    _ ≤ 1 + ∑ i ∈ Finset.range d, k * (k - 1) ^ i :=
        Nat.add_le_add_left (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun i _ =>
          Finset.card_image_le.trans (card_nonBacktrackDarts_le G r hdeg i))) 1
    _ = mooreBound k d := by rw [mooreBound, Finset.mul_sum]

/-- **Diameter-`2` Moore bound:** if every vertex has degree at most `k`, and every vertex
lies within distance `2` of `r`, then `Fintype.card V ≤ k ^ 2 + 1`. -/
theorem card_le_sq_add_one_of_forall_edist_le_two {V : Type u} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (r : V)
    (hdeg : ∀ v : V, G.degree v ≤ k) (hdist : ∀ v : V, G.edist r v ≤ 2) :
    Fintype.card V ≤ k ^ 2 + 1 :=
  (card_le_mooreBound_of_forall_edist_le G r hdeg hdist).trans_eq (mooreBound_two k)

section OddCycle

open Fin.NatCast

private theorem cycleGraph_edist_natCast_le {d : ℕ} (hd : 1 ≤ d) (u : Fin (2 * d + 1)) :
    ∀ m : ℕ, (SimpleGraph.cycleGraph (2 * d + 1)).edist u (u + (m : Fin (2 * d + 1))) ≤ m
  | 0 => by simp
  | m + 1 => by
    have hadj : (SimpleGraph.cycleGraph (2 * d + 1)).Adj
        (u + (m : Fin (2 * d + 1))) (u + ((m + 1 : ℕ) : Fin (2 * d + 1))) := by
      rw [SimpleGraph.cycleGraph_adj']
      right
      have hstep : ((m + 1 : ℕ) : Fin (2 * d + 1)) = (m : Fin (2 * d + 1)) + 1 := by
        apply Fin.ext
        simp only [Fin.val_natCast, Fin.val_add, Fin.val_one', Nat.mod_add_mod, Nat.add_mod_mod]
      have hdiff : (u + ((m + 1 : ℕ) : Fin (2 * d + 1))) - (u + (m : Fin (2 * d + 1))) = 1 := by
        rw [hstep]
        abel
      rw [hdiff, Fin.val_one']
      exact Nat.mod_eq_of_lt (by omega)
    calc
      (SimpleGraph.cycleGraph (2 * d + 1)).edist u (u + ((m + 1 : ℕ) : Fin (2 * d + 1)))
        ≤ (SimpleGraph.cycleGraph (2 * d + 1)).edist u (u + (m : Fin (2 * d + 1))) +
            (SimpleGraph.cycleGraph (2 * d + 1)).edist (u + (m : Fin (2 * d + 1)))
              (u + ((m + 1 : ℕ) : Fin (2 * d + 1))) := SimpleGraph.edist_triangle
      _ ≤ (m : ℕ∞) + 1 := by
          rw [SimpleGraph.edist_eq_one_iff_adj.mpr hadj]
          exact add_le_add_left (cycleGraph_edist_natCast_le hd u m) 1
      _ = ((m + 1 : ℕ) : ℕ∞) := by simp

/-- Every odd cycle `C_{2d + 1}` (`1 ≤ d`) has diameter at most `d` and attains `mooreBound 2 d`
with equality. -/
theorem card_cycleGraph_odd_eq_mooreBound {d : ℕ} (hd : 1 ≤ d) :
    Fintype.card (Fin (2 * d + 1)) = mooreBound 2 d ∧
      ∀ u v : Fin (2 * d + 1), (SimpleGraph.cycleGraph (2 * d + 1)).edist u v ≤ d := by
  refine ⟨?_, fun u v => ?_⟩
  · simp only [Fintype.card_fin, mooreBound, Nat.reduceSub, one_pow, Finset.sum_const,
      Finset.card_range, smul_eq_mul, mul_one]
    omega
  · let δ : Fin (2 * d + 1) := v - u
    by_cases hle : δ.val ≤ d
    · have hv : v = u + (δ.val : Fin (2 * d + 1)) := by
        rw [Fin.cast_val_eq_self]
        exact (add_sub_cancel u v).symm
      rw [hv]
      exact (cycleGraph_edist_natCast_le hd u δ.val).trans (Nat.cast_le.mpr hle)
    · let m : ℕ := (2 * d + 1) - δ.val
      have hu : u = v + (m : Fin (2 * d + 1)) := by
        have hm0 : δ + (m : Fin (2 * d + 1)) = 0 := by
          apply Fin.ext
          simp only [Fin.val_add, Fin.val_natCast, Fin.val_zero, Nat.add_mod_mod]
          rw [show δ.val + m = 2 * d + 1 by omega, Nat.mod_self]
        calc
          u = u + (δ + (m : Fin (2 * d + 1))) := by rw [hm0, add_zero]
          _ = v + (m : Fin (2 * d + 1)) := by rw [← add_assoc, add_sub_cancel]
      rw [SimpleGraph.edist_comm, hu]
      exact (cycleGraph_edist_natCast_le hd v m).trans (Nat.cast_le.mpr (by omega))

end OddCycle

/-! ### 2. Strongly regular graphs and Bose–Mesner quadratic equation -/

section StronglyRegular

variable {V : Type u} [Fintype V]

/-- Number of common neighbors `#{w : V | G.Adj u w ∧ G.Adj v w}` of `u` and `v` in `G`. -/
@[expose] def commonNeighborCard (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) : ℕ :=
  (Finset.univ.filter fun w : V => G.Adj u w ∧ G.Adj v w).card

/-- Rewrites `commonNeighborCard G u v` as the cardinality of the intersection of neighbor sets. -/
protected theorem commonNeighborCard_eq_card_inter [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    commonNeighborCard G u v = (G.neighborFinset u ∩ G.neighborFinset v).card := by
  unfold commonNeighborCard
  congr 1
  ext w
  simp [SimpleGraph.mem_neighborFinset]

/-- `G` is a strongly regular graph `SRG(v, k, lam, mu)`: `#V = v`, `G` is `k`-regular, every two
adjacent vertices have `lam` common neighbors, and every two distinct non-adjacent vertices have
`mu` common neighbors. -/
structure IsStronglyRegular (G : SimpleGraph V) [DecidableRel G.Adj] (v k lam mu : ℕ) : Prop where
  /-- Vertex count `#V = v`. -/
  card_eq : Fintype.card V = v
  /-- Regularity of degree `k`. -/
  regular : G.IsRegularOfDegree k
  /-- Adjacent vertices have `lam` common neighbors. -/
  adj_common : ∀ u w : V, G.Adj u w → commonNeighborCard G u w = lam
  /-- Distinct non-adjacent vertices have `mu` common neighbors. -/
  nonadj_common : ∀ u w : V, u ≠ w → ¬ G.Adj u w → commonNeighborCard G u w = mu

/-- A nontrivial strongly regular graph (`1 ≤ k`, `k + 1 < v`) has both an adjacent pair and a
distinct non-adjacent pair, and satisfies `mu ≤ k`. -/
protected theorem IsStronglyRegular.exists_adj_and_nonadj
    {G : SimpleGraph V} [DecidableRel G.Adj] {v k lam mu : ℕ}
    (hG : IsStronglyRegular G v k lam mu) (hk : 1 ≤ k) (hkv : k + 1 < v) :
    (∃ u w : V, G.Adj u w) ∧ (∃ u w : V, u ≠ w ∧ ¬ G.Adj u w) ∧ mu ≤ k := by
  classical
  have hcard := hG.card_eq
  obtain ⟨u⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
  have hnu : (G.neighborFinset u).card = k :=
    (G.card_neighborFinset_eq_degree u).trans (hG.regular u)
  obtain ⟨w₁, hw₁⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset u).card)
  have hcompl_pos : 0 < ((insert u (G.neighborFinset u))ᶜ).card := by
    rw [Finset.card_compl, hcard, Finset.card_insert_of_notMem (G.notMem_neighborFinset_self u),
      hnu]
    omega
  obtain ⟨w₂, hw₂⟩ := Finset.card_pos.mp hcompl_pos
  rw [Finset.mem_compl, Finset.mem_insert, SimpleGraph.mem_neighborFinset, not_or] at hw₂
  have hmu_le : mu ≤ k := by
    rw [← hG.nonadj_common u w₂ (Ne.symm hw₂.left) hw₂.right,
      MooreAndFriendship.commonNeighborCard_eq_card_inter, ← hnu]
    exact Finset.card_le_card Finset.inter_subset_left
  exact ⟨⟨u, w₁, (G.mem_neighborFinset u w₁).mp hw₁⟩, ⟨u, w₂, Ne.symm hw₂.left, hw₂.right⟩, hmu_le⟩

private theorem commonNeighborCard_compl_and_bound [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v k : ℕ}
    (hcard : Fintype.card V = v) (hreg : G.IsRegularOfDegree k)
    {u w : V} (hne : u ≠ w) :
    (G.Adj u w → 1 ≤ k →
      2 * k ≤ v + commonNeighborCard G u w ∧
        commonNeighborCard Gᶜ u w = v + commonNeighborCard G u w - 2 * k) ∧
    (¬ G.Adj u w →
      2 * k + 2 ≤ v + commonNeighborCard G u w ∧
        commonNeighborCard Gᶜ u w = v + commonNeighborCard G u w - 2 * k - 2) := by
  let S : Finset V := ({u, w} : Finset V)ᶜ
  let A : Finset V := G.neighborFinset u \ {w}
  let B : Finset V := G.neighborFinset w \ {u}
  have hS : S.card = v - 2 := by rw [Finset.card_compl, hcard, Finset.card_pair hne]
  have hv2 : 2 ≤ v := by
    rw [← hcard, ← Finset.card_univ]
    exact (Finset.card_pair hne).symm ▸ Finset.card_le_card (Finset.subset_univ {u, w})
  have hsub : A ∪ B ⊆ S := by
    intro z hz
    simp only [S, A, B, Finset.mem_union, Finset.mem_sdiff, Finset.mem_compl, Finset.mem_insert,
      Finset.mem_singleton, SimpleGraph.mem_neighborFinset, not_or] at hz ⊢
    rcases hz with ⟨huz, hzw⟩ | ⟨hwz, hzu⟩
    · exact ⟨huz.ne', hzw⟩
    · exact ⟨hzu, hwz.ne'⟩
  have hAB_inter : (A ∩ B).card = commonNeighborCard G u w := by
    rw [MooreAndFriendship.commonNeighborCard_eq_card_inter]
    congr 1
    ext z
    simp only [A, B, Finset.mem_inter, Finset.mem_sdiff, SimpleGraph.mem_neighborFinset,
      Finset.mem_singleton]
    exact ⟨fun h => ⟨h.1.1, h.2.1⟩, fun h => ⟨⟨h.1, h.2.ne'⟩, ⟨h.2, h.1.ne'⟩⟩⟩
  have hcompl_eq : commonNeighborCard Gᶜ u w = (S \ (A ∪ B)).card := by
    unfold commonNeighborCard
    congr 1
    ext z
    simp only [S, A, B, Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.compl_adj,
      Finset.mem_sdiff, Finset.mem_compl, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, SimpleGraph.mem_neighborFinset]
    tauto
  have hcard_sdiff : (S \ (A ∪ B)).card + (A ∪ B).card = v - 2 := by
    rw [Finset.card_sdiff_add_card_eq_card hsub, hS]
  have hcard_ie : (A ∪ B).card + commonNeighborCard G u w = A.card + B.card := by
    rw [← hAB_inter, Finset.card_union_add_card_inter]
  have hcard_nb (x y : V) : (G.neighborFinset x \ {y}).card = k - if G.Adj x y then 1 else 0 := by
    rw [Finset.sdiff_singleton_eq_erase]
    split_ifs with h
    · rw [Finset.card_erase_of_mem ((G.mem_neighborFinset x y).mpr h),
        G.card_neighborFinset_eq_degree, hreg x]
    · rw [Finset.erase_eq_of_notMem (by rwa [SimpleGraph.mem_neighborFinset]),
        G.card_neighborFinset_eq_degree, hreg x, Nat.sub_zero]
  have hA : A.card = k - if G.Adj u w then 1 else 0 := hcard_nb u w
  have hB : B.card = k - if G.Adj u w then 1 else 0 := by
    simpa only [G.adj_comm] using hcard_nb w u
  refine ⟨fun hadj hk => ?_, fun hnadj => ?_⟩
  · simp only [hadj, ↓reduceIte] at hA hB
    rw [hcompl_eq]
    omega
  · simp only [hnadj, ↓reduceIte, Nat.sub_zero] at hA hB
    rw [hcompl_eq]
    omega

/-- Rectangular double-counting between `N(u₁)` and the non-neighbors `M = ({u₁} ∪ N(u₁))ᶜ` in a
strongly regular graph. -/
private theorem IsStronglyRegular.rect_count_eq
    {G : SimpleGraph V} [DecidableRel G.Adj] {v k lam mu : ℕ}
    (hG : IsStronglyRegular G v k lam mu) (u₁ : V) :
    k * (k - lam - 1) = (v - k - 1) * mu := by
  classical
  let N : Finset V := G.neighborFinset u₁
  let M : Finset V := (insert u₁ N)ᶜ
  have hN : N.card = k := (G.card_neighborFinset_eq_degree u₁).trans (hG.regular u₁)
  have hM : M.card = v - k - 1 := by
    have hself : u₁ ∉ N := G.notMem_neighborFinset_self u₁
    have hcard := hG.card_eq
    dsimp only [M]
    finset_card
  have hsumL : ∑ x ∈ N, (G.neighborFinset x ∩ M).card = k * (k - lam - 1) := by
    have hterm : ∀ x ∈ N, (G.neighborFinset x ∩ M).card = k - lam - 1 := by
      intro x hx
      have hux : G.Adj u₁ x := (G.mem_neighborFinset u₁ x).mp hx
      have hsdiff : G.neighborFinset x ∩ M =
          G.neighborFinset x \ insert u₁ (N ∩ G.neighborFinset x) := by
        ext z
        simp only [M, N, Finset.mem_inter, Finset.mem_compl, Finset.mem_sdiff, Finset.mem_insert,
          SimpleGraph.mem_neighborFinset]
        tauto
      have hsub : insert u₁ (N ∩ G.neighborFinset x) ⊆ G.neighborFinset x :=
        Finset.insert_subset ((G.mem_neighborFinset x u₁).mpr hux.symm) Finset.inter_subset_right
      have hc_ins : (insert u₁ (N ∩ G.neighborFinset x)).card = lam + 1 := by
        rw [Finset.card_insert_of_notMem
              (fun h => G.notMem_neighborFinset_self u₁ (Finset.mem_inter.mp h).1),
          ← MooreAndFriendship.commonNeighborCard_eq_card_inter, hG.adj_common u₁ x hux]
      have htot := Finset.card_sdiff_add_card_eq_card hsub
      rw [← hsdiff, G.card_neighborFinset_eq_degree, hG.regular x, hc_ins] at htot
      omega
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, hN, smul_eq_mul]
  have hsumR : ∑ w ∈ M, (N ∩ G.neighborFinset w).card = (v - k - 1) * mu := by
    have hterm : ∀ w ∈ M, (N ∩ G.neighborFinset w).card = mu := by
      intro w hw
      simp only [M, N, Finset.mem_compl, Finset.mem_insert, SimpleGraph.mem_neighborFinset,
        not_or] at hw
      rw [← MooreAndFriendship.commonNeighborCard_eq_card_inter,
        hG.nonadj_common u₁ w (Ne.symm hw.1) hw.2]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, hM, smul_eq_mul]
  have hswap : ∑ x ∈ N, (G.neighborFinset x ∩ M).card =
      ∑ w ∈ M, (N ∩ G.neighborFinset w).card := by
    have hL : ∀ x : V, (G.neighborFinset x ∩ M).card = ∑ w ∈ M, if G.Adj x w then 1 else 0 :=
      fun x => by
        rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.card_eq_sum_ones,
          Finset.sum_filter]
        simp only [SimpleGraph.mem_neighborFinset]
    have hR : ∀ w : V, (N ∩ G.neighborFinset w).card = ∑ x ∈ N, if G.Adj x w then 1 else 0 :=
      fun w => by
        rw [← Finset.filter_mem_eq_inter, Finset.card_eq_sum_ones, Finset.sum_filter]
        simp only [SimpleGraph.mem_neighborFinset, G.adj_comm]
    simp_rw [hL, hR]
    exact Finset.sum_comm
  exact hsumL.symm.trans (hswap.trans hsumR)

/-- Rectangular double-counting identity, inclusion–exclusion inequalities, and complement strongly
regular graph parameters for nontrivial `SRG(v, k, lam, mu)` (`1 ≤ k`, `k + 1 < v`). -/
theorem IsStronglyRegular.degree_mul_eq_and_compl [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v k lam mu : ℕ}
    (hG : IsStronglyRegular G v k lam mu) (hk : 1 ≤ k) (hkv : k + 1 < v) :
    lam + 1 ≤ k ∧
      k * (k - lam - 1) = (v - k - 1) * mu ∧
      2 * k + 2 ≤ v + mu ∧
      2 * k ≤ v + lam ∧
      IsStronglyRegular Gᶜ v (v - k - 1) (v + mu - 2 * k - 2) (v + lam - 2 * k) := by
  obtain ⟨⟨u₁, w₁, hadj₁⟩, ⟨u₂, w₂, hne₂, hnadj₂⟩, _⟩ := hG.exists_adj_and_nonadj hk hkv
  have hlam_lt : lam + 1 ≤ k := by
    have hsub : G.neighborFinset u₁ ∩ G.neighborFinset w₁ ⊆ (G.neighborFinset u₁).erase w₁ := by
      intro z hz
      simp only [Finset.mem_inter, Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hz ⊢
      exact ⟨hz.2.ne', hz.1⟩
    have hle := Finset.card_le_card hsub
    rw [← MooreAndFriendship.commonNeighborCard_eq_card_inter, hG.adj_common u₁ w₁ hadj₁,
      Finset.card_erase_of_mem ((G.mem_neighborFinset u₁ w₁).mpr hadj₁),
      G.card_neighborFinset_eq_degree, hG.regular u₁] at hle
    omega
  have hb₁ := (commonNeighborCard_compl_and_bound hG.card_eq hG.regular hadj₁.ne).1 hadj₁ hk
  rw [hG.adj_common u₁ w₁ hadj₁] at hb₁
  have hb₂ := (commonNeighborCard_compl_and_bound hG.card_eq hG.regular hne₂).2 hnadj₂
  rw [hG.nonadj_common u₂ w₂ hne₂ hnadj₂] at hb₂
  refine ⟨hlam_lt, hG.rect_count_eq u₁, hb₂.1, hb₁.1, ⟨hG.card_eq, ?_, ?_, ?_⟩⟩
  · intro u
    have hcompl_nb : Gᶜ.neighborFinset u = (insert u (G.neighborFinset u))ᶜ := by
      ext z
      simp [SimpleGraph.mem_neighborFinset, SimpleGraph.compl_adj, eq_comm]
    rw [← Gᶜ.card_neighborFinset_eq_degree, hcompl_nb, Finset.card_compl, hG.card_eq,
      Finset.card_insert_of_notMem (G.notMem_neighborFinset_self u),
      G.card_neighborFinset_eq_degree, hG.regular u]
    omega
  · intro u w hc
    rw [SimpleGraph.compl_adj] at hc
    simpa only [hG.nonadj_common u w hc.1 hc.2] using
      ((commonNeighborCard_compl_and_bound hG.card_eq hG.regular hc.1).2 hc.2).2
  · intro u w hne hnc
    have hadj : G.Adj u w := by_contra fun hnadj => hnc ⟨hne, hnadj⟩
    simpa only [hG.adj_common u w hadj] using
      ((commonNeighborCard_compl_and_bound hG.card_eq hG.regular hne).1 hadj hk).2

end StronglyRegular

/-- All-`[CommRing R]` Bose–Mesner quadratic equation `A² = (k - μ) I + (λ - μ) A + μ J`. -/
theorem IsStronglyRegular.adjMatrix_sq_eq (R : Type*) [CommRing R]
    {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {v k lam mu : ℕ} (hG : IsStronglyRegular G v k lam mu) :
    G.adjMatrix R * G.adjMatrix R =
      ((k : R) - (mu : R)) • (1 : Matrix V V R) +
        ((lam : R) - (mu : R)) • G.adjMatrix R +
        (mu : R) • Matrix.of fun _ _ : V => (1 : R) := by
  ext u w
  have hentry : (G.adjMatrix R * G.adjMatrix R) u w = (commonNeighborCard G u w : R) := by
    rw [Matrix.mul_apply, commonNeighborCard, Finset.card_eq_sum_ones, Nat.cast_sum,
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [SimpleGraph.adjMatrix_apply, Nat.cast_one]
    by_cases h1 : G.Adj u z <;> by_cases h2 : G.Adj w z <;> simp [h1, h2, G.adj_comm]
  rw [hentry]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, SimpleGraph.adjMatrix_apply,
    Matrix.of_apply, smul_eq_mul]
  by_cases huw : u = w
  · subst huw
    have hdiag : commonNeighborCard G u u = k := by
      rw [MooreAndFriendship.commonNeighborCard_eq_card_inter, Finset.inter_self,
        G.card_neighborFinset_eq_degree, hG.regular u]
    simp only [hdiag, ↓reduceIte, G.loopless.irrefl u]
    ring
  · by_cases hadj : G.Adj u w
    · simp only [huw, ↓reduceIte, hadj, hG.adj_common u w hadj]
      ring
    · simp only [huw, ↓reduceIte, hadj, hG.nonadj_common u w huw hadj]
      ring

section BoseMesnerHelpers

variable {V : Type u} [Fintype V]

/-- Row sum of the rational adjacency matrix of a `k`-regular graph equals `k`. -/
protected theorem adjMatrix_row_sum {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    (hreg : G.IsRegularOfDegree k) (u : V) :
    ∑ w : V, G.adjMatrix ℚ u w = (k : ℚ) := by
  simpa [Matrix.mulVec, dotProduct] using
    (G.adjMatrix_mulVec_const_apply_of_regular (α := ℚ) (a := 1) hreg (v := u))

/-- Left multiplication of the all-ones matrix `J` by a `k`-regular adjacency matrix gives
`k • J`. -/
protected theorem adjMatrix_mul_ones {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    (hreg : G.IsRegularOfDegree k) :
    G.adjMatrix ℚ * (Matrix.of fun _ _ : V => (1 : ℚ)) =
      (k : ℚ) • Matrix.of fun _ _ : V => (1 : ℚ) := by
  ext u w
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_one]
  simpa only [Matrix.of_apply, mul_one] using MooreAndFriendship.adjMatrix_row_sum hreg u

/-- Right multiplication of the all-ones matrix `J` by a `k`-regular adjacency matrix gives
`k • J`. -/
protected theorem ones_mul_adjMatrix {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    (hreg : G.IsRegularOfDegree k) :
    (Matrix.of fun _ _ : V => (1 : ℚ)) * G.adjMatrix ℚ =
      (k : ℚ) • Matrix.of fun _ _ : V => (1 : ℚ) := by
  have hJT : (Matrix.of fun _ _ : V => (1 : ℚ))ᵀ = Matrix.of fun _ _ : V => (1 : ℚ) := rfl
  have ht := congrArg Matrix.transpose (MooreAndFriendship.adjMatrix_mul_ones hreg)
  simpa only [Matrix.transpose_mul, SimpleGraph.transpose_adjMatrix, hJT,
    Matrix.transpose_smul] using ht

/-- The square of the all-ones matrix `J` on a `v`-vertex type equals `v • J`. -/
protected theorem ones_mul_ones {v : ℕ} (hcard : Fintype.card V = v) :
    (Matrix.of fun _ _ : V => (1 : ℚ)) * (Matrix.of fun _ _ : V => (1 : ℚ)) =
      (v : ℚ) • Matrix.of fun _ _ : V => (1 : ℚ) := by
  ext u w
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_one]
  simp [hcard]

/-- Any vertex incident to an edge has degree at least `1`. -/
protected theorem one_le_degree_of_adj {G : SimpleGraph V} [DecidableRel G.Adj]
    {u w : V} (hadj : G.Adj u w) : 1 ≤ G.degree u := by
  classical
  rw [← G.card_neighborFinset_eq_degree]
  exact Finset.card_pos.mpr ⟨w, (G.mem_neighborFinset u w).mpr hadj⟩

/-- If `w ≠ u` is not adjacent to `u`, then `G.degree u + 1 < Fintype.card V`. -/
protected theorem degree_add_one_lt_card_of_nonadj {G : SimpleGraph V} [DecidableRel G.Adj]
    {u w : V} (hne : w ≠ u) (hnadj : ¬ G.Adj u w) : G.degree u + 1 < Fintype.card V := by
  classical
  have hu_not : u ∉ G.neighborFinset u := G.notMem_neighborFinset_self u
  have hw_not : w ∉ G.neighborFinset u := (G.mem_neighborFinset u w).not.mpr hnadj
  rw [← G.card_neighborFinset_eq_degree]
  finset_card

end BoseMesnerHelpers

/-- Discriminant `Δ = (λ - μ)² + 4(k - μ)` of the restricted operator `2 A + (μ - λ) I` on `1^⊥`. -/
@[expose] def srgDiscriminant (k lam mu : ℕ) : ℤ :=
  ((lam : ℤ) - (mu : ℤ)) ^ 2 + 4 * ((k : ℤ) - (mu : ℤ))

/-- Trace `(v - 1)(μ - λ) - 2k` of `2 A + (μ - λ) I` restricted to the hyperplane `1^⊥`. -/
@[expose] def srgTraceOrth (v k lam mu : ℕ) : ℤ :=
  ((v : ℤ) - 1) * ((mu : ℤ) - (lam : ℤ)) - 2 * (k : ℤ)

end Cslib.Combinatorics.MooreAndFriendship
