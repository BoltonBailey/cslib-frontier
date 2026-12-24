/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Field.Basic
import CslibFrontier.Algorithms.Lean.MaxFlow.CapacitatedBipartite
import CslibFrontier.Algorithms.Lean.MaxFlow.RealFlow
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Transport with a defect, from max-flow min-cut

Suppliers `i : L` hold amounts `a i ≥ 0`, receivers `j : R` accept at most `b j ≥ 0`, and supplier
`i` may send only to the receivers in `N i`; the amounts lie in a linearly ordered field `K`, such
as `ℝ`. If every set `S` of suppliers has neighbors that together accept at least its supply less
`d`, then all but `d` of the supply can be sent. This is Hall's theorem for fractional supplies and
capacities, with a defect. It follows from the max-flow min-cut
theorem over ordered fields (`Cslib.Algorithms.Lean.MaxFlow.isMaxRealFlow_minRealCutBetween`) on the
bipartite network with a source and a sink (`Cslib.Algorithms.Lean.MaxFlow.BipartiteVertex`): the
source feeds supplier `i` up to `a i`, receiver `j` feeds the sink up to `b j`, and the arcs of `N`
have capacity the whole supply, so a cut that cuts one of them is already heavy enough.

## Main results

* `Cslib.Algorithms.Lean.MaxFlow.exists_transport_of_defect`: Hall's theorem for fractional
  supplies, with a defect.

## References

* [A. Schrijver, *Combinatorial Optimization*][Schrijver2003], Theorem 10.3 (max-flow min-cut)
* [P. Hall, *On representatives of subsets*][Hall1935]
* [Anthropic, *crypto-notes*, note 000153][AnthropicCryptoNotes2026MonotoneMatching], Lemma 3.4,
  where it gives a law on the edges with bounded marginals.
-/

public section

namespace Cslib.Algorithms.Lean.MaxFlow

open Finset Cslib.WeightedCut

variable {L R : Type*} [Fintype L] [Fintype R] [DecidableEq R] (N : L → Finset R) {K : Type*}
  [Field K]

/-- The network of the transport problem. The source feeds supplier `i` up to `a i`, supplier `i`
sends to each receiver in `N i` up to the whole supply, and receiver `j` feeds the sink up to
`b j`. -/
private def network (a : L → K) (b : R → K) (u v : BipartiteVertex L R) : K :=
  match u, v with
  | .source, .left i => a i
  | .left i, .right j => if j ∈ N i then ∑ i, a i else 0
  | .right j, .sink => b j
  | _, _ => 0

variable [LinearOrder K] [IsStrictOrderedRing K] {a : L → K} {b : R → K} {d : K}

omit [Fintype R] in
private theorem network_nonneg (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    (u v : BipartiteVertex L R) : 0 ≤ network N a b u v := by
  have hM : 0 ≤ ∑ i, a i := sum_nonneg fun i _ => ha i
  rcases u with _ | _ | i | j <;> rcases v with _ | _ | i' | j' <;> simp only [network, le_refl] <;>
    first | exact ha _ | exact hb _ | (split_ifs <;> simp [hM])

/-- Every cut of the network weighs at least `∑ a - d`. It cuts an arc of `N`, which can carry the
whole supply, or it cuts the arcs to the suppliers outside a set `S` and the arcs from a superset
of the neighbors of `S`. -/
private theorem le_cutWeight_network [DecidableEq (BipartiteVertex L R)] (ha : ∀ i, 0 ≤ a i)
    (hb : ∀ j, 0 ≤ b j)
    (h : ∀ S : Finset L, ∑ i ∈ S, a i ≤ ∑ j ∈ S.biUnion N, b j + d)
    {X : Finset (BipartiteVertex L R)} (hs : .source ∈ X) (ht : .sink ∉ X) :
    ((∑ i, a i - d : K) : WithTop K) ≤ cutWeight (network N a b) X := by
  classical
  have hd : 0 ≤ d := by simpa using h ∅
  rw [WithTop.coe_le_coe, cutWeight, ← sum_product']
  have sub {P : Finset (BipartiteVertex L R × BipartiteVertex L R)}
      (hP : P ⊆ X ×ˢ (univ \ X)) :
      ∑ p ∈ P, network N a b p.1 p.2 ≤ ∑ p ∈ X ×ˢ (univ \ X), network N a b p.1 p.2 :=
    sum_le_sum_of_subset_of_nonneg hP fun p _ _ => network_nonneg N ha hb _ _
  by_cases cross : ∃ i j, .left i ∈ X ∧ j ∈ N i ∧ .right j ∉ X
  · obtain ⟨i, j, hi, hj, hj'⟩ := cross
    refine le_trans ?_ (sub (P := {(.left i, .right j)}) (by simp [hi, hj']))
    simp only [sum_singleton, network, hj, ↓reduceIte]
    linarith
  · simp only [not_exists, not_and, not_not] at cross
    let S : Finset L := {i | .left i ∈ X}
    let T : Finset R := {j | .right j ∈ X}
    have hST : S.biUnion N ⊆ T := fun j hj => by
      obtain ⟨i, hi, hj⟩ := mem_biUnion.1 hj
      simpa [T] using cross i j (by simpa [S] using hi) hj
    let P : Finset (BipartiteVertex L R × BipartiteVertex L R) :=
      Sᶜ.image (fun i => (BipartiteVertex.source, BipartiteVertex.left i)) ∪
        T.image (fun j => (BipartiteVertex.right j, BipartiteVertex.sink))
    refine le_trans ?_ (sub (P := P) fun p hp => ?_)
    · rw [sum_union (disjoint_left.2 fun p hp hp' => by
          obtain ⟨_, -, rfl⟩ := mem_image.1 hp
          obtain ⟨_, -, e⟩ := mem_image.1 hp'
          simp at e), sum_image (by simp), sum_image (by simp)]
      simp only [network]
      linarith [sum_compl_add_sum S a, h S, sum_le_sum_of_subset_of_nonneg hST
        fun j _ _ => hb j]
    · simp only [P, mem_union, mem_image, mem_compl, S, T, mem_filter, mem_univ, true_and] at hp
      rcases hp with ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩
      · simp [hs, hi]
      · simp [ht, hj]

/-- **Hall's theorem for fractional supplies, with a defect.** If every set `S` of suppliers has
neighbors of total capacity at least its supply less `d`, then all but `d` of the supplies `a`
can be sent along the edges `N`, within the capacities `b`. -/
theorem exists_transport_of_defect (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    (h : ∀ S : Finset L, ∑ i ∈ S, a i ≤ ∑ j ∈ S.biUnion N, b j + d) :
    ∃ f : L → R → K, (∀ i j, 0 ≤ f i j) ∧ (∀ i j, j ∉ N i → f i j = 0) ∧
      (∀ i, ∑ j, f i j ≤ a i) ∧ (∀ j, ∑ i, f i j ≤ b j) ∧ ∑ i, a i - d ≤ ∑ i, ∑ j, f i j := by
  classical
  have hW := network_nonneg N ha hb
  obtain ⟨f, hf, hmax⟩ := exists_isMaxRealFlow hW .source .sink
  have zero {u v} (huv : network N a b u v = 0) : f (u, v) = 0 :=
    le_antisymm (huv ▸ hf.2.1 u v) (hf.1 u v)
  -- Only the arcs of the network carry flow.
  have out_left (i : L) : ∑ w, f (.left i, w) = ∑ j, f (.left i, .right j) := by
    simp [sum_bipartiteVertex, zero, network.eq_def]
  have in_right (j : R) : ∑ u, f (u, .right j) = ∑ i, f (.left i, .right j) := by
    simp [sum_bipartiteVertex, zero, network.eq_def]
  have out_source : ∑ w, f (.source, w) = ∑ i, f (.source, .left i) := by
    simp [sum_bipartiteVertex, zero, network.eq_def]
  have in_source : ∑ u, f (u, .source) = 0 := by
    simp [zero, network.eq_def]
  have in_left (i : L) : ∑ u, f (u, .left i) ≤ a i :=
    (sum_le_sum fun u _ => hf.2.1 u (.left i)).trans_eq
      (by simp [sum_bipartiteVertex, network.eq_def])
  have out_right (j : R) : ∑ w, f (.right j, w) ≤ b j :=
    (sum_le_sum fun w _ => hf.2.1 (.right j) w).trans_eq
      (by simp [sum_bipartiteVertex, network.eq_def])
  have conserve_left (i : L) := hf.2.2 (.left i) (by simp) (by simp)
  have conserve_right (j : R) := hf.2.2 (.right j) (by simp) (by simp)
  -- The maximum flow has the value of the minimum cut.
  have value : ∑ i, a i - d ≤ realNetOut f .source := by
    have le := (le_minRealCutBetween_iff (network N a b) _).2 fun X hs ht =>
      le_cutWeight_network N ha hb h hs ht
    rwa [← (isMaxRealFlow_minRealCutBetween hW (by simp)).1 hmax, WithTop.coe_le_coe] at le
  refine ⟨fun i j => f (.left i, .right j), fun i j => hf.1 _ _, fun i j hj => zero (by
      simp [network.eq_def, hj]), fun i => ?_, fun j => ?_, value.trans ?_⟩
  · rw [← out_left, ← conserve_left]
    exact in_left i
  · rw [← in_right, conserve_right]
    exact out_right j
  · rw [realNetOut, out_source, in_source, sub_zero]
    exact sum_le_sum fun i _ => (single_le_sum (fun u _ => hf.1 u (.left i))
      (mem_univ .source)).trans_eq ((conserve_left i).trans (out_left i))

end Cslib.Algorithms.Lean.MaxFlow
