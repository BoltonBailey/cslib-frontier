/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

public import CslibFrontier.Algorithms.Lean.SteinerTree.KMB
public import CslibFrontier.Algorithms.Lean.SteinerTree.Zelikovsky
public import CslibFrontier.Algorithms.Lean.SteinerTree.Hardness
public import Mathlib.Tactic.FinCases

/-!
# Worked examples for KMB leaf bound/pruning, Zelikovsky 11/6, and Vertex Cover reduction

These kernel-checked tests (zero `native_decide`) exercise:

1. **Zelikovsky's `11/6`-approximation (`SteinerTree.Zelikovsky`)** on the 3-terminal star
   `K_{1,3}` (`δStar` on `Fin 4`, center `0` at distance `1` from terminals `1, 2, 3`, pairwise
   terminal distance `2`): `steinerMST` costs `4`, optimal Steiner cost is `3`, and
   `zelikovskySteiner` selects the optimal 3-star through `0` at exact cost `3 < 4`.
2. **KMB pruning and the `2 (1 - 1/ℓ)` leaf bound (`SteinerTree.KMB`)**:
   - A tree with a two-edge non-terminal dangling branch where `pruneNonTerminalLeaves` strips
     both non-terminal leaves and strictly decreases cost from `4` to `2`.
   - A 3-terminal path where `ℓ = 2 < 3 = |R|` and `leafCount_mul_edgeCost_steinerMST_le` holds
     with equality (`2 · 2 = 2 · (2 - 1) · 2`).
3. **Vertex Cover → Unit-Weight Steiner Tree reduction (`SteinerTree.Hardness`)** on `K₃`:
   both YES (`k = 2`, Steiner budget `3 + 2 = 5`) and NO (`k = 1`, Steiner budget `3 + 1 = 4`)
   instances, pinning `graphSteinerOpt = 5`.
-/

public section

namespace CslibFrontierTests.SteinerTreeZelikovsky

open Cslib.Algorithms.Lean.SteinerTree Cslib.Algorithms.Lean.Kruskal Cslib.Algorithms.Lean.Euler
  Cslib.Algorithms.Lean.TSP Cslib.DataStructure.DisjointSet SimpleGraph

/-! ### 1. Zelikovsky's 11/6-approximation beats the MST on `K_{1,3}` -/

/-- Center `0` at distance `1` from terminals `1, 2, 3`, which lie at pairwise distance `2`. -/
def δStar (i j : Fin 4) : ℕ := if i = j then 0 else if i = 0 ∨ j = 0 then 1 else 2

theorem δStar_diag : ∀ x, δStar x x = 0 := by decide

theorem δStar_symm : ∀ x y, δStar x y = δStar y x := by decide

theorem δStar_tri : ∀ x y z, δStar x z ≤ δStar x y + δStar y z := by decide

theorem sortedTerminalEdges_star :
    sortedTerminalEdges δStar [1, 2, 3] =
      [⟨0, 0, 0⟩, ⟨1, 1, 0⟩, ⟨2, 2, 0⟩, ⟨0, 1, 2⟩, ⟨0, 2, 2⟩, ⟨1, 0, 2⟩, ⟨1, 2, 2⟩, ⟨2, 0, 2⟩,
        ⟨2, 1, 2⟩] := by
  rw [sortedTerminalEdges, show completeEdges (terminalCost δStar [1, 2, 3]) =
      [⟨0, 0, 0⟩, ⟨0, 1, 2⟩, ⟨0, 2, 2⟩, ⟨1, 0, 2⟩, ⟨1, 1, 0⟩, ⟨1, 2, 2⟩, ⟨2, 0, 2⟩, ⟨2, 1, 2⟩,
        ⟨2, 2, 0⟩] by decide +kernel]
  simp [sortEdges_cons_cons]

theorem steinerMST_star_cost : edgeCost δStar (steinerMST δStar [1, 2, 3]) = 4 := by
  have h : steinerMST δStar [1, 2, 3] = [(1, 2), (1, 3)] := by
    rw [steinerMST, kruskalEdges, ← sortedTerminalEdges, sortedTerminalEdges_star]
    decide +kernel
  rw [h]
  decide

theorem connects_star : Connects [(0, 1), (0, 2), (0, 3)] ([1, 2, 3] : List (Fin 4)) := by
  have h : ∀ a ∈ ([1, 2, 3] : List (Fin 4)), Relation.EqvGen
      (fun x y => (x, y) ∈ ([(0, 1), (0, 2), (0, 3)] : List (Fin 4 × Fin 4))) a 0 := by
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl <;> exact .symm _ _ (.rel _ _ (by decide))
  intro a ha b hb
  exact .trans _ _ _ (h a ha) (.symm _ _ (h b hb))

theorem steinerOpt_star : steinerOpt δStar [1, 2, 3] = 3 := by
  refine le_antisymm ((steinerOpt_le connects_star).trans_eq (by decide)) ?_
  have := length_mul_edgeCost_steinerMST_le_steinerOpt δStar_symm δStar_tri
    (R := [1, 2, 3]) (by decide)
  rw [steinerMST_star_cost] at this
  change 3 * 4 ≤ 2 * (3 - 1) * _ at this
  omega

/-- On `K_{1,3}`, Zelikovsky's algorithm picks the 3-star centered at `0` (with `win = 4 - 3 = 1`)
and outputs the optimal Steiner star `[(0, 1), (0, 2), (0, 3)]`. -/
theorem zelikovskySteiner_star :
    zelikovskySteiner δStar [0, 1, 2, 3] [1, 2, 3] = [(0, 1), (0, 2), (0, 3)] := by
  have hwin : ∀ (p : Partition 3) (s : ThreeStarIdx 3 (Fin 4)),
      win δStar [1, 2, 3] p s =
        (totalWeight (kruskalScan p [⟨0, 0, 0⟩, ⟨1, 1, 0⟩, ⟨2, 2, 0⟩, ⟨0, 1, 2⟩, ⟨0, 2, 2⟩,
            ⟨1, 0, 2⟩, ⟨1, 2, 2⟩, ⟨2, 0, 2⟩, ⟨2, 1, 2⟩]) -
          totalWeight (kruskalScan (ThreeStarIdx.contract p s)
            [⟨0, 0, 0⟩, ⟨1, 1, 0⟩, ⟨2, 2, 0⟩, ⟨0, 1, 2⟩, ⟨0, 2, 2⟩, ⟨1, 0, 2⟩, ⟨1, 2, 2⟩,
              ⟨2, 0, 2⟩, ⟨2, 1, 2⟩])) - s.cost δStar [1, 2, 3] := by
    intro p s
    simp only [win, save, mstCost, sortedTerminalEdges_star]
  have hpick : ∀ p : Partition 3,
      pickBestThreeStar δStar [1, 2, 3] p =
        fun best s =>
          let w := (totalWeight (kruskalScan p [⟨0, 0, 0⟩, ⟨1, 1, 0⟩, ⟨2, 2, 0⟩, ⟨0, 1, 2⟩,
              ⟨0, 2, 2⟩, ⟨1, 0, 2⟩, ⟨1, 2, 2⟩, ⟨2, 0, 2⟩, ⟨2, 1, 2⟩]) -
            totalWeight (kruskalScan (ThreeStarIdx.contract p s)
              [⟨0, 0, 0⟩, ⟨1, 1, 0⟩, ⟨2, 2, 0⟩, ⟨0, 1, 2⟩, ⟨0, 2, 2⟩, ⟨1, 0, 2⟩, ⟨1, 2, 2⟩,
                ⟨2, 0, 2⟩, ⟨2, 1, 2⟩])) - s.cost δStar [1, 2, 3]
          if 0 < w then
            match best with
            | none => some s
            | some b =>
              let wb := (totalWeight (kruskalScan p [⟨0, 0, 0⟩, ⟨1, 1, 0⟩, ⟨2, 2, 0⟩, ⟨0, 1, 2⟩,
                  ⟨0, 2, 2⟩, ⟨1, 0, 2⟩, ⟨1, 2, 2⟩, ⟨2, 0, 2⟩, ⟨2, 1, 2⟩]) -
                totalWeight (kruskalScan (ThreeStarIdx.contract p b)
                  [⟨0, 0, 0⟩, ⟨1, 1, 0⟩, ⟨2, 2, 0⟩, ⟨0, 1, 2⟩, ⟨0, 2, 2⟩, ⟨1, 0, 2⟩, ⟨1, 2, 2⟩,
                    ⟨2, 0, 2⟩, ⟨2, 1, 2⟩])) - b.cost δStar [1, 2, 3]
              if wb < w then some s else some b
          else best := by
    intro p
    funext best s
    cases best <;> simp only [pickBestThreeStar, hwin]
  let s0 : ThreeStarIdx ([1, 2, 3] : List (Fin 4)).length (Fin 4) := ⟨0, 1, 2, 0⟩
  have hstep1 : bestThreeStar δStar [0, 1, 2, 3] [1, 2, 3]
      (Partition.discrete ([1, 2, 3] : List (Fin 4)).length) = some s0 := by
    rw [bestThreeStar, hpick]
    rfl
  have hstep2 : bestThreeStar δStar [0, 1, 2, 3] [1, 2, 3]
      (ThreeStarIdx.contract (Partition.discrete ([1, 2, 3] : List (Fin 4)).length) s0) = none := by
    rw [bestThreeStar, hpick]
    rfl
  have hloop : zelikovskyLoop δStar [0, 1, 2, 3] [1, 2, 3] ([1, 2, 3] : List (Fin 4)).length
      (Partition.discrete ([1, 2, 3] : List (Fin 4)).length) [] =
      (ThreeStarIdx.contract (Partition.discrete ([1, 2, 3] : List (Fin 4)).length) s0, [s0]) := by
    change zelikovskyLoop δStar [0, 1, 2, 3] [1, 2, 3] 3
      (Partition.discrete ([1, 2, 3] : List (Fin 4)).length) [] = _
    rw [zelikovskyLoop.eq_def]
    dsimp only
    rw [hstep1]
    dsimp only
    rw [zelikovskyLoop.eq_def]
    dsimp only
    rw [hstep2]
  rw [zelikovskySteiner, hloop, sortedTerminalEdges_star]
  rfl

/-- Zelikovsky finds exact cost `3`, strictly beating the MST cost `4`. -/
theorem edgeCost_zelikovskySteiner_star :
    edgeCost δStar (zelikovskySteiner δStar [0, 1, 2, 3] [1, 2, 3]) = 3 := by
  rw [zelikovskySteiner_star]
  decide

example : edgeCost δStar (zelikovskySteiner δStar [0, 1, 2, 3] [1, 2, 3]) <
    edgeCost δStar (steinerMST δStar [1, 2, 3]) := by
  rw [edgeCost_zelikovskySteiner_star, steinerMST_star_cost]
  decide

example : 6 * edgeCost δStar (zelikovskySteiner δStar [0, 1, 2, 3] [1, 2, 3]) ≤
    11 * steinerOpt δStar [1, 2, 3] :=
  six_mul_edgeCost_zelikovskySteiner_le_steinerOpt δStar_diag δStar_symm δStar_tri
    (V := [0, 1, 2, 3]) (by decide) [1, 2, 3]

/-- Edge case: empty terminal list produces an empty tree. -/
example : zelikovskySteiner δStar [0, 1, 2, 3] [] = [] := by
  have h0 : sortedTerminalEdges δStar [] = [] := by
    rw [sortedTerminalEdges, show completeEdges (terminalCost δStar []) = [] by decide +kernel]
    simp [sortEdges]
  simp [zelikovskySteiner, zelikovskyLoop, h0]

/-! ### 2. KMB non-terminal leaf pruning and `2 (1 - 1/ℓ)` leaf bound -/

/-- Unit cost on distinct vertices of `Fin 5` (for pruning witness). -/
def δUnit5 (i j : Fin 5) : ℕ := if i = j then 0 else 1

/-- Tree `0 - 1 - 2` with a 2-edge dangling non-terminal branch `1 - 3 - 4`, for terminals `[0, 2]`.
-/
def danglingTree : List (Fin 5 × Fin 5) := [(0, 1), (1, 2), (1, 3), (3, 4)]

/-- Pruning removes both non-terminal leaves `4` and `3`, leaving `[(0, 1), (1, 2)]`. -/
theorem prune_danglingTree :
    pruneNonTerminalLeaves ([0, 2] : List (Fin 5)) danglingTree = [(0, 1), (1, 2)] := by
  decide

/-- Pruning strictly decreases the cost from `4` to `2` while preserving connectivity. -/
example : edgeCost δUnit5 (pruneNonTerminalLeaves ([0, 2] : List (Fin 5)) danglingTree) <
    edgeCost δUnit5 danglingTree := by
  rw [prune_danglingTree]
  decide

example : Connects (pruneNonTerminalLeaves ([0, 2] : List (Fin 5)) danglingTree) [0, 2] := by
  refine connects_pruneNonTerminalLeaves ?_
  intro a ha b hb
  have h : ∀ x ∈ ([0, 2] : List (Fin 5)),
      Relation.EqvGen (fun u v => (u, v) ∈ danglingTree) x 1 := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact .rel _ _ (by decide)
    · exact .symm _ _ (.rel _ _ (by decide))
  exact .trans _ _ _ (h a ha) (.symm _ _ (h b hb))

example : ∀ v : Fin 5,
    degree (pruneNonTerminalLeaves ([0, 2] : List (Fin 5)) danglingTree) v = 1 →
    v ∈ ([0, 2] : List (Fin 5)) :=
  fun _ hv => mem_of_degree_pruneNonTerminalLeaves_eq_one [0, 2] danglingTree hv

/-- Path metric on `Fin 3` (`δ(i, j) = |i - j|`) where all 3 vertices are terminals, so the
optimal tree `0 - 1 - 2` has `ℓ = 2 < 3 = |R|` leaves and `2 (1 - 1/ℓ) = 1` is tight. -/
def δPath3 (i j : Fin 3) : ℕ := if i.val ≤ j.val then j.val - i.val else i.val - j.val

def pathTree3 : List (Fin 3 × Fin 3) := [(0, 1), (1, 2)]

theorem leafCount_pathTree3 : leafCount pathTree3 = 2 := by decide

theorem steinerMST_path3_cost : edgeCost δPath3 (steinerMST δPath3 [0, 1, 2]) = 2 := by
  have hs : sortEdges (completeEdges (terminalCost δPath3 [0, 1, 2])) =
      [⟨0, 0, 0⟩, ⟨1, 1, 0⟩, ⟨2, 2, 0⟩, ⟨0, 1, 1⟩, ⟨1, 0, 1⟩, ⟨1, 2, 1⟩, ⟨2, 1, 1⟩, ⟨0, 2, 2⟩,
        ⟨2, 0, 2⟩] := by
    rw [show completeEdges (terminalCost δPath3 [0, 1, 2]) =
        [⟨0, 0, 0⟩, ⟨0, 1, 1⟩, ⟨0, 2, 2⟩, ⟨1, 0, 1⟩, ⟨1, 1, 0⟩, ⟨1, 2, 1⟩, ⟨2, 0, 2⟩, ⟨2, 1, 1⟩,
          ⟨2, 2, 0⟩] by decide +kernel]
    simp [sortEdges_cons_cons]
  have hm : steinerMST δPath3 [0, 1, 2] = [(0, 1), (1, 2)] := by
    rw [steinerMST, kruskalEdges, hs]
    decide +kernel
  rw [hm]
  decide

example : leafCount pathTree3 * edgeCost δPath3 (steinerMST δPath3 [0, 1, 2]) =
    2 * (leafCount pathTree3 - 1) * edgeCost δPath3 pathTree3 := by
  rw [leafCount_pathTree3, steinerMST_path3_cost]
  decide

theorem connects_pathTree3 : Connects pathTree3 ([0, 1, 2] : List (Fin 3)) := by
  have h : ∀ x ∈ ([0, 1, 2] : List (Fin 3)),
      Relation.EqvGen (fun u v => (u, v) ∈ pathTree3) x 1 := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact .rel _ _ (by decide)
    · exact .refl _
    · exact .symm _ _ (.rel _ _ (by decide))
  intro a ha b hb
  exact .trans _ _ _ (h a ha) (.symm _ _ (h b hb))

theorem isTreeEdges_pathTree3 : IsTreeEdges pathTree3 := by
  refine Or.inr ⟨?_, by decide⟩
  intro a ha b hb
  have hsub : ∀ x ∈ vertices pathTree3, x ∈ ([0, 1, 2] : List (Fin 3)) := by decide
  exact connects_pathTree3 a (hsub a ha) b (hsub b hb)

example : leafCount pathTree3 * edgeCost δPath3 (steinerMST δPath3 [0, 1, 2]) ≤
    2 * (leafCount pathTree3 - 1) * edgeCost δPath3 pathTree3 :=
  leafCount_mul_edgeCost_steinerMST_le (by decide) (by decide) (by decide)
    isTreeEdges_pathTree3 connects_pathTree3

/-! ### 3. Vertex Cover → Unit-Weight Steiner Tree reduction on `K₃` (YES and NO instances) -/

/-- The complete graph `K₃` on `Fin 3` has 3 edges. -/
theorem card_edgeFinset_K3 : (⊤ : SimpleGraph (Fin 3)).edgeFinset.card = 3 := by
  decide

/-- `{0, 1}` is a vertex cover of `K₃` of size `2` (YES instance for `k = 2`). -/
theorem isVertexCover_K3_two :
    (⊤ : SimpleGraph (Fin 3)).IsVertexCover (({0, 1} : Finset (Fin 3)) : Set (Fin 3)) := by
  intro u v huv
  fin_cases u <;> fin_cases v <;> simp_all

/-- `K₃` has no vertex cover of size `≤ 1` (NO instance for `k = 1`). -/
theorem not_exists_isVertexCover_K3_one :
    ¬ ∃ S : Finset (Fin 3), (⊤ : SimpleGraph (Fin 3)).IsVertexCover (S : Set (Fin 3)) ∧
      S.card ≤ 1 := by
  rintro ⟨S, hS, hcard⟩
  have h01 : (0 : Fin 3) ∈ S ∨ (1 : Fin 3) ∈ S := hS (by decide)
  have h02 : (0 : Fin 3) ∈ S ∨ (2 : Fin 3) ∈ S := hS (by decide)
  have h12 : (1 : Fin 3) ∈ S ∨ (2 : Fin 3) ∈ S := hS (by decide)
  have hle : ∀ a b : Fin 3, a ≠ b → a ∈ S → b ∈ S → False := fun a b hab ha hb => by
    have h2 : ({a, b} : Finset (Fin 3)).card ≤ S.card :=
      Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨ha, Finset.singleton_subset_iff.mpr hb⟩)
    rw [Finset.card_pair hab] at h2
    omega
  rcases h01 with h0 | h1
  · rcases h12 with h1 | h2
    · exact hle 0 1 (by decide) h0 h1
    · exact hle 0 2 (by decide) h0 h2
  · rcases h02 with h0 | h2
    · exact hle 0 1 (by decide) h0 h1
    · exact hle 1 2 (by decide) h1 h2

/-- YES witness: for the reduction terminal list `R` of `K₃`, `vcReductionGraph K₃` has a Steiner
subgraph of at most `|E(K₃)| + 2 = 5` edges. -/
theorem vcReduction_K3_yes {R : List (VCVertex (⊤ : SimpleGraph (Fin 3)))}
    (hR : IsVCTerminalList (⊤ : SimpleGraph (Fin 3)) R) :
    ∃ E : Finset (Sym2 (VCVertex (⊤ : SimpleGraph (Fin 3)))),
      IsSteinerSubgraph (vcReductionGraph (⊤ : SimpleGraph (Fin 3))) R E ∧
      E.card ≤ 5 := by
  rw [show (5 : ℕ) = (⊤ : SimpleGraph (Fin 3)).edgeFinset.card + 2 by rw [card_edgeFinset_K3]]
  exact (exists_isVertexCover_iff_exists_isSteinerSubgraph hR 2).mp
    ⟨{0, 1}, isVertexCover_K3_two, by decide⟩

/-- NO witness: `vcReductionGraph K₃` has no Steiner subgraph of at most `|E(K₃)| + 1 = 4` edges. -/
theorem vcReduction_K3_no {R : List (VCVertex (⊤ : SimpleGraph (Fin 3)))}
    (hR : IsVCTerminalList (⊤ : SimpleGraph (Fin 3)) R) :
    ¬ ∃ E : Finset (Sym2 (VCVertex (⊤ : SimpleGraph (Fin 3)))),
      IsSteinerSubgraph (vcReductionGraph (⊤ : SimpleGraph (Fin 3))) R E ∧
      E.card ≤ 4 := by
  rw [show (4 : ℕ) = (⊤ : SimpleGraph (Fin 3)).edgeFinset.card + 1 by rw [card_edgeFinset_K3]]
  rw [← exists_isVertexCover_iff_exists_isSteinerSubgraph hR 1]
  exact not_exists_isVertexCover_K3_one

/-- Exact unit-weight Steiner optimum on `vcReductionGraph K₃` is `5` (`|E| + τ(K₃) = 3 + 2`). -/
theorem graphSteinerOpt_vcReduction_K3 {R : List (VCVertex (⊤ : SimpleGraph (Fin 3)))}
    (hR : IsVCTerminalList (⊤ : SimpleGraph (Fin 3)) R) :
    graphSteinerOpt (fun _ => 1) (vcReductionGraph (⊤ : SimpleGraph (Fin 3))) R = 5 := by
  have hle : graphSteinerOpt (fun _ => 1) (vcReductionGraph (⊤ : SimpleGraph (Fin 3))) R ≤ 5 := by
    obtain ⟨E, hE, hcard⟩ := vcReduction_K3_yes hR
    have h1 := graphSteinerOpt_le (w := fun _ => 1) hE
    rw [Finset.sum_const, smul_eq_mul, mul_one] at h1
    exact h1.trans hcard
  have hgt : ¬ graphSteinerOpt (fun _ => 1) (vcReductionGraph (⊤ : SimpleGraph (Fin 3))) R ≤ 4 := by
    intro h4
    obtain ⟨E, hE, hsum⟩ :=
      exists_isSteinerSubgraph_sum_eq_graphSteinerOpt (w := fun _ => 1)
        (fun u v => (vcReductionGraph_preconnected (⊤ : SimpleGraph (Fin 3)) u v).some) R
    have hcard : E.card ≤ 4 := by
      have : E.card = ∑ _e ∈ E, 1 := by simp
      omega
    exact vcReduction_K3_no hR ⟨E, hE, hcard⟩
  omega

end CslibFrontierTests.SteinerTreeZelikovsky
