/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

public import CslibFrontier.GameTheory.Cooperative.SpanningTreeCore
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Minimum spanning tree cost-sharing games and Bird's core rule

Checked witnesses exercising `CslibFrontier.GameTheory.Cooperative.SpanningTreeCore`
([TardosVazirani2007], Exercise 1.8, p. 28):

1. **3-agent metric instance (`Fin 3`, root `none`)**: symmetric edge costs satisfying the triangle
   inequality, explicit minimum spanning tree with edges `(none, 0)`, `(0, 1)`, `(none, 2)` of
   total weight `6`, exact Bird cost shares `![2, 1, 3]` verified in the core (`birdShare_inCore`),
   and subadditivity (`spanningTreeGame_isSubadditive`).
2. **Non-MST boundary witness**: the suboptimal star tree on the same 3-agent metric graph has
   total weight `8 > 6 = c(univ)`, so its Bird allocation fails budget balance and does not lie in
   the core, confirming that `IsMST` is required in `birdShare_inCore`.
3. **Non-metric boundary witness**: a 2-agent instance (`none-0 = 10`, `none-1 = 1`, `0-1 = 1`)
   violating the triangle inequality (`10 > 1 + 1`), verifying that `birdShare_inCore` still holds
   and yields the exact core allocation `(1, 1)`.
-/

public section

namespace CslibFrontierTests.GameTheory.SpanningTreeCore

open Cslib.GameTheory SimpleGraph

/-! ### 1. 3-agent metric instance (`Fin 3` with root `none`) -/

/-- Symmetric metric edge costs on `Option (Fin 3)`:
`none-0 = 2`, `none-1 = 3`, `none-2 = 3`, `0-1 = 1`, `0-2 = 4`, `1-2 = 4`. -/
def metricW : Sym2 (Option (Fin 3)) → ℝ :=
  Sym2.lift ⟨fun x y =>
    match x, y with
    | none, some 0 | some 0, none => 2
    | none, some 1 | some 1, none => 3
    | none, some 2 | some 2, none => 3
    | some 0, some 1 | some 1, some 0 => 1
    | some 0, some 2 | some 2, some 0 => 4
    | some 1, some 2 | some 2, some 1 => 4
    | _, _ => 0,
    by
      intro x y
      rcases x with _ | x <;> rcases y with _ | y
      · rfl
      · fin_cases y <;> rfl
      · fin_cases x <;> rfl
      · fin_cases x <;> fin_cases y <;> rfl⟩

/-- Explicit MST on `Option (Fin 3)` with edges `(none, 0)`, `(0, 1)`, `(none, 2)` of total weight
`2 + 1 + 3 = 6`. -/
private def metricTree : SimpleGraph (Option (Fin 3)) :=
  SimpleGraph.fromRel fun x y =>
    (x = some 0 ∧ y = none) ∨ (x = some 1 ∧ y = some 0) ∨ (x = some 2 ∧ y = none)

private instance : DecidableRel metricTree.Adj := by
  unfold metricTree
  infer_instance

private theorem metricTree_isTree : metricTree.IsTree := by
  let p : Fin 4 → Fin 4 := ![0, 0, 1, 0]
  have hp : ∀ i : Fin 4, i ≠ 0 → p i < i := by decide
  let e : Option (Fin 3) ≃ Fin 4 :=
    { toFun := fun | none => 0 | some i => i.succ
      invFun := fun i => if h : i = 0 then none else some (i.pred h)
      left_inv := fun x => by cases x with | none => rfl | some i => simp
      right_inv := fun i => by fin_cases i <;> rfl }
  have hiso : metricTree ≃g SimpleGraph.parentTree p :=
    { toEquiv := e
      map_rel_iff' := by
        intro x y
        rw [SimpleGraph.parentTree_adj hp]
        rcases x with _ | x <;> rcases y with _ | y
        · decide
        · fin_cases y <;> decide
        · fin_cases x <;> decide
        · fin_cases x <;> fin_cases y <;> decide }
  have hpt : (SimpleGraph.parentTree p).IsTree := SimpleGraph.parentTree_isTree hp
  have hconn : metricTree.Connected := hiso.connected_iff.mpr hpt.connected
  have hcard : metricTree.edgeFinset.card + 1 = Fintype.card (Option (Fin 3)) := by decide
  rw [isTree_iff_connected_and_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    ← edgeFinset_card]
  exact ⟨hconn, hcard⟩

private theorem edgeWeightSum_metricTree : edgeWeightSum metricTree metricW = 6 := by
  rw [edgeWeightSum_eq_sum_edgeFinset]
  have hfin : metricTree.edgeFinset =
      {s(some (0 : Fin 3), none), s(some 1, some 0), s(some 2, none)} := by decide
  rw [hfin]
  simp [metricW]
  norm_num

private theorem metricTree_isMST :
    IsMST (⊤ : SimpleGraph (Option (Fin 3))) metricW metricTree := by
  refine ⟨⟨le_top, metricTree_isTree⟩, fun T' hT' => ?_⟩
  classical
  rw [edgeWeightSum_metricTree, ← sum_birdShare_eq_edgeWeightSum hT'.2 metricW, Fin.sum_univ_three]
  have h01_ne : ¬ (hT'.2.parent none (some (0 : Fin 3)) = some 1 ∧
      hT'.2.parent none (some (1 : Fin 3)) = some 0) := by
    rintro ⟨h0, h1⟩
    have hl0 := hT'.2.length_pathTo_parent none (Option.some_ne_none (0 : Fin 3))
    have hl1 := hT'.2.length_pathTo_parent none (Option.some_ne_none (1 : Fin 3))
    rw [h0] at hl0
    rw [h1] at hl1
    omega
  have h2 : 3 ≤ birdShare hT'.2 metricW 2 := by
    have hadj := hT'.2.adj_parent none (Option.some_ne_none (2 : Fin 3))
    rw [birdShare_eq]
    generalize hT'.2.parent none (some (2 : Fin 3)) = y at hadj ⊢
    rcases y with _ | y
    · simp [metricW]
    · fin_cases y
      · simp [metricW]; norm_num
      · simp [metricW]; norm_num
      · exact absurd rfl hadj.ne
  have h01 : 3 ≤ birdShare hT'.2 metricW 0 + birdShare hT'.2 metricW 1 := by
    have hadj0 := hT'.2.adj_parent none (Option.some_ne_none (0 : Fin 3))
    have hadj1 := hT'.2.adj_parent none (Option.some_ne_none (1 : Fin 3))
    rw [birdShare_eq, birdShare_eq]
    generalize hp0 : hT'.2.parent none (some (0 : Fin 3)) = y0 at hadj0 h01_ne ⊢
    generalize hp1 : hT'.2.parent none (some (1 : Fin 3)) = y1 at hadj1 h01_ne ⊢
    rcases y0 with _ | y0 <;> rcases y1 with _ | y1
    · simp [metricW]
    · fin_cases y1
      · simp [metricW]; norm_num
      · exact absurd rfl hadj1.ne
      · simp [metricW]; norm_num
    · fin_cases y0
      · exact absurd rfl hadj0.ne
      · simp [metricW]
      · simp [metricW]
    · fin_cases y0 <;> fin_cases y1
      · exact absurd rfl hadj0.ne
      · exact absurd rfl hadj0.ne
      · exact absurd rfl hadj0.ne
      · exact absurd ⟨rfl, rfl⟩ h01_ne
      · exact absurd rfl hadj1.ne
      · simp [metricW]; norm_num
      · simp [metricW]; norm_num
      · exact absurd rfl hadj1.ne
      · simp [metricW]; norm_num
  linarith

private theorem metricTree_parent :
    metricTree_isTree.parent none (some (0 : Fin 3)) = none ∧
    metricTree_isTree.parent none (some (1 : Fin 3)) = some 0 ∧
    metricTree_isTree.parent none (some (2 : Fin 3)) = none := by
  have h0 : metricTree_isTree.parent none (some (0 : Fin 3)) = none := by
    rcases (metricTree_isTree.adj_iff_parent none).mp
        (show metricTree.Adj (some (0 : Fin 3)) none by decide) with ⟨_, h⟩ | ⟨hne, _⟩
    · exact h
    · exact absurd rfl hne
  have h1 : metricTree_isTree.parent none (some (1 : Fin 3)) = some 0 := by
    rcases (metricTree_isTree.adj_iff_parent none).mp
        (show metricTree.Adj (some (1 : Fin 3)) (some 0) by decide) with ⟨_, h⟩ | ⟨_, h⟩
    · exact h
    · rw [h0] at h; exact absurd h (by decide)
  have h2 : metricTree_isTree.parent none (some (2 : Fin 3)) = none := by
    rcases (metricTree_isTree.adj_iff_parent none).mp
        (show metricTree.Adj (some (2 : Fin 3)) none by decide) with ⟨_, h⟩ | ⟨hne, _⟩
    · exact h
    · exact absurd rfl hne
  exact ⟨h0, h1, h2⟩

/-- Checked metric witness of NRTV Exercise 1.8: Bird's allocation on `metricTree` is `![2, 1, 3]`
and lies in the core of `spanningTreeGame metricW`. -/
theorem metric_birdShare_inCore :
    (spanningTreeGame metricW).InCore ![2, 1, 3] ∧
    (spanningTreeGame metricW).IsSubadditive := by
  have hbird : birdShare metricTree_isMST.1.2 metricW = ![2, 1, 3] := by
    obtain ⟨h0, h1, h2⟩ := metricTree_parent
    funext i
    fin_cases i
    · simp [birdShare_eq, h0, metricW]
    · simp [birdShare_eq, h1, metricW]
    · simp [birdShare_eq, h2, metricW]
  exact ⟨hbird ▸ birdShare_inCore metricTree_isMST, spanningTreeGame_isSubadditive metricW⟩

/-! ### 2. Boundary witness: suboptimal spanning tree fails `InCore` -/

/-- The star tree connecting every agent directly to `none` has weight `2 + 3 + 3 = 8 > 6`. -/
def starTree : SimpleGraph (Option (Fin 3)) :=
  SimpleGraph.fromRel fun x y => y = none ∧ x ≠ none

private instance : DecidableRel starTree.Adj := by
  unfold starTree
  infer_instance

theorem starTree_isTree : starTree.IsTree := by
  let p : Fin 4 → Fin 4 := fun _ => 0
  have hp : ∀ i : Fin 4, i ≠ 0 → p i < i := by decide
  let e : Option (Fin 3) ≃ Fin 4 :=
    { toFun := fun | none => 0 | some i => i.succ
      invFun := fun i => if h : i = 0 then none else some (i.pred h)
      left_inv := fun x => by cases x with | none => rfl | some i => simp
      right_inv := fun i => by fin_cases i <;> rfl }
  have hiso : starTree ≃g SimpleGraph.parentTree p :=
    { toEquiv := e
      map_rel_iff' := by
        intro x y
        rw [SimpleGraph.parentTree_adj hp]
        rcases x with _ | x <;> rcases y with _ | y
        · decide
        · fin_cases y <;> decide
        · fin_cases x <;> decide
        · fin_cases x <;> fin_cases y <;> decide }
  have hpt : (SimpleGraph.parentTree p).IsTree := SimpleGraph.parentTree_isTree hp
  have hconn : starTree.Connected := hiso.connected_iff.mpr hpt.connected
  have hcard : starTree.edgeFinset.card + 1 = Fintype.card (Option (Fin 3)) := by decide
  rw [isTree_iff_connected_and_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    ← edgeFinset_card]
  exact ⟨hconn, hcard⟩

/-- The Bird allocation of the non-MST `starTree` is NOT in the core (sum `8 ≠ 6`). -/
theorem starTree_not_inCore :
    ¬ (spanningTreeGame metricW).InCore (birdShare starTree_isTree metricW) := by
  intro ⟨hbal, _⟩
  rw [sum_birdShare_eq_edgeWeightSum, spanningTreeGame_cost,
    coalitionMstCost_univ_eq_of_isMST metricTree_isMST, edgeWeightSum_metricTree] at hbal
  have hstar : edgeWeightSum starTree metricW = 8 := by
    rw [edgeWeightSum_eq_sum_edgeFinset]
    have hfin : starTree.edgeFinset =
        {s(some (0 : Fin 3), none), s(some 1, none), s(some 2, none)} := by decide
    rw [hfin]
    simp [metricW]
    norm_num
  linarith

/-! ### 3. Boundary witness: non-metric costs violating the triangle inequality -/

/-- Edge costs on `Option (Fin 2)` violating the triangle inequality:
`none-0 = 10 > 1 + 1 = (none-1) + (1-0)`. -/
def nonMetricW : Sym2 (Option (Fin 2)) → ℝ :=
  Sym2.lift ⟨fun x y =>
    match x, y with
    | none, some 0 | some 0, none => 10
    | none, some 1 | some 1, none => 1
    | some 0, some 1 | some 1, some 0 => 1
    | _, _ => 0,
    by
      intro x y
      rcases x with _ | x <;> rcases y with _ | y
      · rfl
      · fin_cases y <;> rfl
      · fin_cases x <;> rfl
      · fin_cases x <;> fin_cases y <;> rfl⟩

private def nonMetricTree : SimpleGraph (Option (Fin 2)) :=
  SimpleGraph.fromRel fun x y => (x = some 1 ∧ y = none) ∨ (x = some 0 ∧ y = some 1)

private instance : DecidableRel nonMetricTree.Adj := by
  unfold nonMetricTree
  infer_instance

private theorem nonMetricTree_isTree : nonMetricTree.IsTree := by
  let p : Fin 3 → Fin 3 := ![0, 0, 1]
  have hp : ∀ i : Fin 3, i ≠ 0 → p i < i := by decide
  let e : Option (Fin 2) ≃ Fin 3 :=
    { toFun := fun | none => 0 | some 1 => 1 | some 0 => 2
      invFun := fun | 0 => none | 1 => some 1 | 2 => some 0
      left_inv := fun x => by
        rcases x with _ | x
        · rfl
        · fin_cases x <;> rfl
      right_inv := fun i => by fin_cases i <;> rfl }
  have hiso : nonMetricTree ≃g SimpleGraph.parentTree p :=
    { toEquiv := e
      map_rel_iff' := by
        intro x y
        rw [SimpleGraph.parentTree_adj hp]
        rcases x with _ | x <;> rcases y with _ | y
        · decide
        · fin_cases y <;> decide
        · fin_cases x <;> decide
        · fin_cases x <;> fin_cases y <;> decide }
  have hpt : (SimpleGraph.parentTree p).IsTree := SimpleGraph.parentTree_isTree hp
  have hconn : nonMetricTree.Connected := hiso.connected_iff.mpr hpt.connected
  have hcard : nonMetricTree.edgeFinset.card + 1 = Fintype.card (Option (Fin 2)) := by decide
  rw [isTree_iff_connected_and_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    ← edgeFinset_card]
  exact ⟨hconn, hcard⟩

/-- Bird's rule still yields a core allocation `![1, 1]` when the triangle inequality fails
(`nonMetricW s(none, some 0) = 10 > 1 + 1`). -/
theorem nonMetric_birdShare_inCore :
    nonMetricW s(none, some (0 : Fin 2)) >
      nonMetricW s(none, some (1 : Fin 2)) + nonMetricW s(some (1 : Fin 2), some (0 : Fin 2)) ∧
    (spanningTreeGame nonMetricW).InCore ![1, 1] := by
  have hMST : IsMST (⊤ : SimpleGraph (Option (Fin 2))) nonMetricW nonMetricTree := by
    refine ⟨⟨le_top, nonMetricTree_isTree⟩, fun T' hT' => ?_⟩
    classical
    have hsum_nm : edgeWeightSum nonMetricTree nonMetricW = 2 := by
      rw [edgeWeightSum_eq_sum_edgeFinset]
      have hfin : nonMetricTree.edgeFinset = {s(some (1 : Fin 2), none), s(some 0, some 1)} := by
        decide
      rw [hfin]
      simp [nonMetricW]
      norm_num
    rw [hsum_nm, ← sum_birdShare_eq_edgeWeightSum hT'.2 nonMetricW, Fin.sum_univ_two]
    have hge1 : ∀ i : Fin 2, 1 ≤ birdShare hT'.2 nonMetricW i := fun i => by
      have hadj := hT'.2.adj_parent none (Option.some_ne_none i)
      rw [birdShare_eq]
      generalize hT'.2.parent none (some i) = y at hadj ⊢
      fin_cases i <;> rcases y with _ | y
      · simp [nonMetricW]
      · fin_cases y
        · exact absurd rfl hadj.ne
        · simp [nonMetricW]
      · simp [nonMetricW]
      · fin_cases y
        · simp [nonMetricW]
        · exact absurd rfl hadj.ne
    linarith [hge1 0, hge1 1]
  have hbird : birdShare hMST.1.2 nonMetricW = ![1, 1] := by
    have h1 : nonMetricTree_isTree.parent none (some (1 : Fin 2)) = none := by
      rcases (nonMetricTree_isTree.adj_iff_parent none).mp
          (show nonMetricTree.Adj (some (1 : Fin 2)) none by decide) with ⟨_, h⟩ | ⟨hne, _⟩
      · exact h
      · exact absurd rfl hne
    have h0 : nonMetricTree_isTree.parent none (some (0 : Fin 2)) = some 1 := by
      rcases (nonMetricTree_isTree.adj_iff_parent none).mp
          (show nonMetricTree.Adj (some (0 : Fin 2)) (some 1) by decide) with ⟨_, h⟩ | ⟨_, h⟩
      · exact h
      · rw [h1] at h; exact absurd h (by decide)
    funext i
    fin_cases i
    · simp [birdShare_eq, h0, nonMetricW]
    · simp [birdShare_eq, h1, nonMetricW]
  refine ⟨by simp [nonMetricW]; norm_num, hbird ▸ birdShare_inCore hMST⟩

end CslibFrontierTests.GameTheory.SpanningTreeCore
