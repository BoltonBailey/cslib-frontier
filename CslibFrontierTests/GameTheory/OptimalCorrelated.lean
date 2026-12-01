/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.GameTheory.Succinct.OptimalCorrelated
import CslibFrontierTests.GameTheory.Correlated

/-!
# Tests for optimal correlated equilibria in succinct games

Checked nonvacuous witnesses and boundary cases for
`CslibFrontier/GameTheory/Succinct/OptimalCorrelated.lean`:
* stars-and-bars dimension and exact compact-LP equivalence on the symmetric traffic-light game;
* positive, negative, and out-of-range (`m > n`) boundary witnesses for `indepSetToCongestionCE`
  on the 3-vertex path `P₃` (`α(P₃) = 2`);
* positive, negative, width-guard boundary, and full-table (`deg ≤ 4`, length `2 ^ (1 + deg)`)
  witnesses for `threeSATThreeToGraphicalCE`.
-/

namespace CslibFrontierTests.GameTheory.OptimalCorrelated

open Cslib.Complexity Cslib.GameTheory Cslib.GameTheory.Succinct
open CslibFrontierTests.GameTheory.Correlated

/-! ### 1. Symmetric compact LP on the 2-player traffic-light game -/

example : Fintype.card (Sym Bool (Fintype.card (Fin 2))) = 3 := by
  rw [card_sym_profiles]
  decide

private theorem traffic_isSymmetric : traffic.IsSymmetric := by
  intro π s i
  have hcases : π = Equiv.refl (Fin 2) ∨ π = Equiv.swap (0 : Fin 2) 1 := by
    by_cases h0 : π 0 = 0
    · left
      ext x
      fin_cases x
      · exact congrArg Fin.val h0
      · have h1 : π 1 ≠ 0 := fun h => by
          have := π.injective (h.trans h0.symm)
          exact absurd this (by decide)
        have hlt : (π 1).val < 2 := (π 1).isLt
        have hne : (π 1).val ≠ 0 := fun hv => h1 (Fin.ext hv)
        change (π 1).val = 1
        omega
    · right
      have h01 : π 0 = 1 := by
        have hlt : (π 0).val < 2 := (π 0).isLt
        have hne : (π 0).val ≠ 0 := fun hv => h0 (Fin.ext hv)
        exact Fin.ext (by omega)
      ext x
      fin_cases x
      · exact congrArg Fin.val h01
      · have h1 : π 1 ≠ 1 := fun h => by
          have := π.injective (h.trans h01.symm)
          exact absurd this (by decide)
        have hlt : (π 1).val < 2 := (π 1).isLt
        have hne : (π 1).val ≠ 1 := fun hv => h1 (Fin.ext hv)
        change (π 1).val = 0
        omega
  rcases hcases with rfl | rfl
  · rfl
  · fin_cases i <;> cases h0 : s 0 <;> cases h1 : s 1 <;>
      simp [traffic, trafficCost, h0, h1]

example : ∃ q : Sym Bool (Fintype.card (Fin 2)) → ℝ,
    IsSymmetricCompactCE traffic q ∧
    ∑ h : Sym Bool (Fintype.card (Fin 2)), q h * traffic.socialCost (repProfile h) ≤ -1 := by
  rw [← exists_isCorrelatedEquilibrium_obj_le_iff_compactLP traffic_isSymmetric
    (socialCost_comp_perm traffic_isSymmetric)]
  refine ⟨trafficLight, traffic_isCorrelatedEquilibrium_trafficLight, ?_⟩
  have hsum : trafficLight.weights.sum (fun s w => w * traffic.socialCost s) = -1 := by
    rw [trafficLight, Convexity.StdSimplex.duple,
      Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _),
      Finsupp.sum_single_index (zero_mul _), Finsupp.sum_single_index (zero_mul _)]
    norm_num [CostGame.socialCost, traffic, trafficCost, Fin.sum_univ_two]
  linarith

/-! ### 2. Atomic congestion optimal-CE witnesses (positive, negative, and `m > n` boundary) -/

/-- The 3-vertex path `0 — 1 — 2`, with independence number `2` (`{0, 2}`). -/
private def path3 : Graph := ⟨[0, 1, 2], [(0, 1), (1, 2)]⟩

private theorem path3_indep2 : (⟨path3, 2⟩ : IndependentSetInstance) ∈ IndependentSet := by
  rw [mem_IndependentSet_iff]
  refine ⟨{0, 2}, fun v hv => by simp [path3] at hv ⊢; omega, ?_, by decide⟩
  intro u hu v hv huv hadj
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hu hv
  rw [Graph.toSimpleGraph_adj] at hadj
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> simp [path3] at huv hadj

private theorem path3_not_indep3 : (⟨path3, 3⟩ : IndependentSetInstance) ∉ IndependentSet := by
  rw [mem_IndependentSet_iff]
  rintro ⟨S, hSV, hS⟩
  have hsub : S ⊆ {0, 1, 2} := fun v hv => by
    have := hSV v hv
    simpa [path3] using this
  have hcard : S.card = 3 := hS.card_eq
  have heq : S = {0, 1, 2} := Finset.eq_of_subset_of_card_le hsub (by rw [hcard]; decide)
  have h0 : (0 : ℕ) ∈ (S : Set ℕ) := by rw [heq]; simp
  have h1 : (1 : ℕ) ∈ (S : Set ℕ) := by rw [heq]; simp
  exact hS.isIndepSet h0 h1 (by decide)
    ((Graph.toSimpleGraph_adj).2 ⟨by decide, Or.inl (by simp [path3])⟩)

example : indepSetToCongestionCE ⟨path3, 2⟩ ∈ CongestionHasCorrelatedCostLe :=
  (indepSetToCongestionCE_mem_iff ⟨path3, 2⟩).2 path3_indep2

example : indepSetToCongestionCE ⟨path3, 3⟩ ∉ CongestionHasCorrelatedCostLe :=
  fun h => path3_not_indep3 ((indepSetToCongestionCE_mem_iff ⟨path3, 3⟩).1 h)

/-- Boundary witness: `m > n` maps directly to `congestionNoInstance` outside the language. -/
example : indepSetToCongestionCE ⟨path3, 4⟩ ∉ CongestionHasCorrelatedCostLe := by
  rw [indepSetToCongestionCE_mem_iff]
  intro h
  have := Graph.le_card_of_mem_IndependentSet h
  simp [path3] at this

/-! ### 3. Graphical optimal-CE witnesses (positive, negative, width guard, full tables) -/

private def sat3Formula : Cslib.Logic.PL.CNF ℕ := [[(0, true), (1, false)], [(1, true)]]
private def unsat3Formula : Cslib.Logic.PL.CNF ℕ := [[(0, true)], [(0, false)]]
private def wideFormula : Cslib.Logic.PL.CNF ℕ := [[(0, true), (1, true), (2, true), (3, true)]]

example : threeSATThreeToGraphicalCE sat3Formula ∈ BinaryGraphicalHasCorrelatedWelfareGe := by
  rw [threeSATThreeToGraphicalCE_mem_iff]
  refine ⟨by decide, fun v => ?_, ⟨fun _ => true, by decide⟩⟩
  by_cases h0 : v = 0
  · subst h0; decide
  · by_cases h1 : v = 1
    · subst h1; decide
    · have : v ∉ sat3Formula.vars := by simp [sat3Formula, Cslib.Logic.PL.CNF.vars, h0, h1]
      simp [List.count_eq_zero.2 this]

example : threeSATThreeToGraphicalCE unsat3Formula ∉ BinaryGraphicalHasCorrelatedWelfareGe := by
  rw [threeSATThreeToGraphicalCE_mem_iff]
  rintro ⟨-, -, σ, hσ⟩
  simp [unsat3Formula, Cslib.Logic.PL.CNF.eval, Cslib.Logic.PL.Clause.eval] at hσ

/-- Guard boundary: a clause of width `4` is rejected by `ThreeSATThree` and mapped outside the
language. -/
example : threeSATThreeToGraphicalCE wideFormula ∉ BinaryGraphicalHasCorrelatedWelfareGe := by
  rw [threeSATThreeToGraphicalCE_mem_iff]
  rintro ⟨hw, -, -⟩
  have := hw [(0, true), (1, true), (2, true), (3, true)] (by simp [wideFormula])
  simp at this

/-- Full explicit `2 ^ (1 + deg(i))` payoff tables with degree `≤ 4` on `sat3Formula`. -/
example (i : Fin (threeSATThreeToGraphicalCE sat3Formula).game.numPlayers) :
    ((threeSATThreeToGraphicalCE sat3Formula).game.neighbors.getD i.val []).length ≤ 4 ∧
    ((threeSATThreeToGraphicalCE sat3Formula).game.payoffTables.getD i.val []).length =
      2 ^ (1 + ((threeSATThreeToGraphicalCE sat3Formula).game.neighbors.getD i.val []).length) :=
  threeSATThreeToGraphicalCE_full_tables sat3Formula i

end CslibFrontierTests.GameTheory.OptimalCorrelated
