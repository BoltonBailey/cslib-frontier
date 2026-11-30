/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Algorithms.Lean.MaxFlow.SeparableHistogramTransport
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum

/-!
# Separable histogram transport tests

Client checks with ordinary imports: the cost of the flow induced by a positive-mass plan that
changes both coordinates, the lower bound applied to a coupling that is not integral, and the
integral plan behind a minimum-cost flow.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.SeparableHistogramTransport

open Cslib.Algorithms.Lean.MaxFlow

private def pEx : (Fin 2 → Fin 2) → ℕ := fun x => if x = 0 then 1 else 0
private def qEx : (Fin 2 → Fin 2) → ℕ := fun x => if x = 1 then 1 else 0
private def planEx : (Fin 2 → Fin 2) → (Fin 2 → Fin 2) → ℕ :=
  fun a b => if a = 0 ∧ b = 1 then 1 else 0
private def costEx : Fin 2 → Fin 2 → Fin 2 → ℕ :=
  fun s u v => if u = v then 0 else s.val + 1

private theorem planEx_isIntegral : IsIntegralTransportPlan pEx qEx planEx :=
  ⟨by decide, by decide⟩

-- Moving one unit from `(0, 0)` to `(1, 1)` costs `1 + 2`.
example :
    (flowOfIntegralPlan (k := 1) costEx planEx_isIntegral (by decide)).totalCost = 3 := by
  rw [totalCost_flowOfIntegralPlan]
  exact_mod_cast (by decide : separablePlanCost costEx planEx = 3)

private theorem sum_one : ∑ _a : Fin 2 → Fin 2, 1 = 4 := by decide

private theorem unitPlan_isIntegral : IsIntegralTransportPlan (d := 2) (L := 2)
    (fun _ => 1) (fun _ => 1) (fun a b => if a = b then 1 else 0) :=
  ⟨by decide, by decide⟩

-- The coupling of the unit histograms with every entry `1 / 4` has cost `6`, so a minimum-cost
-- flow costs at most `6`.
private theorem totalCost_le_six
    {f : (separableGridCostNetwork (d := 2) (L := 2) 4 (fun _ => 1) (fun _ => 1) costEx).Flow}
    (hf : f.IsMinCost) : (f.totalCost : ℝ) ≤ 6 := by
  refine (totalCost_le_realCoupling_of_isMinCost sum_one hf (W := fun _ _ => 1 / 4)
    (fun _ _ => by norm_num) (fun _ => by norm_num) (fun _ => by norm_num)).trans_eq ?_
  simp only [← Finset.mul_sum, ← Nat.cast_sum]
  rw [show ∑ a, ∑ b, separablePairCost costEx a b = 24 by decide]
  norm_num

-- A minimum-cost flow exists, and some integral plan has the same cost.
example : ∃ M : (Fin 2 → Fin 2) → (Fin 2 → Fin 2) → ℕ,
    IsIntegralTransportPlan (fun _ => 1) (fun _ => 1) M ∧ separablePlanCost costEx M ≤ 6 := by
  obtain ⟨f, -, hf, -⟩ := CostNetwork.exists_isMinCost_of_feasible
    ⟨flowOfIntegralPlan costEx unitPlan_isIntegral sum_one⟩
  obtain ⟨M, hM, hcost⟩ := exists_integralPlan_of_flow f
  have h := totalCost_le_six hf
  rw [← hcost] at h
  exact ⟨M, hM, by exact_mod_cast h⟩

end CslibFrontierTests.SeparableHistogramTransport
