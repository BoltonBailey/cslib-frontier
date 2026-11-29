/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

import CslibFrontier.Algorithms.Lean.MaxFlow.SeparableHistogramTransport

/-!
# Separable Histogram Transport Smoke Tests

Ordinary-import regression tests exercising `flowOfIntegralPlan` and
`totalCost_flowOfIntegralPlan_eq` on a concrete positive-mass transport plan with a changed
coordinate and nonzero cost.
-/

namespace CslibFrontierTests.SeparableHistogramTransport

open Cslib.Algorithms.Lean.MaxFlow

private def pEx : (Fin 2 → Fin 2) → ℕ := fun x => if x = 0 then 1 else 0
private def qEx : (Fin 2 → Fin 2) → ℕ := fun x => if x = 1 then 1 else 0
private def planEx : (Fin 2 → Fin 2) → (Fin 2 → Fin 2) → ℕ :=
  fun a b => if a = 0 ∧ b = 1 then 1 else 0
private def costEx : Fin 2 → Fin 2 → Fin 2 → ℕ :=
  fun s u v => if u = v then 0 else s.val + 1

private theorem planEx_isIntegral : IsIntegralTransportPlan pEx qEx planEx := by
  refine ⟨fun a => ?_, fun b => ?_⟩
  · by_cases ha : a = 0
    · subst ha
      simp only [pEx, planEx, ↓reduceIte, true_and]
      rw [Finset.sum_eq_single 1]
      · simp
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [pEx, ha, ↓reduceIte]
      refine Finset.sum_eq_zero fun b _ => ?_
      simp [planEx, ha]
  · by_cases hb : b = 1
    · subst hb
      simp only [qEx, planEx, ↓reduceIte, and_true]
      rw [Finset.sum_eq_single 0]
      · simp
      · intro a _ ha; simp [ha]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [qEx, hb, ↓reduceIte]
      refine Finset.sum_eq_zero fun a _ => ?_
      simp [planEx, hb]

private theorem sum_pEx : ∑ a : Fin 2 → Fin 2, pEx a = 1 := by
  rw [Finset.sum_eq_single 0]
  · simp [pEx]
  · intro a _ ha; simp [pEx, ha]
  · intro h; exact absurd (Finset.mem_univ _) h

example :
    (flowOfIntegralPlan costEx planEx_isIntegral sum_pEx).totalCost = 3 := by
  rw [totalCost_flowOfIntegralPlan, separablePlanCost, Nat.cast_sum]
  rw [Finset.sum_eq_single 0]
  · rw [Nat.cast_sum, Finset.sum_eq_single 1]
    · simp only [planEx, ↓reduceIte, true_and, one_mul, separablePairCost, costEx]
      decide
    · intro b _ hb; simp [planEx, hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro a _ ha
    rw [Nat.cast_sum]
    refine Finset.sum_eq_zero fun b _ => ?_
    simp [planEx, ha]
  · intro h; exact absurd (Finset.mem_univ _) h

end CslibFrontierTests.SeparableHistogramTransport
