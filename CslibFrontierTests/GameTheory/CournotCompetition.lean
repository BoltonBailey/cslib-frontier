/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

public import CslibFrontier.GameTheory.Strategic.CournotCompetition
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.NormNum

/-!
# Cournot quantity competition and monopoly-to-oligopoly bounds

Checked witnesses exercising `CslibFrontier.GameTheory.Strategic.CournotCompetition`
([TardosVazirani2007], Exercise 1.7, pp. 27–28):

1. **Duopoly (`n = 2`) with `linearDemand` (`p(d) = 1 - d`)**: unique pure Nash equilibrium
   `q = (1 / 3, 1 / 3)` with total revenue `2 / 9`, monopoly income `1 / 4`, and exact attainment
   of the sharp `(n + 1)² / (4 n) = 9 / 8` bound (`1 / 4 = (9 / 8) * (2 / 9) ≤ 2 * (2 / 9)`).
2. **Concave quadratic demand (`p(d) = 1 - d²`)**: verifies `p''(d) = -2 ≤ 0` and checks the
   `n = 3` equilibrium bound via `monopolyRevenue_le_card_mul_cournotTotalRevenue`.
3. **Boundary witness (`n = 2` non-equilibrium profile)**: verifies `(1 / 4, 1 / 4)` (the monopoly
   total supply split evenly) is NOT a pure Nash equilibrium of `cournotGame (Fin 2) linearDemand`.
-/

public section

namespace CslibFrontierTests.GameTheory.CournotCompetition

open Cslib.GameTheory

/-! ### 1. Duopoly (`n = 2`) with `linearDemand` attaining the sharp `9 / 8` bound -/

noncomputable def duopolyEq : Fin 2 → {x : ℝ // 0 ≤ x} :=
  fun _ => ⟨1 / 3, by norm_num⟩

theorem duopoly_linearDemand_witness :
    (cournotGame (Fin 2) linearDemand).IsPureNash duopolyEq ∧
    cournotTotalRevenue linearDemand duopolyEq = 2 / 9 ∧
    (1 / 2 : ℝ) * linearDemand (1 / 2) =
      (9 / 8 : ℝ) * cournotTotalRevenue linearDemand duopolyEq := by
  have hne : (cournotGame (Fin 2) linearDemand).IsPureNash duopolyEq := by
    rw [isPureNash_cournotGame_linearDemand_iff]
    intro i
    simp [duopolyEq]
    norm_num
  have hrev : cournotTotalRevenue linearDemand duopolyEq = 2 / 9 := by
    rw [cournotTotalRevenue_linearDemand_of_isPureNash hne]
    norm_num
  refine ⟨hne, hrev, ?_⟩
  rw [hrev, linearDemand_monopoly_at_half]
  norm_num

/-! ### 2. Boundary witness: split monopoly `(1 / 4, 1 / 4)` is not a Nash equilibrium -/

noncomputable def splitMonopoly : Fin 2 → {x : ℝ // 0 ≤ x} :=
  fun _ => ⟨1 / 4, by norm_num⟩

theorem splitMonopoly_not_isPureNash :
    ¬ (cournotGame (Fin 2) linearDemand).IsPureNash splitMonopoly := by
  rw [isPureNash_cournotGame_linearDemand_iff]
  intro h
  have h0 := h 0
  simp [splitMonopoly] at h0
  norm_num at h0

/-! ### 3. Applying Exercise 1.7(b) directly via `p'' ≤ 0` on `p(d) = 1 - d²` -/

def quadDemand (d : ℝ) : ℝ := 1 - d ^ 2

theorem quadDemand_monopoly_le_three_mul (q : Fin 3 → {x : ℝ // 0 ≤ x})
    (hq : (cournotGame (Fin 3) quadDemand).IsPureNash q)
    (d : ℝ) (hd : 0 ≤ d) :
    d * quadDemand d ≤ 3 * cournotTotalRevenue quadDemand q := by
  have hp_hasDeriv : ∀ x : ℝ, HasDerivAt quadDemand (-2 * x) x := fun x => by
    have h' : HasDerivAt (fun d : ℝ => 1 - d ^ 2) (0 - (2 : ℕ) * x ^ (2 - 1)) x :=
      (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_pow 2 x)
    have h'' : HasDerivAt (fun d : ℝ => 1 - d ^ 2) (-2 * x) x := by
      simpa [mul_comm] using h'
    exact h''
  have hderiv : deriv quadDemand = fun x => -2 * x := funext fun x => (hp_hasDeriv x).deriv
  have hp_cont : ContinuousOn quadDemand (Set.Ici 0) :=
    (fun x _ => (hp_hasDeriv x).continuousAt.continuousWithinAt)
  have hp_diff : DifferentiableOn ℝ quadDemand (Set.Ioi 0) :=
    fun x _ => (hp_hasDeriv x).differentiableAt.differentiableWithinAt
  have hp'_hasDeriv : ∀ x : ℝ, HasDerivAt (deriv quadDemand) (-2) x := fun x => by
    rw [hderiv]
    simpa using (hasDerivAt_id x).const_mul (-2 : ℝ)
  have hp'_diff : DifferentiableOn ℝ (deriv quadDemand) (Set.Ioi 0) :=
    fun x _ => (hp'_hasDeriv x).differentiableAt.differentiableWithinAt
  have hp''_nonpos : ∀ x ∈ Set.Ioi (0 : ℝ), deriv (deriv quadDemand) x ≤ 0 := fun x _ => by
    rw [(hp'_hasDeriv x).deriv]
    norm_num
  have hbound := monopolyRevenue_le_card_mul_cournotTotalRevenue hp_cont hp_diff hp'_diff
    hp''_nonpos hq hd
  simpa using hbound

end CslibFrontierTests.GameTheory.CournotCompetition
