/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

public import CslibFrontier.Algorithms.Lean.Simplex.Dantzig
public import CslibFrontier.Algorithms.Lean.Simplex.LinearProgram
public import CslibFrontier.Algorithms.Lean.Simplex.TwoPhase
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Worked examples for the simplex method with Bland's rule

These kernel-checked examples (using no `native_decide`) exercise
`Cslib.Algorithms.Lean.Simplex.Dictionary.simplex` and
`Cslib.Algorithms.Lean.Simplex.twoPhase` over `ℚ`:

1. Chvátal's introductory example ([Chvatal1983], Chapter 2):
   `max 5x₁ + 4x₂ + 3x₃` subject to `2x₁ + 3x₂ + x₃ ≤ 5`, `4x₁ + x₂ + 2x₃ ≤ 11`,
   `3x₁ + 4x₂ + 2x₃ ≤ 8`, `x ≥ 0`. Bland's rule reaches the optimum `13` at `x = (2, 0, 1)` in two
   pivots, and `simplex_slackDictionary_spec` turns the run into the statement that `13` is the
   maximum. The dual solution `slackDual` read off the final dictionary evaluates to
   `y = (1, 0, 1)`, and `isLeast_dotProduct_slackDual` turns the run into the statement that `13`
   is the dual minimum.
2. Chvátal's cycling example ([Chvatal1983], Chapter 3):
   `max 10x₁ - 57x₂ - 9x₃ - 24x₄` subject to
   `x₁/2 - 11x₂/2 - 5x₃/2 + 9x₄ ≤ 0`, `x₁/2 - 3x₂/2 - x₃/2 + x₄ ≤ 0`, `x₁ ≤ 1`, `x ≥ 0`. With
   Dantzig's largest-coefficient rule (`dantzigRun`, ties broken toward the smallest index) the
   method returns to the initial basis after six degenerate pivots, so the hypothesis of
   `basis_ne_of_blandPivot` that the pivots follow Bland's rule cannot be dropped. Bland's rule
   instead reaches the optimum `1` after seven pivots.
3. Edge cases: an unbounded program, a program whose slack dictionary is already optimal, and a
   program with `b ≱ 0`, whose slack dictionary is infeasible (handled by `twoPhase` below).
4. Two-phase simplex (`twoPhase`): infeasible programs with Farkas certificates, an unbounded
   program with `bᵢ < 0`, optimal programs with `bᵢ < 0` (including a degenerate Phase I exit
   where `x₀` stays basic at optimum `0` and `forcePivotX₀` pivots it out), and edge cases
   `m = 0` and `n = 0`.
-/

public section

namespace CslibFrontierTests.Algorithms.Lean.Simplex

open Cslib.Algorithms.Lean.Simplex Dictionary Matrix Finset

/-- The final basis and objective value of an optimal run, if any. -/
def optimum? {ι K : Type*} : Outcome ι K → Option (Finset ι × K)
  | .optimal D => some (D.basis, D.objConst)
  | _ => none

/-- The final dictionary of an optimal run, if any. -/
def final? {ι K : Type*} : Outcome ι K → Option (Dictionary ι K)
  | .optimal D => some D
  | _ => none

/-- Whether a run stopped with an unbounded entering variable. -/
def isUnbounded {ι K : Type*} : Outcome ι K → Bool
  | .unbounded _ _ => true
  | _ => false

/-- Whether a run ran out of fuel. -/
def isOutOfFuel {ι K : Type*} : Outcome ι K → Bool
  | .outOfFuel _ => true
  | _ => false

/-- The dictionary returned by a run, whatever the outcome. -/
def lastDict {ι K : Type*} : Outcome ι K → Dictionary ι K
  | .optimal D => D
  | .unbounded D _ => D
  | .outOfFuel D => D

/-! ### 1. Chvátal's introductory example -/

/-- The constraint matrix of Chvátal's introductory example. -/
def A₁ : Matrix (Fin 3) (Fin 3) ℚ := !![2, 3, 1; 4, 1, 2; 3, 4, 2]
/-- The right-hand side of Chvátal's introductory example. -/
def b₁ : Fin 3 → ℚ := ![5, 11, 8]
/-- The objective of Chvátal's introductory example. -/
def c₁ : Fin 3 → ℚ := ![5, 4, 3]

/-- The simplex method stops at the basis `{x₁, x₃, w₂}` with value `13`. -/
example : optimum? (slackDictionary A₁ b₁ c₁).simplex = some ({0, 2, 4}, 13) := by
  decide +kernel

/-- The optimal basic solution is `x = (2, 0, 1)` with slacks `w = (0, 1, 0)`. -/
example : (final? (slackDictionary A₁ b₁ c₁).simplex).map (·.basicSolution) =
    some ![2, 0, 1, 0, 1, 0] := by
  decide +kernel

/-- Bland's rule needs exactly two pivots here. -/
example : isOutOfFuel (run (slackDictionary A₁ b₁ c₁) 1) = true ∧
    optimum? (run (slackDictionary A₁ b₁ c₁) 2) = some ({0, 2, 4}, 13) := by
  decide +kernel

theorem b₁_nonneg : 0 ≤ b₁ := by
  intro i; fin_cases i <;> simp [b₁]

/-- The run certifies that `13` is the optimum of Chvátal's introductory example. -/
theorem isGreatest_chvatal : IsGreatest ((c₁ ⬝ᵥ ·) '' {x | 0 ≤ x ∧ A₁ *ᵥ x ≤ b₁}) 13 := by
  have hrun : optimum? (slackDictionary A₁ b₁ c₁).simplex = some ({0, 2, 4}, 13) := by
    decide +kernel
  rcases simplex_slackDictionary_spec A₁ b₁ c₁ b₁_nonneg with
    ⟨D, hD, hgr, -⟩ | ⟨⟨D, s, hD⟩, -⟩
  · rw [hD] at hrun
    simp only [optimum?, Option.some.injEq, Prod.mk.injEq] at hrun
    rw [← hrun.2]
    exact hgr
  · rw [hD] at hrun
    simp only [optimum?, reduceCtorEq] at hrun

/-- The dual solution read off the final dictionary, the negated reduced costs of the slacks, is
`(1, 0, 1)`. -/
example : (final? (slackDictionary A₁ b₁ c₁).simplex).map (·.slackDual) = some ![1, 0, 1] := by
  decide +kernel

/-- Independently of the run: `(1, 0, 1)` is dual feasible with value `13`. -/
example : c₁ ≤ ![(1 : ℚ), 0, 1] ᵥ* A₁ ∧ ![(1 : ℚ), 0, 1] ⬝ᵥ b₁ = 13 := by
  refine ⟨fun k => ?_, ?_⟩
  · fin_cases k <;> norm_num [c₁, A₁, vecMul, dotProduct, Fin.sum_univ_succ]
  · norm_num [b₁, dotProduct, Fin.sum_univ_succ]

/-- The run certifies that `(1, 0, 1)` is dual feasible and that `13` is the minimum of the dual
program of Chvátal's introductory example. -/
theorem isLeast_chvatal_dual :
    ![(1 : ℚ), 0, 1] ∈ {y | 0 ≤ y ∧ c₁ ≤ y ᵥ* A₁} ∧
      IsLeast ((· ⬝ᵥ b₁) '' {y | 0 ≤ y ∧ c₁ ≤ y ᵥ* A₁}) 13 := by
  have hrun : (final? (slackDictionary A₁ b₁ c₁).simplex).map (fun D => (D.slackDual, D.objConst))
      = some (![1, 0, 1], 13) := by
    decide +kernel
  rcases h : (slackDictionary A₁ b₁ c₁).simplex with D | ⟨D, s⟩ | D
  · rw [h] at hrun
    simp only [final?, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hrun
    rw [← hrun.1, ← hrun.2]
    exact isLeast_dotProduct_slackDual A₁ b₁ c₁ b₁_nonneg h
  all_goals rw [h] at hrun; simp only [final?, Option.map_none, reduceCtorEq] at hrun

/-! ### 2. Chvátal's cycling example -/

/-- The constraint matrix of Chvátal's cycling example. -/
def A₂ : Matrix (Fin 3) (Fin 4) ℚ :=
  !![1/2, -11/2, -5/2, 9; 1/2, -3/2, -1/2, 1; 1, 0, 0, 0]
/-- The right-hand side of Chvátal's cycling example. -/
def b₂ : Fin 3 → ℚ := ![0, 0, 1]
/-- The objective of Chvátal's cycling example. -/
def c₂ : Fin 4 → ℚ := ![10, -57, -9, -24]

/-- Bland's rule reaches the optimum `1` at the basis `{x₁, x₃, w₁}`. -/
example : optimum? (slackDictionary A₂ b₂ c₂).simplex = some ({0, 2, 4}, 1) := by
  decide +kernel

/-- Bland's rule needs exactly seven pivots here. -/
example : isOutOfFuel (run (slackDictionary A₂ b₂ c₂) 6) = true ∧
    optimum? (run (slackDictionary A₂ b₂ c₂) 7) = some ({0, 2, 4}, 1) := by
  decide +kernel

/-- Dantzig's rule cycles: with fuel `k ≤ 6` the run is still pivoting, and after six degenerate
pivots it is back at the initial basis. -/
example : (List.range 7).map (fun k => isOutOfFuel ((slackDictionary A₂ b₂ c₂).dantzigRun k)) =
    List.replicate 7 true ∧
    (List.range 7).map (fun k => (lastDict ((slackDictionary A₂ b₂ c₂).dantzigRun k)).basis) =
    [{4, 5, 6}, {0, 5, 6}, {0, 1, 6}, {1, 2, 6}, {2, 3, 6}, {3, 4, 6}, {4, 5, 6}] := by
  decide +kernel

/-- The cycle consists of degenerate pivots: the objective value stays `0`. -/
example : (List.range 7).map
    (fun k => (lastDict ((slackDictionary A₂ b₂ c₂).dantzigRun k)).objConst) =
    List.replicate 7 0 := by
  decide +kernel

/-! ### 3. Edge cases -/

/-- `max x` subject to `-x ≤ 1`, `x ≥ 0` is unbounded. -/
example : isUnbounded (slackDictionary !![(-1 : ℚ)] ![1] ![1]).simplex = true := by
  decide +kernel

/-- `max -x` subject to `x ≤ 1`, `x ≥ 0`: the slack dictionary is already optimal, with value
`0` and no pivot. -/
example : optimum? (run (slackDictionary !![(1 : ℚ)] ![1] ![-1]) 0) = some ({1}, 0) := by
  decide +kernel

/-- With `b = (-1)` the slack dictionary is infeasible, so `simplex_slackDictionary_spec` does
not apply; `twoPhase` handles arbitrary `b` below. -/
example : ¬ (slackDictionary !![(1 : ℚ)] ![-1] ![1]).Feasible := by
  rw [feasible_slackDictionary_iff]
  intro h
  have := h 0
  norm_num at this

/-- The fuel bound of `simplex` on Chvátal's examples: `C(6, 3) - 1 = 19` and
`C(7, 3) - 1 = 34` pivots. -/
example : (Fintype.card (Fin (3 + 3))).choose #(slackDictionary A₁ b₁ c₁).basis - 1 = 19 ∧
    (Fintype.card (Fin (4 + 3))).choose #(slackDictionary A₂ b₂ c₂).basis - 1 = 34 := by
  decide +kernel

/-! ### 4. Two-phase simplex method -/

/-- Extract the Farkas certificate of an infeasible `twoPhase` run. -/
def twoPhaseInfeasible? {K : Type*} {m n : ℕ} : TwoPhaseResult K m n → Option (Fin m → K)
  | .infeasible y => some y
  | _ => none

/-- Extract the feasible point and recession ray of an unbounded `twoPhase` run. -/
def twoPhaseUnbounded? {K : Type*} {m n : ℕ} :
    TwoPhaseResult K m n → Option ((Fin n → K) × (Fin n → K))
  | .unbounded x d => some (x, d)
  | _ => none

/-- Extract the primal and dual optima of an optimal `twoPhase` run. -/
def twoPhaseOptimal? {K : Type*} {m n : ℕ} :
    TwoPhaseResult K m n → Option ((Fin n → K) × (Fin m → K))
  | .optimal x y => some (x, y)
  | _ => none

/-- Infeasible LP: `max x` subject to `x ≤ -1`, `x ≥ 0`. -/
def A_inf : Matrix (Fin 1) (Fin 1) ℚ := !![(1 : ℚ)]
/-- Right-hand side of the infeasible example. -/
def b_inf : Fin 1 → ℚ := ![-1]
/-- Objective of the infeasible example. -/
def c_inf : Fin 1 → ℚ := ![1]

/-- `twoPhase` returns the Farkas certificate `y = (1)`. -/
example : twoPhaseInfeasible? (twoPhase A_inf b_inf c_inf) = some ![(1 : ℚ)] := by
  decide +kernel

/-- Independently verifying the Farkas certificate `y = (1)` and empty feasible set. -/
theorem infeasible_example_cert :
    0 ≤ ![(1 : ℚ)] ∧ 0 ≤ ![(1 : ℚ)] ᵥ* A_inf ∧ ![(1 : ℚ)] ⬝ᵥ b_inf < 0 ∧
      {x | 0 ≤ x ∧ A_inf *ᵥ x ≤ b_inf} = ∅ := by
  have hrun : twoPhaseInfeasible? (twoPhase A_inf b_inf c_inf) = some ![(1 : ℚ)] := by
    decide +kernel
  cases h : twoPhase A_inf b_inf c_inf with
  | infeasible y =>
    rw [h] at hrun
    simp only [twoPhaseInfeasible?, Option.some.injEq] at hrun
    have hspec := twoPhase_spec A_inf b_inf c_inf
    rw [h, hrun] at hspec
    exact ⟨hspec.1, hspec.2.1, hspec.2.2, feasibleSet_eq_empty_of_twoPhase_eq_infeasible h⟩
  | unbounded _ _ | optimal _ _ =>
    rw [h] at hrun
    simp only [twoPhaseInfeasible?, reduceCtorEq] at hrun

/-- Two-constraint infeasible LP with mixed-sign `b`: `x₁ + x₂ ≤ 1`, `-x₁ - x₂ ≤ -2`, `x ≥ 0`. -/
def A_inf2 : Matrix (Fin 2) (Fin 2) ℚ := !![1, 1; -1, -1]
/-- Right-hand side of the two-constraint infeasible example. -/
def b_inf2 : Fin 2 → ℚ := ![1, -2]
/-- Objective of the two-constraint infeasible example. -/
def c_inf2 : Fin 2 → ℚ := ![1, 0]

/-- `twoPhase` certifies infeasibility with Farkas certificate `y = (1/2, 1/2)`. -/
example : twoPhaseInfeasible? (twoPhase A_inf2 b_inf2 c_inf2) = some ![(1 / 2 : ℚ), 1 / 2] := by
  decide +kernel

/-- Unbounded LP with `b₀ < 0`: `max x` subject to `-x ≤ -1`, `x ≥ 0`. -/
def A_unb : Matrix (Fin 1) (Fin 1) ℚ := !![(-1 : ℚ)]
/-- Right-hand side of the unbounded example. -/
def b_unb : Fin 1 → ℚ := ![-1]
/-- Objective of the unbounded example. -/
def c_unb : Fin 1 → ℚ := ![1]

/-- `twoPhase` returns the feasible point `x = (1)` and recession ray `d = (1)`. -/
example : twoPhaseUnbounded? (twoPhase A_unb b_unb c_unb) = some (![(1 : ℚ)], ![(1 : ℚ)]) := by
  decide +kernel

/-- The run certifies that `max x` subject to `-x ≤ -1`, `x ≥ 0` is unbounded above. -/
theorem unbounded_example_cert :
    ¬BddAbove ((c_unb ⬝ᵥ ·) '' {x | 0 ≤ x ∧ A_unb *ᵥ x ≤ b_unb}) := by
  have hrun : twoPhaseUnbounded? (twoPhase A_unb b_unb c_unb) = some (![(1 : ℚ)], ![(1 : ℚ)]) := by
    decide +kernel
  cases h : twoPhase A_unb b_unb c_unb with
  | unbounded x d => exact not_bddAbove_of_twoPhase_eq_unbounded h
  | infeasible _ | optimal _ _ =>
    rw [h] at hrun
    simp only [twoPhaseUnbounded?, reduceCtorEq] at hrun

/-- Optimal LP with `b₀ < 0`: `max x` subject to `-x ≤ -1`, `x ≤ 2`, `x ≥ 0`. -/
def A_opt : Matrix (Fin 2) (Fin 1) ℚ := !![(-1 : ℚ); 1]
/-- Right-hand side of the optimal example with `b₀ < 0`. -/
def b_opt : Fin 2 → ℚ := ![-1, 2]
/-- Objective of the optimal example with `b₀ < 0`. -/
def c_opt : Fin 1 → ℚ := ![1]

/-- `twoPhase` returns `x = (2)` and dual optimum `y = (0, 1)`. -/
example : twoPhaseOptimal? (twoPhase A_opt b_opt c_opt) = some (![(2 : ℚ)], ![(0 : ℚ), 1]) := by
  decide +kernel

/-- The run certifies primal `IsGreatest` and dual `IsLeast` at value `2`. -/
theorem optimal_example_cert :
    IsGreatest ((c_opt ⬝ᵥ ·) '' {x | 0 ≤ x ∧ A_opt *ᵥ x ≤ b_opt}) 2 ∧
      IsLeast ((· ⬝ᵥ b_opt) '' {y | 0 ≤ y ∧ c_opt ≤ y ᵥ* A_opt}) 2 := by
  have hrun : twoPhaseOptimal? (twoPhase A_opt b_opt c_opt) =
      some (![(2 : ℚ)], ![(0 : ℚ), 1]) := by
    decide +kernel
  cases h : twoPhase A_opt b_opt c_opt with
  | optimal x y =>
    rw [h] at hrun
    simp only [twoPhaseOptimal?, Option.some.injEq, Prod.mk.injEq] at hrun
    have hcert := isGreatest_isLeast_of_twoPhase_eq_optimal h
    rw [hrun.1, hrun.2] at hcert
    have hcx : c_opt ⬝ᵥ ![(2 : ℚ)] = 2 := by norm_num [c_opt, dotProduct]
    have hyb : ![(0 : ℚ), 1] ⬝ᵥ b_opt = 2 := by
      norm_num [b_opt, dotProduct, Fin.sum_univ_two]
    rwa [hcx, hyb] at hcert
  | infeasible _ | unbounded _ _ =>
    rw [h] at hrun
    simp only [twoPhaseOptimal?, reduceCtorEq] at hrun

/-- Degenerate Phase I boundary case: `-x₁ - 2x₂ ≤ -2`, `x₁ + x₂ ≤ 1`, `x ≥ 0`. Here Phase I
terminates at `0` with `x₀` still in the basis, exercising `forcePivotX₀`. -/
def A_deg : Matrix (Fin 2) (Fin 2) ℚ := !![-1, -2; 1, 1]
/-- Right-hand side of the degenerate Phase I example. -/
def b_deg : Fin 2 → ℚ := ![-2, 1]
/-- Objective of the degenerate Phase I example. -/
def c_deg : Fin 2 → ℚ := ![1, 1]

/-- Phase I terminates at optimum `0` with `x₀` (index `2`) still basic, so `forcePivotX₀` runs. -/
example : (final? (phaseOneDict A_deg b_deg).simplex).map
      (fun D => (decide (Fin.castAdd 2 (Fin.last 2) ∈ D.basis), D.objConst)) = some (true, 0) := by
  decide +kernel

/-- After `forcePivotX₀` and `dropX₀`, Phase II certifies `x = (0, 1)` and `y = (0, 1)`. -/
example : twoPhaseOptimal? (twoPhase A_deg b_deg c_deg) =
    some (![(0 : ℚ), 1], ![(0 : ℚ), 1]) := by
  decide +kernel

/-- Edge case `m = 0` (unbounded): `max x` subject to `x ≥ 0`. -/
example : twoPhaseUnbounded?
    (twoPhase (Matrix.of fun (_ : Fin 0) (_ : Fin 1) => (0 : ℚ)) Fin.elim0 ![1]) =
    some (![(0 : ℚ)], ![(1 : ℚ)]) := by
  decide +kernel

/-- Edge case `m = 0` (optimal): `max -x` subject to `x ≥ 0` attains `0` at `x = (0)`. -/
example : twoPhaseOptimal?
    (twoPhase (Matrix.of fun (_ : Fin 0) (_ : Fin 1) => (0 : ℚ)) Fin.elim0 ![-1]) =
    some (![(0 : ℚ)], Fin.elim0) := by
  decide +kernel

/-- Edge case `n = 0` (infeasible): `0 ≤ -1` is certified infeasible by `y = (1)`. -/
example : twoPhaseInfeasible?
    (twoPhase (Matrix.of fun (_ : Fin 1) (_ : Fin 0) => (0 : ℚ)) ![-1] Fin.elim0) =
    some ![(1 : ℚ)] := by
  decide +kernel

/-- Edge case `n = 0` (optimal): `0 ≤ 1` is optimal with `y = (0)`. -/
example : twoPhaseOptimal?
    (twoPhase (Matrix.of fun (_ : Fin 1) (_ : Fin 0) => (0 : ℚ)) ![1] Fin.elim0) =
    some (Fin.elim0, ![(0 : ℚ)]) := by
  decide +kernel

/-- Edge case `m = 0, n = 0`: vacuously optimal. -/
example : twoPhaseOptimal?
    (twoPhase (Matrix.of fun (_ : Fin 0) (_ : Fin 0) => (0 : ℚ)) Fin.elim0 Fin.elim0) =
    some (Fin.elim0, Fin.elim0) := by
  decide +kernel

end CslibFrontierTests.Algorithms.Lean.Simplex
