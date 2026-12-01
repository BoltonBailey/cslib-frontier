/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

import CslibFrontier.Computability.Circuit.Linear.Basic

/-!
# Ordinary-Import Regression Tests for Linear Circuits

Demonstrates path-multiplicity separation between `OR`, `SUM`, and `XOR` on a two-path diamond
circuit (`0 → 1 → 3` and `0 → 2 → 3`): `OR` accepts the `1 × 1` `true` matrix, `SUM` counts `2`,
and `XOR` cancels to `0` (computing the `1 × 1` `false` matrix).
-/

namespace CslibFrontierTests.Computability.Circuit.Linear

open Cslib.Circuits.Linear

/-- Two-path diamond circuit on `Fin 4`: input `0`, middle gates `1, 2`, output `3`, with edges
`0 → 1`, `0 → 2`, `1 → 3`, `2 → 3`. -/
private def twoPathCircuit : LinearCircuit Unit Unit (Fin 4) where
  edges := {(0, 1), (0, 2), (1, 3), (2, 3)}
  inp := ⟨fun _ => 0, fun _ _ _ => rfl⟩
  out := ⟨fun _ => 3, fun _ _ _ => rfl⟩
  disjoint_poles := by
    refine Set.disjoint_iff_forall_ne.mpr ?_
    rintro _ ⟨_, rfl⟩ _ ⟨_, rfl⟩ h
    change (0 : Fin 4) = 3 at h
    exact absurd h (by decide)
  inp_inDeg_zero := by
    intro _ u hu
    change (u, (0 : Fin 4)) ∈ ({(0, 1), (0, 2), (1, 3), (2, 3)} : Finset (Fin 4 × Fin 4)) at hu
    fin_cases u <;> simp at hu
  rank := fun v => v.val
  acyclic := by
    intro u v huv
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at huv
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

private theorem twoPathCircuit_numPaths :
    twoPathCircuit.numPaths (twoPathCircuit.inp ()) (twoPathCircuit.out ()) = 2 := by
  have h10 : twoPathCircuit.numPaths 0 1 = 1 := by
    rw [LinearCircuit.numPaths_eq]
    have hp : twoPathCircuit.preds 1 = {0} := by
      ext u; rw [LinearCircuit.mem_preds]; fin_cases u <;> decide
    rw [hp, Finset.sum_singleton, LinearCircuit.numPaths_self]
    decide
  have h20 : twoPathCircuit.numPaths 0 2 = 1 := by
    rw [LinearCircuit.numPaths_eq]
    have hp : twoPathCircuit.preds 2 = {0} := by
      ext u; rw [LinearCircuit.mem_preds]; fin_cases u <;> decide
    rw [hp, Finset.sum_singleton, LinearCircuit.numPaths_self]
    decide
  have hp3 : twoPathCircuit.preds 3 = {1, 2} := by
    ext u; rw [LinearCircuit.mem_preds]; fin_cases u <;> decide
  change twoPathCircuit.numPaths 0 3 = 2
  rw [LinearCircuit.numPaths_eq, hp3, Finset.sum_pair (by decide : (1 : Fin 4) ≠ 2), h10, h20]
  decide

/-- In the `OR` model, the two-path circuit computes the `1 × 1` `true` matrix. -/
theorem twoPathCircuit_computes_or :
    twoPathCircuit.Computes .or (Matrix.of fun _ _ => true) := by
  intro i j
  cases i; cases j
  simp [twoPathCircuit_numPaths]

/-- In the `SUM` model, the two-path circuit evaluates to `2` (so it does not compute the `1 × 1`
`true` matrix). -/
theorem twoPathCircuit_evalSUM_eq_two :
    twoPathCircuit.evalSUM (fun _ => 1) (twoPathCircuit.out ()) = 2 ∧
      ¬ twoPathCircuit.Computes .sum (Matrix.of fun _ _ => true) := by
  refine ⟨?_, ?_⟩
  · rw [LinearCircuit.evalSUM_eq, Fintype.sum_unique, twoPathCircuit_numPaths]
  · intro h
    have h1 := h () ()
    rw [twoPathCircuit_numPaths] at h1
    simp at h1

/-- In the `XOR` model, the two paths cancel modulo `2`, so the circuit computes the `1 × 1` `false`
matrix and evaluates to `0`. -/
theorem twoPathCircuit_computes_xor_false :
    twoPathCircuit.Computes .xor (Matrix.of fun _ _ => false) ∧
      twoPathCircuit.evalXOR (fun _ => 1) (twoPathCircuit.out ()) = 0 := by
  refine ⟨?_, ?_⟩
  · intro i j
    cases i; cases j
    simp only [twoPathCircuit_numPaths, Matrix.of_apply, Bool.false_eq_true, ↓reduceIte]
    decide
  · rw [LinearCircuit.evalXOR_eq, Fintype.sum_unique, twoPathCircuit_numPaths]
    decide

end CslibFrontierTests.Computability.Circuit.Linear
