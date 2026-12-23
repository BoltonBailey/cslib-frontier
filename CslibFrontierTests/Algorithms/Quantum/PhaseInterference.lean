/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
import CslibFrontier.Algorithms.Quantum.PhaseInterference
-- `import all` so `#print axioms` resolves Mathlib's private `dist_nonneg'` leaked through
-- `PseudoMetricSpace.edist` under `backward.privateInPublic` in Lean 4.38.
import all Mathlib.Topology.MetricSpace.Pseudo.Defs -- shake: keep
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Tests for `CslibFrontier.Algorithms.Quantum.PhaseInterference` -/

set_option linter.privateModule false

namespace CslibFrontierTests.Algorithms.Quantum.PhaseInterference

open Cslib.Quantum

/-- Worked 3-qubit and 4-qubit complement-pair witnesses: on `Fin 3` the complement pair
`{y, flipBits y}` for `y = ![true, true, false]` (the equal-weight partitions of `![1, 1, 2]`) has
exact `true`-branch amplitude `3 - 3 * i` and marked probability `26 / 64 > 1 / 8`; on `Fin 4` a
marked complement pair `{y4, flipBits y4}` achieves exact probability `20 / 256 > 1 / 16`, matching
`phaseInterferenceProb_complementPair_lower_bound` with equality. -/
example :
    let y3 : Fin 3 → Bool := ![true, true, false]
    let M3 : Finset (Fin 3 → Bool) := {y3, flipBits y3}
    let y4 : Fin 4 → Bool := ![true, false, false, false]
    let M4 : Finset (Fin 4 → Bool) := {y4, flipBits y4}
    filteredPhaseWalshSum Complex.I M3 y3 = 3 - 3 * Complex.I ∧
    phaseInterferenceProb Complex.I Complex.norm_I M3 y3 = 26 / 64 ∧
    (1 / 8 : ℝ) < phaseInterferenceProb Complex.I Complex.norm_I M3 y3 ∧
    phaseInterferenceProb Complex.I Complex.norm_I M4 y4 = 52 / 256 ∧
    (1 / 16 : ℝ) < phaseInterferenceProb Complex.I Complex.norm_I M4 y4 := by
  intro y3 M3 y4 M4
  have hamp3 : filteredPhaseWalshSum Complex.I M3 y3 = 3 - 3 * Complex.I := by
    rw [filteredPhaseWalshSum_complementPair_odd (show Fintype.card (Fin 3) = 2 * 1 + 1 by decide),
      show hammingNorm y3 = 2 by decide]
    norm_num [pow_succ, Complex.I_sq, Complex.I_pow_three, Complex.I_pow_four]
    linear_combination -2 * Complex.I_sq
  have hprob3 : phaseInterferenceProb Complex.I Complex.norm_I M3 y3 = 26 / 64 := by
    rw [phaseInterferenceProb_of_mem Complex.norm_I (by simp [M3]), hamp3,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Fintype.card_fin]
    norm_num
  have hamp4 : filteredPhaseWalshSum Complex.I M4 y4 = 6 * Complex.I := by
    rw [filteredPhaseWalshSum_complementPair_even (show Fintype.card (Fin 4) = 2 * 2 by decide),
      show hammingNorm y4 = 1 by decide]
    norm_num [Complex.I_sq, Complex.I_pow_four]; ring
  have hprob4 : phaseInterferenceProb Complex.I Complex.norm_I M4 y4 = 52 / 256 := by
    rw [phaseInterferenceProb_of_mem Complex.norm_I (by simp [M4]), hamp4,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Fintype.card_fin]
    norm_num
  exact ⟨hamp3, hprob3, by linarith, hprob4, by linarith⟩

/--
info: 'Cslib.Quantum.phaseInterferenceProb_I_gt_uniform' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Cslib.Quantum.phaseInterferenceProb_I_gt_uniform

/--
info: 'Cslib.Quantum.two_pow_mul_phaseInterferenceProb_I_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Cslib.Quantum.two_pow_mul_phaseInterferenceProb_I_ge

/--
info: 'Cslib.Quantum.phaseInterferenceProb_complementPair_lower_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cslib.Quantum.phaseInterferenceProb_complementPair_lower_bound

end CslibFrontierTests.Algorithms.Quantum.PhaseInterference
