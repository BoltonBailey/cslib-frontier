/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.Lattice.GapSVPHard
import CslibFrontier.Crypto.Computational.LWE.Basic
import CslibFrontier.Foundations.Probability.Gaussian.RegevSample
import Mathlib.MeasureTheory.Function.Floor

/-!
# Tests for worst-case `GapSVP` hardness and rounded Gaussian LWE errors

* `GapSVP.IsCorrect.mono` and `GapSVP.WorstCaseHard.anti` on concrete factors.
* Non-vacuity: at rank `0` every instance is a YES instance (`λ₁(⊥) = 0`), so the constant
  algorithm answering `true` refutes `GapSVP.WorstCaseHard (fun _ => 0) γ` for `γ ≥ 0`.
* Fidelity to [AnthropicLattices2026P04], Definition 1.1(c): the source's error law
  `floorLaw (α q) (1/2)` (the integer `⌊1/2 + e⌋` for a continuous Gaussian `e` of width `α q`),
  reduced modulo `q`, is `ProbabilityTheory.roundedGaussian q α`; so the source's
  `LWE_{kn, m, 2^n, α}` is `DecisionLWE` with error law `roundedGaussian (2 ^ n) α`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.GapSVPHard

open Cslib Cslib.Crypto Cslib.Crypto.SIS.MR07 MeasureTheory ProbabilityTheory
open Turing.MultiTapeTM

/-- Correctness for `GapSVP_2` gives correctness for `GapSVP_3`. -/
example {L : Submodule ℤ (EuclideanSpace ℝ (Fin 2))} {d : ℝ} {b : Bool} (hd : 0 ≤ d)
    (hb : GapSVP.IsCorrect 2 L d b) : GapSVP.IsCorrect 3 L d b :=
  hb.mono (by norm_num) hd

/-- Hardness within `κ ^ 2` gives hardness within `κ`, for `κ ≥ 1`. -/
example {n : ℕ → ℕ} (h : GapSVP.WorstCaseHard n fun κ => ((κ + 1 : ℕ) : ℝ) ^ 2) :
    GapSVP.WorstCaseHard n fun κ => ((κ + 1 : ℕ) : ℝ) :=
  h.anti (Filter.Eventually.of_forall fun κ => by exact_mod_cast Nat.succ_pos κ |>.nat_succ_le)
    fun κ => le_self_pow₀ (by exact_mod_cast Nat.succ_pos κ |>.nat_succ_le) two_ne_zero

/-- An inconsistent subunit approximation promise cannot establish hardness. -/
example (n : ℕ → ℕ) : ¬ GapSVP.WorstCaseHard n (fun _ => 1 / 2) := by
  intro h
  obtain ⟨_, hbad⟩ := h.1.exists
  norm_num at hbad

/-- At rank `0` the lattice is `⊥`, whose first minimum is `0`, so every instance is a YES
instance and the constant algorithm answering `true` is always correct. -/
theorem not_worstCaseHard_rank_zero (γ : ℕ → ℝ) (hγ : ∀ κ, 0 ≤ γ κ) :
    ¬ GapSVP.WorstCaseHard (fun _ => 0) γ := by
  intro h
  refine h.2 (fun _ => pure true) (ComputableInPolyTime.const true).isPPTOn ?_
  refine Filter.Frequently.of_forall fun κ B _ distSq _ => ?_
  have hbot : intLattice B = ⊥ := Submodule.eq_bot_of_subsingleton
  have hcorrect : GapSVP.IsCorrect (γ κ) (intLattice B) (Real.sqrt (distSq : ℝ)) true := by
    refine ⟨fun _ => rfl, fun hno => absurd hno ?_⟩
    rw [GapSVP.IsNo, hbot, ZLattice.minimum_bot, not_lt]
    exact mul_nonneg (hγ κ) (Real.sqrt_nonneg _)
  simp only [ProbComp.eval_pure, PMF.toOuterMeasure_pure_apply, Set.mem_ofPred_eq, hcorrect,
    ↓reduceIte, ENNReal.toReal_one]
  norm_num

/-- The source's rounded Gaussian law `floorLaw s c` of an integer `⌊c + e⌋`, `e` a continuous
Gaussian of width `s` (variance `s² / (2π)`). -/
noncomputable def sourceFloorLaw (s c : ℝ) : PMF ℤ :=
  ((gaussianReal 0 ((s ^ 2 / (2 * Real.pi)).toNNReal)).map fun e => ⌊c + e⌋).toPMF

/-- **Fidelity to [AnthropicLattices2026P04], Definition 1.1(c).** The source's LWE error law
`floorLaw (α q) (1/2)`, reduced modulo `q`, is `roundedGaussian q α`. -/
theorem sourceFloorLaw_map_intCast (q : ℕ) [NeZero q] (α : ℝ) :
    (sourceFloorLaw (α * q) (1 / 2)).map (fun z : ℤ => (z : ZMod q)) = roundedGaussian q α := by
  have hfloor : Measurable fun e : ℝ => ⌊1 / 2 + e⌋ :=
    Int.measurable_floor.comp (measurable_const_add _)
  rw [roundedGaussian_eq_toPMF_map_floor]
  apply PMF.toMeasure_injective
  rw [← PMF.toMeasure_map _ _ (measurable_of_countable _), sourceFloorLaw, Measure.toPMF_toMeasure,
    Measure.toPMF_toMeasure, Measure.map_map (measurable_of_countable _) hfloor]
  congr 1
  funext e
  simp only [Function.comp_apply, add_comm]

/-- The source's decision problem `LWE_{kn, m, 2^n, α}` as `DecisionLWE` at modulus `2 ^ n`. -/
example (k : ℕ) (n m : ℕ → ℕ) (α : ℕ → ℝ) : Prop :=
  DecisionLWE (fun κ => k * n κ) m n fun κ => roundedGaussian (2 ^ n κ) (α κ)

end CslibFrontierTests.GapSVPHard
