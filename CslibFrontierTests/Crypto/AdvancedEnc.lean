/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Computational.AdvancedEnc.FunctionalEncryption
public import CslibFrontier.Crypto.Computational.AdvancedEnc.IPFE
public import CslibFrontier.Crypto.Computational.AdvancedEnc.ABE
public import CslibFrontier.Crypto.Computational.AdvancedEnc.BroadcastAndWitness
-- `import all` so `#print axioms` resolves Mathlib's private `dist_nonneg'` leaked through
-- `PseudoMetricSpace.edist` under `backward.privateInPublic` in Lean 4.38.
import all Mathlib.Topology.MetricSpace.Pseudo.Defs -- shake: keep

/-! # Tests for Functional Encryption, IPFE, KP/CP-ABE, Broadcast & Witness Encryption

Provides the `assumptions.md`-linked non-vacuity tests (`test_not_feSelectiveSimSecure_cleartext`,
`test_feSelectiveSimSecure_constWordFE`, `test_not_extractable_cleartextWE`), concrete parameter
instantiations (`ipfeConcreteSlack_lt_one` at `n = 3`, `ZMod 7` CP-ABE 2-key collusion attack and
BGW punctured-key clamping, and `witnessHolder_advantage_eq_one` at `x = 4, w = 2`), and checked
`#guard_msgs` `#print axioms` guards on the flagship theorems of
`CslibFrontier.Crypto.Computational.AdvancedEnc`. -/

public section

namespace CslibFrontierTests.Crypto.AdvancedEnc

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.AdvancedEnc Turing.MultiTapeTM
open scoped NNReal

/-! ### `assumptions.md`-linked non-vacuity tests -/

/-- Check `not_feSelectiveSimSecure_cleartext` (negative attack on `FESelectiveSimSecure`). -/
theorem test_not_feSelectiveSimSecure_cleartext :
    ¬ FESelectiveSimSecure encBool cleartextBoolWordFE boolConstNullFunctionality :=
  not_feSelectiveSimSecure_cleartext

/-- Check positive non-vacuity (`= 0 < 1`) of `FESelectiveSimSecure`. -/
theorem test_feSelectiveSimSecure_constWordFE :
    FESelectiveSimSecure encBool (constWordFE (Msg := Bool) (Out := Bool))
        boolConstNullFunctionality :=
  feSelectiveSimSecure_constWordFE encBool boolConstNullFunctionality

/-- Check Witness Encryption non-vacuity (`not_extractable_cleartextWE`) for `assumptions.md`. -/
theorem test_not_extractable_cleartextWE :
    ¬ WitnessEnc.Extractable EvenWitness encNat encNat encBool encBool
        (fun _ _ _ => true) (fun _ => cleartextWE) :=
  not_extractable_cleartextWE

/-! ### Concrete parameter instantiations -/

example : (6 : ℝ≥0) / (2 : ℝ≥0) ^ 3 < 1 :=
  ipfeConcreteSlack_lt_one (by norm_num)

/-- Concrete `ZMod 7` instance of the honest-correct CP-ABE 2-key collusion attack (`adv = 1`). -/
theorem test_naiveSplitCPABE_zmod7_collusion :
    (naiveSplitCPABE (G := ZMod 7) 7 (1 : ZMod 7)).Correct AccessPolicy.eval ∧
      CPABE.admissible AccessPolicy.eval [[false], [true]] conjPolicy = true ∧
      Experiment.advantage
        ((naiveSplitCPABE (G := ZMod 7) 7 (1 : ZMod 7)).indCpaExperiment AccessPolicy.eval
          (naiveSplitCPABECollusionAdversary 7 (1 : ZMod 7)) false)
        ((naiveSplitCPABE (G := ZMod 7) 7 (1 : ZMod 7)).indCpaExperiment AccessPolicy.eval
          (naiveSplitCPABECollusionAdversary 7 (1 : ZMod 7)) true) = 1 :=
  ⟨naiveSplitCPABE_correct 7 (1 : ZMod 7),
    naiveSplitCPABE_collusionAdversary_admissible,
    naiveSplitCPABE_collusionAttack_advantage 7 (1 : ZMod 7) (by decide)⟩

/-- Check BGW punctured-range clamping on `ZMod 7` (zeroes out exponents `> 2 * n` and `0`). -/
example (α : ZMod 7) :
    bgwPuncturedPk₁ (1 : ZMod 7) α 2 9 (by omega) = 0 ∧
      bgwPuncturedPk₁ (1 : ZMod 7) α 2 0 (by omega) = 0 :=
  ⟨bgwPuncturedPk₁_eq_zero_of_gt (1 : ZMod 7) α 2 (by omega) (by omega),
    bgwPuncturedPk₁_zero (1 : ZMod 7) α 2 (by omega)⟩

/-- Check universal YES-instance witness-holder attack at `x = 4, w = 2` (`adv = 1`). -/
example :
    Experiment.advantage
      (weSoundnessExperiment (classicalIdealWE (M := Bool) EvenWitness) (fun _ _ => true) 4
        (witnessHolderAdversary (classicalIdealWE (M := Bool) EvenWitness) 2 false true) false)
      (weSoundnessExperiment (classicalIdealWE (M := Bool) EvenWitness) (fun _ _ => true) 4
        (witnessHolderAdversary (classicalIdealWE (M := Bool) EvenWitness) 2 false true) true) =
      1 :=
  witnessHolder_advantage_eq_one (classicalIdealWE_correct EvenWitness) (x := 4) (w := 2) rfl rfl
    (by decide)

/-! ### Axiom hygiene checks on flagship theorems -/

/-- info: 'Cslib.Crypto.AdvancedEnc.DDH.ipfe_selectiveINDCPA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Crypto.AdvancedEnc.DDH.ipfe_selectiveINDCPA

/-- info: 'Cslib.Crypto.AdvancedEnc.FESelectiveSimSecure.feSelectiveINDCPA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Crypto.AdvancedEnc.FESelectiveSimSecure.feSelectiveINDCPA

/-- info: 'Cslib.Crypto.AdvancedEnc.naiveSplitCPABE_collusionAttack_advantage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Crypto.AdvancedEnc.naiveSplitCPABE_collusionAttack_advantage

/-- info: 'Cslib.Crypto.AdvancedEnc.bgwBroadcastEnc_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Crypto.AdvancedEnc.bgwBroadcastEnc_correct

/-- info: 'Cslib.Crypto.AdvancedEnc.WitnessEnc.Extractable.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Crypto.AdvancedEnc.WitnessEnc.Extractable.sound

end CslibFrontierTests.Crypto.AdvancedEnc
