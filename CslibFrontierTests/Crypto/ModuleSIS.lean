/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.LWE.Module
import CslibFrontier.Crypto.Computational.LWE.Module.Nonuniform
import CslibFrontier.Crypto.Computational.SIS.Ajtai
import CslibFrontier.Crypto.Computational.SIS.Ell2
import CslibFrontier.Crypto.Computational.SIS.Module
import CslibFrontier.Crypto.Computational.SIS.Native
import CslibFrontier.Crypto.Computational.SIS.Polynomial
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PPT

/-!
# Tests for SIS, Negacyclic Rings, Module-SIS, and Module-LWE

Concrete evaluations, boundary checks, and non-vacuity witnesses for:
1. `SIS`, `SISEll2`, and Ajtai word-hash collisions (including out-of-domain rejection and
   zero-row non-vacuity witnesses).
2. Negacyclic convolution, `rotMatrix`, native `negacyclicMulResidues` total/edge behavior, and
   the `AdjoinRoot (X^n + 1)` quotient interpretation over `ℤ`, `ZMod 6`, and `ZMod 2`.
3. `ModuleSIS`, `RingSIS`, and `DecisionModuleLWE` non-vacuity witnesses.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ModuleSIS

open Cslib Cslib.Crypto Cslib.Probability Negacyclic Polynomial Turing.MultiTapeTM
open scoped NNReal ENNReal _root_.Matrix

/-! ### 1. SIS, `SISEll2`, and Ajtai collisions -/

example : SIS.IsResidueSolution !![(1 : ZMod 6), 2, 5] 2 ![1, 2, -1] := by decide

private abbrev ajtaiMat : Matrix (Fin 1) (Fin 3) (ZMod 6) := !![2, 4, 0]

example : IsAjtaiCollision ajtaiMat 1 ![1, 1, 0] ![0, 0, 1] := by decide

private def ajtaiToySIS : SISParams where
  n _ := 1; m _ := 3; q _ := 6; β _ := 1; hq _ := inferInstance

-- Valid collision in `{0,1}^3` vs out-of-domain 4-bit word with matching hash.
example : isCollisionFor (ajtaiWordHash ajtaiToySIS)
    (fun _ d s => s.length == ajtaiToySIS.m d.secParam) 0 ⟨0, ajtaiMat⟩
    [true, true, false] [false, false, true] = true ∧
    isCollisionFor (ajtaiWordHash ajtaiToySIS)
    (fun _ d s => s.length == ajtaiToySIS.m d.secParam) 0 ⟨0, ajtaiMat⟩
    [true, true, false, false] [false, false, true] = false := by decide

private def zeroRowSIS : SISParams where
  n _ := 0; m _ := 1; q _ := 3; β _ := 1; hq _ := inferInstance

private def onesSolver : zeroRowSIS.Solver := fun _ _ => pure 1

private theorem not_sis_zeroRowSIS : ¬SIS zeroRowSIS := fun h => by
  have hwin (κ : ℕ) :
      Game.succProbability
        (ProbComp.eval (sisExperiment (zeroRowSIS.q κ) (zeroRowSIS.β κ) (onesSolver κ))) = 1 := by
    have hsol (A : Matrix (Fin 0) (Fin 1) (ZMod 3)) : SIS.IsSolution A 1 1 :=
      ⟨by decide, by decide, funext fun i => i.elim0⟩
    unfold sisExperiment onesSolver zeroRowSIS
    dsimp only
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, hsol, decide_true,
      PMF.bind_const, Game.succProbability, PMF.pure_apply_self, ENNReal.toNNReal_one]
  refine not_negligible_const one_ne_zero ((h onesSolver ?_).congr hwin)
  exact (ComputableInPolyTime.const (SIS.encodeVec (1 : Fin 1 → ℤ))).isPPTOn.congr fun _ => rfl

private theorem not_sisEll2_zeroRowSIS : ¬SISEll2 zeroRowSIS := fun h =>
  not_sis_zeroRowSIS <| h.toSIS (β₁ := zeroRowSIS.β) fun _ => by simp [zeroRowSIS]

private def zeroRowFinder : CollisionFinderFor zeroRowSIS.Input := fun _ _ => pure ([false], [true])

private theorem not_collisionResistantForOn_ajtaiWordHash_zeroRow :
    ¬CollisionResistantForOn zeroRowSIS.encInput (ajtaiSetup zeroRowSIS)
      (ajtaiWordHash zeroRowSIS) (fun _ d s => s.length == zeroRowSIS.m d.secParam) := by
  refine not_collisionResistantForOn_of_le_succProbability one_ne_zero zeroRowFinder
    (ComputableInPolyTime.const ([false], [true])).isPPTOn fun κ => le_of_eq ?_
  have hcol (A : Matrix (Fin (zeroRowSIS.n κ)) (Fin (zeroRowSIS.m κ)) (ZMod (zeroRowSIS.q κ))) :
      isCollisionFor (ajtaiWordHash zeroRowSIS)
        (fun _ d s => s.length == zeroRowSIS.m d.secParam) κ ⟨κ, A⟩ [false] [true] = true :=
    isCollisionFor_eq_true_iff.mpr ⟨rfl, rfl, by decide, funext fun i => i.elim0⟩
  simp only [Game.succProbability, collisionGameFor, Game.withSetup, collisionExperiment,
    ajtaiSetup, zeroRowFinder, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_map,
    PMF.pure_bind, Function.comp_def, hcol, PMF.bind_const, PMF.pure_apply, ↓reduceIte,
    ENNReal.toNNReal_one]

/-! ### 2. Negacyclic arithmetic, native residues, and quotient-ring interpretation -/

example : negacyclicMul (![0, 1] : Fin 2 → ℤ) ![0, 1] = ![-1, 0] ∧
    negacyclicMul (![1, 1, 0, 0] : Fin 4 → ℤ) ![1, 0, 0, 1] = ![0, 1, 0, 1] ∧
    rotMatrix (![2, 3] : Fin 2 → ℤ) = !![2, -3; 3, 2] := by decide

-- Native total/edge behavior: deg 0, truncation, composite wrap, mod 1/0, zero-padding, 128-bit.
example : negacyclicMulResidues 0 6 [1, 2] [3] = [] ∧
    negacyclicMulResidues 1 7 [2, 99] [3] = [6] ∧
    negacyclicMulResidues 2 6 [0, 1] [0, 1] = [5, 0] ∧
    negacyclicMulResidues 2 1 [0, 1] [0, 1] = [0, 0] ∧
    negacyclicMulResidues 2 0 [0, 1] [0, 1] = [0, 0] ∧
    negacyclicMulResidues 1 0 [2] [3] = [6] ∧
    negacyclicMulResidues 3 7 [9] [3, 4] = [6, 1, 0] ∧
    negacyclicMulResidues 1 (2 ^ 128 + 1) [2 ^ 64] [2 ^ 64] = [2 ^ 128] := by decide

local instance : Fact (1 < 6) := ⟨by decide⟩

-- Quotient sign wraparound over `ℤ`, composite `ZMod 6`, non-cyclic separation, and char 2.
example :
    negacyclicEquiv (by decide : 2 ≠ 0) (ofCoeffs ![0, 1] : Negacyclic (ZMod 6) 2) *
      negacyclicEquiv (by decide : 2 ≠ 0) (ofCoeffs ![0, 1]) =
    negacyclicEquiv (by decide : 2 ≠ 0) (ofCoeffs ![5, 0]) := by
  rw [← map_mul]; congr 1; decide

example :
    negacyclicEquiv (by decide : 2 ≠ 0) (ofCoeffs ![-1, 0] : Negacyclic (ZMod 6) 2) ≠
      negacyclicEquiv (by decide : 2 ≠ 0) (ofCoeffs ![1, 0]) := by
  rw [Ne, (negacyclicEquiv _).injective.eq_iff]; decide

example :
    negacyclicEquiv (by decide : 2 ≠ 0) (ofCoeffs ![0, 1] : Negacyclic (ZMod 2) 2) *
      negacyclicEquiv (by decide : 2 ≠ 0) (ofCoeffs ![0, 1]) =
    negacyclicEquiv (by decide : 2 ≠ 0) (ofCoeffs ![1, 0]) := by
  rw [← map_mul]; congr 1; decide

/-! ### 3. Module-SIS, Ring-SIS, and Decision Module-LWE non-vacuity witnesses -/

example : ModuleSIS.IsSolution (!![![1, 2], ![4, 3]] : Matrix (Fin 1) (Fin 2) (Fin 2 → ZMod 5))
    1 ![![1, 0], ![1, 0]] := by decide

private def zeroRankModuleSIS : ModuleSISParams where
  n _ := 1; d _ := 0; k _ := 1; q _ := 5; β _ := 1; hq _ := inferInstance

private def onesModuleSolver : zeroRankModuleSIS.Solver := fun _ _ => pure 1

private theorem not_moduleSIS_zeroRankModuleSIS : ¬ModuleSIS zeroRankModuleSIS := fun h => by
  have hwin (κ : ℕ) :
      Game.succProbability
        (ProbComp.eval
          (moduleSISExperiment (zeroRankModuleSIS.q κ) (zeroRankModuleSIS.β κ)
            (onesModuleSolver κ))) =
        1 := by
    have hsol (A : Matrix (Fin 0) (Fin 1) (Fin 1 → ZMod 5)) : ModuleSIS.IsSolution A 1 1 :=
      ⟨by decide, by decide, funext fun i => i.elim0⟩
    unfold moduleSISExperiment onesModuleSolver zeroRankModuleSIS
    dsimp only
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, hsol, decide_true,
      PMF.bind_const, Game.succProbability, PMF.pure_apply_self, ENNReal.toNNReal_one]
  refine not_negligible_const one_ne_zero ((h onesModuleSolver ?_).congr hwin)
  exact (ComputableInPolyTime.const
    (ModuleSIS.encodeVec (1 : Fin 1 → Fin 1 → ℤ))).isPPTOn.congr fun _ => rfl

private def boundAtModulusRingSIS : RingSISParams where
  n _ := 1; k _ := 1; q _ := 2; β _ := 2; hq _ := inferInstance

private theorem not_ringSIS_boundAtModulus : ¬RingSIS boundAtModulusRingSIS := fun h => by
  let S : boundAtModulusRingSIS.toModuleSISParams.Solver := fun _ _ => pure 2
  have hwin (κ : ℕ) :
      Game.succProbability
        (ProbComp.eval
          (moduleSISExperiment (boundAtModulusRingSIS.q κ) (boundAtModulusRingSIS.β κ) (S κ))) =
        1 := by
    have hsol (A : Matrix (Fin 1) (Fin 1) (Fin 1 → ZMod 2)) : ModuleSIS.IsSolution A 2 2 := by
      refine ⟨by decide, by decide, ?_⟩
      rw [show (fun j s => ((2 : Fin 1 → Fin 1 → ℤ) j s : ZMod 2)) = 0 by decide]
      exact moduleSISMap_zero A
    change Game.succProbability (ProbComp.eval (do
      let A ← ProbComp.uniform (Matrix (Fin 1) (Fin 1) (Fin 1 → ZMod 2))
      let z ← pure (2 : Fin 1 → Fin 1 → ℤ)
      return decide (ModuleSIS.IsSolution A 2 z))) = 1
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, hsol, decide_true,
      PMF.bind_const, Game.succProbability, PMF.pure_apply_self, ENNReal.toNNReal_one]
  refine not_negligible_const one_ne_zero ((h S ?_).congr hwin)
  exact (ComputableInPolyTime.const
    (ModuleSIS.encodeVec (2 : Fin 1 → Fin 1 → ℤ))).isPPTOn.congr fun _ => rfl

private noncomputable def moduleZeroNoise :
    (security : ℕ) → PMF (Fin ((fun _ : ℕ => 1) security) → ZMod ((fun _ : ℕ => 2) security)) :=
  fun _ => PMF.pure 0

private noncomputable abbrev moduleZeroNoiseReal : ℕ → PMF (List Bool) :=
  ModuleLWE.realEnsemble (fun _ => 1) (fun _ => 0) (fun _ => 1) (fun _ => 2)
    (fun _ => PMF.uniformOfFintype _) fun security => PMF.pi fun _ => moduleZeroNoise security

private def fourthBitFalse : Distinguisher :=
  fun _ word => pure (!(word.tail.tail.tail.headD true))

private theorem fourthBitFalse_ppt : IsPPT encBool fourthBitFalse := by
  unfold fourthBitFalse
  ppt

private theorem eq_of_mem_support_moduleLWEReal {security : ℕ} {word : List Bool}
    (h : word ∈ (moduleZeroNoiseReal security).support) :
    word = [true, false, false, false] := by
  obtain ⟨pair, hpair, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp h
  simp only [ModuleLWE.sampleLaw, moduleZeroNoise, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hpair
  obtain ⟨s, -, A, -, e, he, rfl⟩ := hpair
  have he0 : e 0 = 0 :=
    (PMF.mem_support_pure_iff _ _).mp ((PMF.mem_support_pi_iff _ _).mp he 0)
  have hA : A = 0 := Subsingleton.elim _ _
  have hs : s = 0 := Subsingleton.elim _ _
  have he' : e = 0 := funext fun i => by fin_cases i; exact he0
  subst hA hs he'
  change ModuleLWE.encodeSample
    ((0 : Matrix (Fin 1) (Fin 0) (Fin 1 → ZMod 2)), ModuleLWE.sample 0 0 0) =
      [true, false, false, false]
  decide

private theorem distinguishingGame_moduleLWEReal (security : ℕ) :
    distinguishingGame (moduleZeroNoiseReal security) (fourthBitFalse security) =
      PMF.pure true := by
  rw [distinguishingGame_eq_bind, PMF.monad_bind_eq_bind]
  trans (moduleZeroNoiseReal security).bind fun _ => PMF.pure true
  · refine PMF.bind_congr_on_support _ _ _ fun word hword => ?_
    rw [eq_of_mem_support_moduleLWEReal hword]
    simp [fourthBitFalse]
  · exact PMF.bind_const _ _

private theorem distinguishingGame_moduleLWEUniform_apply (security : ℕ) :
    distinguishingGame
      (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 0) (fun _ => 1) (fun _ => 2) security)
      (fourthBitFalse security) true = 2⁻¹ := by
  simp only [distinguishingGame_eq_bind, ModuleLWE.uniformEnsemble, fourthBitFalse,
    PMF.monad_bind_eq_bind, PMF.bind_map, Function.comp_def, ProbComp.eval_pure, PMF.bind_apply,
    tsum_fintype, PMF.uniformOfFintype_apply, PMF.pure_apply]
  rw [← Finset.mul_sum]
  have hcard :
      Fintype.card (Matrix (Fin 1) (Fin 0) (Fin 1 → ZMod 2) × (Fin 1 → Fin 1 → ZMod 2)) = 2 := by
    decide
  have hfilter :
      (Finset.univ.filter fun p :
          Matrix (Fin 1) (Fin 0) (Fin 1 → ZMod 2) × (Fin 1 → Fin 1 → ZMod 2) =>
        (ModuleLWE.encodeSample p)[3]?.getD true = false).card = 1 := by
    decide
  beta_reduce
  simp only [hcard]
  norm_num
  rw [hfilter]
  simp

private theorem not_decisionModuleLWE_zeroNoise :
    ¬DecisionModuleLWE (fun _ => 1) (fun _ => 0) (fun _ => 1) (fun _ => 2) moduleZeroNoise := by
  intro h
  have hneg := h.encoded fourthBitFalse fourthBitFalse_ppt
  have hadv (security : ℕ) : Game.advantage
      (distinguishingGame (moduleZeroNoiseReal security) (fourthBitFalse security))
      (distinguishingGame
        (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 0) (fun _ => 1) (fun _ => 2) security)
        (fourthBitFalse security)) = 2⁻¹ := by
    rw [Game.advantage, distinguishingGame_moduleLWEReal, Game.succProbability,
      Game.succProbability, distinguishingGame_moduleLWEUniform_apply]
    rw [PMF.pure_apply_self, ENNReal.toNNReal_one, ENNReal.toNNReal_inv, ENNReal.toNNReal_ofNat]
    apply NNReal.eq
    rw [coe_nnDist, NNReal.dist_eq]
    norm_num
  have hc : Negligible (fun _ : ℕ => (2⁻¹ : ℝ≥0)) := hneg.congr hadv
  exact not_negligible_const (by norm_num) hc

private theorem not_nonuniformDecisionModuleLWE_zeroNoise :
    ¬NonuniformDecisionModuleLWE (fun _ => 1) (fun _ => 0) (fun _ => 1) (fun _ => 2)
      moduleZeroNoise :=
  fun h => not_decisionModuleLWE_zeroNoise h.toDecisionModuleLWE

end CslibFrontierTests.Crypto.ModuleSIS
