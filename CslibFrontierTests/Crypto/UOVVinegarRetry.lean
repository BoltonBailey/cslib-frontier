/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module

import CslibFrontier.Crypto.Protocols.UOV.VinegarRetry
import Mathlib.Algebra.Field.ZMod

/-!
# Clients and regressions for UOV bounded vinegar retries and cap lifting

Exercises `Cslib.Crypto.UOV.VinegarRetry` through an ordinary module import:
* exact finite-field matrix singularity probability over `ZMod 2` (`1 / 2` for `1 × 1`, `5 / 8` for
  `2 × 2`) and concrete 256-retry bounds for `UOV.F256` (`< 2⁻¹ ^ 2046`) and `UOV.F16`
  (`< 2⁻¹ ^ 1000`);
* generic `retrySome` regressions including `fuel = 0` and always-failing `pure none` edge cases
  alongside biased-coin zero conditional bias and `CloseTo` cap comparison;
* concrete `(v = 2, m = 2)` `BlockKeyMaterial` over `ZMod 2` with both singular (`0`) and
  invertible (`![0, 1]`) vinegar vectors, exact uniformity over `nonsingularPreimages`,
  unconditional uniform-`mixedBlock` bounds and concrete Markov bad-key lifting over `UOV.F256`
  via `blockKeyGen` and `blockKeyTrapdoorSystem`;
* concrete `TrapdoorPreimageSystem` (`halfFailSys` over `ZMod 5`) with a `2`-query
  `PSDistinguisher` and a concrete `1`-signing-query `ROMSignature.Forger`, instantiating
  `advantage_psExperimentReal_retry_cap_le`, `advantage_psExperimentReal_retry_conditioned_le`,
  and `eufCmaGame_saltedScheme_retryTrapdoorSystem_le`.
-/

-- This regression module checks ordinary imports and exports no test fixtures.
set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.UOVVinegarRetry

open Cslib Cslib.Crypto Cslib.Crypto.UOV Cslib.Crypto.UOV.HashAndSign
open Cslib.Crypto.Protocols Cslib.OracleComp Cslib.Probability Matrix
open scoped ENNReal NNReal BigOperators

private instance : Fact (Nat.Prime 2) := ⟨by decide⟩
private instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-! ### 1. Exact finite-field matrix singularity and 256-retry bounds -/

example : singularMatrixProb (ZMod 2) 1 = 1 / 2 := by
  rw [singularMatrixProb_eq]
  have hcard : Fintype.card (ZMod 2) = 2 := ZMod.card 2
  rw [hcard, Finset.prod_range_one]
  norm_num

example : singularMatrixProb (ZMod 2) 2 = 5 / 8 := by
  rw [singularMatrixProb_eq]
  have hcard : Fintype.card (ZMod 2) = 2 := ZMod.card 2
  rw [hcard, Finset.prod_range_succ, Finset.prod_range_one]
  norm_num

example :
    singularMatrixProb F256 45 ^ 256 < ((2 : ℝ)⁻¹) ^ 2046 ∧
      singularMatrixProb F16 45 ^ 256 < ((2 : ℝ)⁻¹) ^ 1000 :=
  ⟨f256_singularMatrixProb_pow_256_lt 45, f16_singularMatrixProb_pow_256_lt 45⟩

/-! ### 2. Generic `retrySome` regressions (including `fuel = 0` and always-failing) -/

private noncomputable def coinAttempt : ProbComp (Option Bool) := do
  let x ← ProbComp.uniform (Fin 4)
  return if x.val < 2 then none else if x.val = 2 then some true else some false

private theorem eval_coinAttempt_none : ProbComp.eval coinAttempt none = (2 : ℝ≥0∞)⁻¹ := by
  simp only [coinAttempt, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
    PMF.bind_apply, PMF.uniformOfFintype_apply, PMF.pure_apply, Fintype.card_fin]
  rw [tsum_fintype, Fin.sum_univ_four]
  norm_num
  have hreal := congrArg ENNReal.ofReal (show (4⁻¹ + 4⁻¹ : ℝ) = 2⁻¹ by norm_num)
  simpa [ENNReal.ofReal_add] using hreal

private theorem eval_coinAttempt_some (b : Bool) :
    ProbComp.eval coinAttempt (some b) = (4 : ℝ≥0∞)⁻¹ := by
  simp only [coinAttempt, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
    PMF.bind_apply, PMF.uniformOfFintype_apply, PMF.pure_apply, Fintype.card_fin]
  rw [tsum_fintype, Fin.sum_univ_four]
  cases b <;> norm_num

private theorem coinAttempt_hasGood :
    ∃ o ∈ ({o : Option Bool | o.isSome = true} : Set (Option Bool)),
      o ∈ (ProbComp.eval coinAttempt).support := by
  refine ⟨some true, rfl, ?_⟩
  rw [PMF.mem_support_iff, eval_coinAttempt_some]
  norm_num

example :
    ProbComp.eval (retrySome coinAttempt 3) none = ((2 : ℝ≥0∞)⁻¹) ^ 3 ∧
      ProbComp.eval (retrySome coinAttempt 3) (some true) =
        ProbComp.eval (retrySome coinAttempt 3) (some false) ∧
      CloseTo (ProbComp.eval (retrySome coinAttempt 3))
        (conditionedSome coinAttempt coinAttempt_hasGood) (((2 : ℝ≥0∞)⁻¹) ^ 3) ∧
      CloseTo (ProbComp.eval (retrySome coinAttempt 2))
        (ProbComp.eval (retrySome coinAttempt 5)) (((2 : ℝ≥0∞)⁻¹) ^ 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [eval_retrySome_none, eval_coinAttempt_none]
  · simp only [eval_retrySome_some, eval_coinAttempt_some]
  · exact closeTo_retrySome_conditioned coinAttempt coinAttempt_hasGood 3 eval_coinAttempt_none.le
  · simpa using closeTo_retrySome_retrySome coinAttempt 2 5 eval_coinAttempt_none.le

-- Edge cases: `fuel = 0` and always-failing `pure none` without any `hgood` hypothesis.
example :
    ProbComp.eval (retrySome coinAttempt 0) none = 1 ∧
      ProbComp.eval (retrySome coinAttempt 0) (some true) = 0 ∧
      ProbComp.eval (retrySome (pure none : ProbComp (Option Bool)) 5) none = 1 ∧
      CloseTo (ProbComp.eval (retrySome (pure none : ProbComp (Option Bool)) 5))
        (totalConditionedSome (pure none : ProbComp (Option Bool))) ((1 : ℝ≥0∞) ^ 5) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [eval_retrySome_none]
  · simp [eval_retrySome_some]
  · simp [eval_retrySome_none, ProbComp.eval_pure]
  · exact closeTo_retrySome_totalConditionedSome (pure none : ProbComp (Option Bool)) 5 (by simp)

/-! ### 3. Concrete `BlockKeyMaterial`, uniform `mixedBlock`, and Markov `blockKeyGen` -/

private def testBlockKey : BlockKeyMaterial (ZMod 2) 2 2 where
  oilMatrix := !![1, 0; 0, 1]
  vinegarBlock
    | 0 => !![1, 1; 0, 0]
    | 1 => 0
  mixedBlock
    | 0 => 0
    | 1 => !![1, 0; 0, 1]
  isUpperTriangular_vinegarBlock i a b hab := by
    fin_cases i <;> fin_cases a <;> fin_cases b <;> simp at hab ⊢

private theorem sampleVinegar_in_good :
    (![0, 1] : Fin 2 → ZMod 2) ∈ goodVinegars testBlockKey := by
  unfold goodVinegars
  rw [Finset.mem_filter]
  exact ⟨Finset.mem_univ _, by decide⟩

private theorem zeroVinegar_not_in_good :
    (0 : Fin 2 → ZMod 2) ∉ goodVinegars testBlockKey := by
  unfold goodVinegars
  rw [Finset.mem_filter]
  intro ⟨_, hdet⟩
  revert hdet
  decide

example :
    (0 : Fin 2 → ZMod 2) ∉ goodVinegars testBlockKey ∧
      (![0, 1] : Fin 2 → ZMod 2) ∈ goodVinegars testBlockKey ∧
      (nonsingularPreimages testBlockKey ![1, 1]).card = (goodVinegars testBlockKey).card := by
  refine ⟨zeroVinegar_not_in_good, sampleVinegar_in_good,
    card_nonsingularPreimages testBlockKey ![1, 1]⟩

example {s : Fin (2 + 2) → ZMod 2}
    (hs : s ∈ nonsingularPreimages testBlockKey ![1, 1]) :
    testBlockKey.publicMap s = ![1, 1] :=
  (Finset.mem_filter.mp hs).2.1

example (target : Fin 2 → ZMod 2) :
    ∃ hretry : ∃ o ∈ ({o : Option (Fin (2 + 2) → ZMod 2) | o.isSome = true} : Set _),
        o ∈ (ProbComp.eval (blockVinegarRetrySign testBlockKey target 4)).support,
      (ProbComp.eval (blockVinegarRetrySign testBlockKey target 4)).filter
          {o : Option (Fin (2 + 2) → ZMod 2) | o.isSome = true} hretry =
        (PMF.uniformOfFinset (nonsingularPreimages testBlockKey target)
          ⟨(equivGoodVinegarsNonsingularPreimages testBlockKey target
            ⟨![0, 1], sampleVinegar_in_good⟩).val,
            (equivGoodVinegarsNonsingularPreimages testBlockKey target
              ⟨![0, 1], sampleVinegar_in_good⟩).property⟩).map some :=
  filter_blockVinegarRetrySign_eq_uniform testBlockKey target (by decide) _

example {v m : ℕ} (O : Matrix (Fin v) (Fin m) F256) (P₁ : Fin m → Matrix (Fin v) (Fin v) F256)
    (hP₁ : ∀ i, (P₁ i).IsUpperTriangular) (u : Fin v → F256) (hu : u ≠ 0) :
    (PMF.uniformOfFintype (Fin m → Matrix (Fin v) (Fin m) F256)).map
        (fun P₂ => (BlockKeyMaterial.mk O P₁ P₂ hP₁).signingSystemMatrix u) =
      PMF.uniformOfFintype (Matrix (Fin m) (Fin m) F256) ∧
      ((PMF.uniformOfFintype (Fin m → Matrix (Fin v) (Fin m) F256)).toOuterMeasure
        {P₂ | ¬ IsUnit ((BlockKeyMaterial.mk O P₁ P₂ hP₁).signingSystemMatrix u).det}) ≤
        (255 : ℝ≥0∞)⁻¹ := by
  refine ⟨map_uniform_mixedBlock_signingSystemMatrix O P₁ hP₁ hu, ?_⟩
  have h := uniform_mixedBlock_singularity_le_of_ne_zero O P₁ hP₁ hu
  have hcard : Fintype.card F256 = 256 := BinaryField.card (w := 8) (by decide)
  rw [hcard] at h
  exact h.trans_eq (by norm_num)

example {m : ℕ} (O : Matrix (Fin 2) (Fin m) F256)
    (P₁ : Fin m → Matrix (Fin 2) (Fin 2) F256) (hP₁ : ∀ i, (P₁ i).IsUpperTriangular) :
    (PMF.uniformOfFintype (Fin m → Matrix (Fin 2) (Fin m) F256)).toOuterMeasure
        {P₂ | (16 : ℝ≥0∞)⁻¹ ≤ vinegarSingularityProb (BlockKeyMaterial.mk O P₁ P₂ hP₁)} ≤
      ((256 : ℝ≥0∞)⁻¹ ^ 2 + (255 : ℝ≥0∞)⁻¹) / (16 : ℝ≥0∞)⁻¹ ∧
      ((256 : ℝ≥0∞)⁻¹ ^ 2 + (255 : ℝ≥0∞)⁻¹) / (16 : ℝ≥0∞)⁻¹ < 1 := by
  have h := uniform_mixedBlock_markov_vinegarSingularity_le O P₁ hP₁
    (t := (16 : ℝ≥0∞)⁻¹) (by norm_num) (by norm_num)
  have hcard : Fintype.card F256 = 256 := BinaryField.card (w := 8) (by decide)
  rw [hcard] at h
  refine ⟨h.trans_eq ?_, ?_⟩
  · norm_num
  · rw [ENNReal.div_lt_iff (Or.inl (by norm_num)) (Or.inl (by norm_num)), one_mul,
      ← ENNReal.toReal_lt_toReal
        (ENNReal.add_ne_top.mpr
          ⟨ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr (by norm_num)),
            ENNReal.inv_ne_top.mpr (by norm_num)⟩)
        (ENNReal.inv_ne_top.mpr (by norm_num))]
    rw [ENNReal.toReal_add (ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr (by norm_num)))
        (ENNReal.inv_ne_top.mpr (by norm_num)),
      ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_inv,
      ENNReal.toReal_ofNat, ENNReal.toReal_ofNat, ENNReal.toReal_ofNat]
    norm_num

private def twoQueryBlockDist :
    PSDistinguisher (MultivariateQuadraticMap F256 (Fin (2 + 2)) (Fin 2))
      (Fin 2 → F256) (Fin (2 + 2) → F256) := fun _ => do
  let p₁ ← ProbOracleComp.query
    (spec := fun _ : Unit => (Fin 2 → F256) × Option (Fin (2 + 2) → F256)) ()
  let p₂ ← ProbOracleComp.query
    (spec := fun _ : Unit => (Fin 2 → F256) × Option (Fin (2 + 2) → F256)) ()
  return p₁.2.isSome && p₂.2.isSome

private theorem twoQueryBlockDist_bounded
    (pk : MultivariateQuadraticMap F256 (Fin (2 + 2)) (Fin 2)) :
    (twoQueryBlockDist pk).IsQueryBounded 2 := by
  dsimp only [twoQueryBlockDist]
  refine (ProbOracleComp.IsQueryBounded.query
    (spec := fun _ : Unit => (Fin 2 → F256) × Option (Fin (2 + 2) → F256)) ()).bind
      (m := 1) fun _ => ?_
  refine (ProbOracleComp.IsQueryBounded.query
    (spec := fun _ : Unit => (Fin 2 → F256) × Option (Fin (2 + 2) → F256)) ()).bind
      (m := 0) fun _ => ?_
  exact OracleComp.IsCostBounded.pure _ 0

example :
    Experiment.advantage
        (psExperimentReal (retryTrapdoorSystem (blockKeyTrapdoorSystem F256 2 2) 4)
          twoQueryBlockDist)
        (psExperimentReal (retryTrapdoorSystem (blockKeyTrapdoorSystem F256 2 2) 8)
          twoQueryBlockDist) ≤
      (2 : ℝ≥0) * ((16 : ℝ≥0)⁻¹) ^ 4 +
        (((256 : ℝ≥0)⁻¹) ^ 2 + (255 : ℝ≥0)⁻¹) / (16 : ℝ≥0)⁻¹ ∧
      (2 : ℝ≥0) * ((16 : ℝ≥0)⁻¹) ^ 4 +
        (((256 : ℝ≥0)⁻¹) ^ 2 + (255 : ℝ≥0)⁻¹) / (16 : ℝ≥0)⁻¹ < 1 := by
  have h := advantage_psExperimentReal_blockKeyRetry_cap_le (𝔽 := F256) (v := 2) (m := 2)
    twoQueryBlockDist twoQueryBlockDist_bounded (τ := (16 : ℝ≥0)⁻¹) (by positivity) 4 8
  have hcard : Fintype.card F256 = 256 := BinaryField.card (w := 8) (by decide)
  rw [hcard] at h
  refine ⟨h.trans_eq (by norm_num), ?_⟩
  exact_mod_cast (by norm_num :
    (2 : ℝ) * ((16 : ℝ)⁻¹) ^ 4 + (((256 : ℝ)⁻¹) ^ 2 + (255 : ℝ)⁻¹) / (16 : ℝ)⁻¹ < 1)

example :
    Game.advantage
        (ProbComp.eval (psExperimentReal
          (retryTrapdoorSystem (blockKeyTrapdoorSystem F256 2 2) 8) twoQueryBlockDist))
        ((ProbComp.eval (blockKeyGen F256 2 2)).bind fun keys =>
          OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle fun _ =>
            (PMF.uniformOfFintype (Fin 2 → F256)).bind fun y =>
              (totalConditionedSome (blockVinegarAttempt keys.2 y)).map (y, ·))
            (twoQueryBlockDist keys.1)) ≤
      (2 : ℝ≥0) * ((16 : ℝ≥0)⁻¹) ^ 8 +
        (((256 : ℝ≥0)⁻¹) ^ 2 + (255 : ℝ≥0)⁻¹) / (16 : ℝ≥0)⁻¹ ∧
      (2 : ℝ≥0) * ((16 : ℝ≥0)⁻¹) ^ 8 +
        (((256 : ℝ≥0)⁻¹) ^ 2 + (255 : ℝ≥0)⁻¹) / (16 : ℝ≥0)⁻¹ < 1 := by
  have h := advantage_psExperimentReal_blockKeyRetry_conditioned_le (𝔽 := F256) (v := 2) (m := 2)
    twoQueryBlockDist twoQueryBlockDist_bounded (τ := (16 : ℝ≥0)⁻¹) (by positivity) 8
  have hcard : Fintype.card F256 = 256 := BinaryField.card (w := 8) (by decide)
  rw [hcard] at h
  refine ⟨h.trans_eq (by norm_num), ?_⟩
  exact_mod_cast (by norm_num :
    (2 : ℝ) * ((16 : ℝ)⁻¹) ^ 8 + (((256 : ℝ)⁻¹) ^ 2 + (255 : ℝ)⁻¹) / (16 : ℝ)⁻¹ < 1)

/-! ### 4. Concrete `TrapdoorPreimageSystem` retry-cap lifting and worked composition -/

private noncomputable def halfFailSys :
    TrapdoorPreimageSystem Unit Unit (ZMod 5) (ZMod 5) where
  keyGen := pure ((), ())
  eval _ x := x
  invert _ y := do
    let ok ← ProbComp.uniform Bool
    return if ok then some y else none
  samplePreimage _ := ProbComp.uniform (ZMod 5)

private theorem halfFailSys_failProb (y : ZMod 5) :
    ProbComp.eval (halfFailSys.invert () y) none ≤ (((2 : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) := by
  simp only [halfFailSys, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
    PMF.bind_apply, PMF.uniformOfFintype_apply, PMF.pure_apply, Fintype.card_bool]
  rw [tsum_fintype, Fintype.sum_bool]
  simp only [↓reduceIte, Bool.false_eq_true, reduceCtorEq, mul_one, mul_zero, zero_add]
  rw [ENNReal.coe_inv two_ne_zero, ENNReal.coe_ofNat, Nat.cast_two]

private def twoQueryDist : PSDistinguisher Unit (ZMod 5) (ZMod 5) := fun _ => do
  let p₁ ← ProbOracleComp.query (spec := fun _ : Unit => ZMod 5 × Option (ZMod 5)) ()
  let p₂ ← ProbOracleComp.query (spec := fun _ : Unit => ZMod 5 × Option (ZMod 5)) ()
  return p₁.2.isSome && p₂.2.isSome

private theorem twoQueryDist_bounded (pk : Unit) : (twoQueryDist pk).IsQueryBounded 2 := by
  dsimp only [twoQueryDist]
  refine (ProbOracleComp.IsQueryBounded.query
    (spec := fun _ : Unit => ZMod 5 × Option (ZMod 5)) ()).bind (m := 1) fun _ => ?_
  refine (ProbOracleComp.IsQueryBounded.query
    (spec := fun _ : Unit => ZMod 5 × Option (ZMod 5)) ()).bind (m := 0) fun _ => ?_
  exact OracleComp.IsCostBounded.pure _ 0

example :
    Experiment.advantage (psExperimentReal (retryTrapdoorSystem halfFailSys 2) twoQueryDist)
        (psExperimentReal (retryTrapdoorSystem halfFailSys 8) twoQueryDist) ≤
      (2 : ℝ≥0) * ((2 : ℝ≥0)⁻¹) ^ 2 := by
  have h := advantage_psExperimentReal_retry_cap_le halfFailSys twoQueryDist twoQueryDist_bounded
    (q := (2 : ℝ≥0)⁻¹) (fun _ _ => halfFailSys_failProb) 2 8
  simpa using h

example :
    Game.advantage
        (ProbComp.eval (psExperimentReal (retryTrapdoorSystem halfFailSys 8) twoQueryDist))
        ((ProbComp.eval halfFailSys.keyGen).bind fun keys =>
          OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle fun _ =>
            (PMF.uniformOfFintype (ZMod 5)).bind fun y =>
              (totalConditionedSome (halfFailSys.invert keys.2 y)).map (y, ·))
            (twoQueryDist keys.1)) ≤
      (2 : ℝ≥0) * ((2 : ℝ≥0)⁻¹) ^ 8 :=
  advantage_psExperimentReal_retry_conditioned_le halfFailSys twoQueryDist twoQueryDist_bounded
    (q := (2 : ℝ≥0)⁻¹) (fun _ _ => halfFailSys_failProb) 8

private noncomputable def oneSignQueryForger :
    ROMSignature.Forger Unit ℕ (Fin 16 × Option (ZMod 5)) (ℕ × Fin 16) (ZMod 5) where
  Coins := Unit
  coins := pure ()
  forge _ _ := do
    let _ ← OracleComp.query
      (spec := ROMSignature.ForgerSpec ℕ (ℕ × Fin 16) (Fin 16 × Option (ZMod 5)) (ZMod 5))
      (Sum.inl 0)
    return (1, (0, none))

private theorem oneSignQueryForger_bounded : oneSignQueryForger.CallBounded 1 0 := by
  intro _ _
  refine ⟨?_, ?_⟩
  · refine OracleComp.IsCostBounded.liftBind_iff.mpr
      ⟨by simp [ROMSignature.signingCost], fun _ => OracleComp.IsCostBounded.pure _ 0⟩
  · refine OracleComp.IsCostBounded.liftBind_iff.mpr
      ⟨by simp [ROMSignature.hashCost], fun _ => OracleComp.IsCostBounded.pure _ 0⟩

example :
    Game.succProbability
        (ROMSignature.eufCmaGame
          (saltedScheme (retryTrapdoorSystem halfFailSys 8) (Fin 16)) oneSignQueryForger) ≤
      (0 + 1 : ℝ≥0) *
        Experiment.succProbability
          (Signature.targetExperiment (retryTrapdoorSystem halfFailSys 8).toRawScheme
            (fun _ => ProbComp.uniform (ZMod 5))
            (saltedInverter (retryTrapdoorSystem halfFailSys 8) (Fin 16) 0
              (liftForger oneSignQueryForger (pure ())))) +
      Experiment.advantage
        (psExperimentReal (retryTrapdoorSystem halfFailSys 16)
          (saltedPSDistinguisher (retryTrapdoorSystem halfFailSys 16) (Fin 16)
            (liftForger oneSignQueryForger (pure ()))))
        (psExperimentSim (retryTrapdoorSystem halfFailSys 16)
          (saltedPSDistinguisher (retryTrapdoorSystem halfFailSys 16) (Fin 16)
            (liftForger oneSignQueryForger (pure ())))) +
      (1 : ℝ≥0) * ((2 : ℝ≥0)⁻¹) ^ 8 +
      ((1 * 0 + Nat.choose 1 2 : ℕ) : ℝ≥0) * (Fintype.card (Fin 16) : ℝ≥0)⁻¹ := by
  simpa using eufCmaGame_saltedScheme_retryTrapdoorSystem_le halfFailSys oneSignQueryForger
    (pure ()) (by simp [oneSignQueryForger, ProbComp.eval_pure]) oneSignQueryForger_bounded
    (q := (2 : ℝ≥0)⁻¹) (fun _ _ => halfFailSys_failProb) 16 8

end CslibFrontierTests.Crypto.UOVVinegarRetry
