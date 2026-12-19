/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.HQC.INDCPA
import CslibFrontier.Crypto.Computational.HQC.Concrete

/-! Checked key-dependent-message clients for the ideal-core HQC-PKE IND-CPA algebraic step. -/

public section

namespace CslibFrontierTests.HQCINDCPA

open Cslib Cslib.BitString Cslib.Crypto Cslib.Crypto.HQC Cslib.Probability

/-- A positive toy instance with proper truncation and the source equality `ωᵣ = ωₑ`. -/
abbrev toyParams : PKEParams where
  n := 2
  k := 1
  ell := 1
  omega := 1
  omegaR := 1
  omegaE := 1
  delta := 1
  ell_le_n := by decide
  omega_le_n := by decide
  omegaR_le_n := by decide
  omegaE_le_n := by decide

local instance : NeZero toyParams.n := ⟨by decide⟩
local instance : NeZero toyParams.codeLen := ⟨by decide⟩

/-- At this toy length the message and retained codeword are both one bit. -/
def encode (message : PKEMessage toyParams) : Codeword toyParams := message

/-- A genuine two-stage client whose two challenge messages and saved state depend on the public
key. The second stage combines that state with the retained ciphertext bit. -/
noncomputable def keyDependentAdversary :
    TwoStage (PKEPublicKey toyParams) (MessagePair (PKEMessage toyParams))
      (PKECiphertext toyParams) Bool Bool where
  choose pk := pure
    (⟨(fun _ => parity toyParams.n pk.h), (fun _ => parity toyParams.n pk.s)⟩,
      parity toyParams.n pk.h)
  guess state ciphertext := pure (state ^^ ciphertext.v 0)

example : ProbComp.eval (indCpaGame toyParams encode keyDependentAdversary) =
    twoRealGame toyParams encode keyDependentAdversary :=
  eval_indCpaGame_eq_twoRealGame toyParams encode keyDependentAdversary

example : twoUniformGame toyParams encode keyDependentAdversary =
    threeRealGame toyParams encode keyDependentAdversary :=
  twoUniformGame_eq_threeRealGame toyParams encode keyDependentAdversary rfl

example : threeUniformGame toyParams encode keyDependentAdversary =
    PMF.uniformOfFintype Bool :=
  threeUniformGame_eq_uniform toyParams encode keyDependentAdversary

example :
    Game.guessingAdvantage (ProbComp.eval (indCpaGame toyParams encode keyDependentAdversary)) ≤
      Game.advantage (twoRealGame toyParams encode keyDependentAdversary)
        (twoUniformGame toyParams encode keyDependentAdversary) +
      Game.advantage (threeRealGame toyParams encode keyDependentAdversary)
        (threeUniformGame toyParams encode keyDependentAdversary) :=
  indCpaAdvantage_idealCore_le toyParams encode keyDependentAdversary rfl

section ConcreteChecks

/-- Positive-weight HQC parameters with `7`-bit repetition code (`n = 8, ℓ = 1, k = 1`) and
noise budget `2 * ω * ωᵣ + ωₑ = 3 ≤ Δ`. -/
private abbrev rep7Params : PKEParams where
  n := 8
  k := 1
  ell := 1
  omega := 1
  omegaR := 1
  omegaE := 1
  delta := 3
  ell_le_n := by decide
  omega_le_n := by decide
  omegaR_le_n := by decide
  omegaE_le_n := by decide

private def rep7Encode : PKEMessage rep7Params → Codeword rep7Params :=
  fun m _ => m 0

private def rep7Decode : Codeword rep7Params → PKEMessage rep7Params :=
  fun w _ => decide (4 ≤ weight w)

private theorem rep7_decoderCorrects :
    DecoderCorrects rep7Params rep7Encode rep7Decode := by
  intro m e he
  dsimp only [rep7Params, PKEParams.codeLen] at *
  ext i
  fin_cases i
  by_cases hm : m 0 = true
  · have hcomp : rep7Encode m + e = fun j => !e j := by
      ext j
      simp [rep7Encode, hm]
      cases e j <;> rfl
    have hnot := weight_not e
    have hle : 4 ≤ weight (rep7Encode m + e) := by
      have hcard : Fintype.card (Fin rep7Params.codeLen) = 7 := rfl
      rw [hcomp, hnot, hcard]
      omega
    simp [rep7Decode, hm, hle]
  · have hm' : m 0 = false := Bool.eq_false_iff.mpr hm
    have hzero : rep7Encode m + e = e := by
      ext j
      simp [rep7Encode, hm']
      cases e j <;> rfl
    have hlt : ¬ 4 ≤ weight (rep7Encode m + e) := by
      rw [hzero]
      omega
    simp [rep7Decode, hm', hlt]

private def rep7Msg0 : PKEMessage rep7Params := fun _ => false

private def rep7Msg1 : PKEMessage rep7Params := fun _ => true

private theorem rep7Msg0_ne_rep7Msg1 : rep7Msg0 ≠ rep7Msg1 := fun h => by
  have := congrFun h 0
  cases this

example : (toExplicitCoinPKE rep7Params rep7Encode rep7Decode).toPKE.Correct :=
  pkeCorrect_of_weight_bound rep7Params rep7Encode rep7Decode rep7_decoderCorrects (by decide)

example :
    Experiment.advantage
      ((toExplicitCoinPKE rep7Params rep7Encode rep7Decode).toPKE.cpaExperiment
        (fun _ _ _ => true) (witnessRecoveryAdversary rep7Params rep7Decode rep7Msg0 rep7Msg1)
        false)
      ((toExplicitCoinPKE rep7Params rep7Encode rep7Decode).toPKE.cpaExperiment
        (fun _ _ _ => true) (witnessRecoveryAdversary rep7Params rep7Decode rep7Msg0 rep7Msg1)
        true) = 1 :=
  cpaAdvantage_witnessRecoveryAdversary_eq_one rep7Params rep7Encode rep7Decode
    rep7_decoderCorrects (by decide) rep7Msg0_ne_rep7Msg1

example :
    Game.guessingAdvantage
      (ProbComp.eval
        (indCpaGame rep7Params rep7Encode
          (witnessRecoveryAdversary rep7Params rep7Decode rep7Msg0 rep7Msg1))) = 2⁻¹ :=
  indCpaAdvantage_witnessRecoveryAdversary_eq_half rep7Params rep7Encode rep7Decode
    rep7_decoderCorrects (by decide) rep7Msg0_ne_rep7Msg1

private abbrev zeroMaskWeightParams : PKEParams where
  n := 8
  k := 1
  ell := 1
  omega := 0
  omegaR := 1
  omegaE := 1
  delta := 3
  ell_le_n := by decide
  omega_le_n := by decide
  omegaR_le_n := by decide
  omegaE_le_n := by decide

example :
    Experiment.advantage
      ((toExplicitCoinPKE zeroMaskWeightParams rep7Encode rep7Decode).toPKE.cpaExperiment
        (fun _ _ _ => true) (zeroMaskAdversary zeroMaskWeightParams rep7Decode rep7Msg0 rep7Msg1)
        false)
      ((toExplicitCoinPKE zeroMaskWeightParams rep7Encode rep7Decode).toPKE.cpaExperiment
        (fun _ _ _ => true) (zeroMaskAdversary zeroMaskWeightParams rep7Decode rep7Msg0 rep7Msg1)
        true) = 1 :=
  cpaAdvantage_zeroMaskAdversary_eq_one zeroMaskWeightParams rep7Encode rep7Decode
    rep7_decoderCorrects (Or.inl rfl) (by decide) rep7Msg0_ne_rep7Msg1

private abbrev zeroMaskR0Params : PKEParams where
  n := 8
  k := 1
  ell := 1
  omega := 1
  omegaR := 0
  omegaE := 1
  delta := 3
  ell_le_n := by decide
  omega_le_n := by decide
  omegaR_le_n := by decide
  omegaE_le_n := by decide

example :
    Experiment.advantage
      ((toExplicitCoinPKE zeroMaskR0Params rep7Encode rep7Decode).toPKE.cpaExperiment
        (fun _ _ _ => true) (zeroMaskAdversary zeroMaskR0Params rep7Decode rep7Msg0 rep7Msg1)
        false)
      ((toExplicitCoinPKE zeroMaskR0Params rep7Encode rep7Decode).toPKE.cpaExperiment
        (fun _ _ _ => true) (zeroMaskAdversary zeroMaskR0Params rep7Decode rep7Msg0 rep7Msg1)
        true) = 1 :=
  cpaAdvantage_zeroMaskAdversary_eq_one zeroMaskR0Params rep7Encode rep7Decode
    rep7_decoderCorrects (Or.inr rfl) (by decide) rep7Msg0_ne_rep7Msg1

example :
    Experiment.advantage
      ((toExplicitCoinPKE toyParams encode id).toPKE.cpaExperiment
        (fun _ _ _ => true) keyDependentAdversary false)
      ((toExplicitCoinPKE toyParams encode id).toPKE.cpaExperiment
        (fun _ _ _ => true) keyDependentAdversary true) =
    2 * Game.guessingAdvantage
      (ProbComp.eval (indCpaGame toyParams encode keyDependentAdversary)) :=
  cpaAdvantage_toExplicitCoinPKE_eq_two_mul_indCpaAdvantage toyParams encode id
    keyDependentAdversary

end ConcreteChecks

end CslibFrontierTests.HQCINDCPA
