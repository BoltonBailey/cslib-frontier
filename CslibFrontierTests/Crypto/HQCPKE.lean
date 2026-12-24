/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Primitives.HQC.Correctness
import CslibFrontier.Crypto.Primitives.HQC.RMRS
meta import CslibFrontier.Crypto.Primitives.HQC.SupportSampling
import CslibFrontier.Crypto.Primitives.HQC.SupportCircuit.PolyTime
import CslibFrontier.Computability.Circuit.Quantum.Reversible.Resources
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Probability.PMF.Support

/-!
# HQC Concrete Tests (PKE, Correctness, Support Sampling, Syndrome, Support Circuits)

Consolidated executable and finite-law regression tests for ideal HQC-PKE decoding and failure
boundaries, support sampling, syndrome truncation counterexamples, and reversible support-sampler
circuits.
-/

set_option linter.privateModule false

section

namespace CslibFrontierTests.HQCPKE

open Cslib Cslib.BitString Cslib.Crypto.HQC Cslib.Crypto.Protocols Cslib.Probability

/-- A positive toy instance with proper one-bit truncation and positive source weights. -/
abbrev toyParams : PKEParams where
  n := 4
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

local instance : NeZero toyParams.codeLen := ⟨by decide⟩

example : 0 < toyParams.n ∧ 0 < toyParams.ell ∧ toyParams.ell < toyParams.n ∧
    0 < toyParams.omega ∧ 0 < toyParams.omegaR ∧ 0 < toyParams.omegaE := by
  decide

/-- The length-three repetition code. -/
def repetitionEncode (m : PKEMessage toyParams) : Codeword toyParams :=
  fun _ => m 0

/-- Majority decoding for the length-three repetition code. -/
def repetitionDecode (w : Codeword toyParams) : PKEMessage toyParams :=
  fun _ => (w 0 && w 1) || (w 0 && w 2) || (w 1 && w 2)

/-- A deliberately invalid decoder used to show that the correction contract has content. -/
def falseDecode (_ : Codeword toyParams) : PKEMessage toyParams :=
  fun _ => false

theorem repetition_corrects : DecoderCorrects toyParams repetitionEncode repetitionDecode := by
  unfold DecoderCorrects repetitionEncode repetitionDecode
  decide

theorem falseDecode_not_corrects : ¬DecoderCorrects toyParams repetitionEncode falseDecode := by
  unfold DecoderCorrects repetitionEncode falseDecode
  decide

example : truncate toyParams ![true, false, true, true] = ![true, false, true] := by
  decide

def h : RingWord toyParams := ![true, false, true, false]
def x : RingWord toyParams := ![true, false, false, false]
def y : RingWord toyParams := ![false, true, false, false]
def error : RingWord toyParams := ![false, false, true, false]

/-- Choosing `r₁ = x` and `r₂ = y` makes the two product errors cancel, leaving `error`. -/
def coins : PKECoins toyParams := ⟨y, error, x⟩

example : weight x = toyParams.omega ∧ weight y = toyParams.omega ∧
    weight coins.r2 = toyParams.omegaR ∧ weight coins.e = toyParams.omegaE ∧
      weight coins.r1 = toyParams.omegaR := by
  decide

example : pkeDecryptionNoise toyParams x y coins = error := by
  decide

example : weight (truncate toyParams (pkeDecryptionNoise toyParams x y coins)) ≤
    toyParams.delta := by
  decide

example (m : PKEMessage toyParams) :
    pkeDecrypt toyParams repetitionDecode y
      (pkeEncrypt toyParams repetitionEncode (expandedPublicKey toyParams h x y) m coins) = m :=
  pkeDecrypt_encrypt_eq_of_weight_le toyParams repetitionEncode repetitionDecode repetition_corrects
    h x y m coins (by decide)

noncomputable def toyPKE :=
  toExplicitCoinPKE toyParams repetitionEncode repetitionDecode

example (m : PKEMessage toyParams) :
    toyPKE.dec y (toyPKE.encDet (expandedPublicKey toyParams h x y) m coins) = some m := by
  exact congrArg some (pkeDecrypt_encrypt_eq_of_weight_le toyParams repetitionEncode
    repetitionDecode repetition_corrects h x y m coins (by decide))

end CslibFrontierTests.HQCPKE

end

section

namespace CslibFrontierTests.HQCCorrectness

open Cslib Cslib.BitString Cslib.Crypto.HQC Cslib.Crypto.Protocols Cslib.Probability

/-- A one-bit, positive-weight instance whose complete decryption noise always exceeds radius
zero. It checks that the source event and its probability are not vacuous. -/
abbrev failureParams : PKEParams where
  n := 1
  k := 1
  ell := 0
  omega := 1
  omegaR := 1
  omegaE := 1
  delta := 0
  ell_le_n := by decide
  omega_le_n := by decide
  omegaR_le_n := by decide
  omegaE_le_n := by decide

local instance : NeZero failureParams.codeLen := ⟨by decide⟩

def failureEncode (m : PKEMessage failureParams) : Codeword failureParams := m

def failureDecode (w : Codeword failureParams) : PKEMessage failureParams := w

theorem failureDecoder_corrects : DecoderCorrects failureParams failureEncode failureDecode := by
  unfold DecoderCorrects failureEncode failureDecode
  decide

def one : RingWord failureParams := ![true]

def failingCoins : PKECoins failureParams := ⟨one, one, one⟩

example : pkeFullNoiseFailure failureParams one one failingCoins := by
  change failureParams.delta < weight
    (pkeDecryptionNoise failureParams one one failingCoins)
  decide

private theorem failureExperiment_support_eq :
    (ProbComp.eval (pkeFullNoiseFailureExperiment failureParams)).support = {true} := by
  have hall : ∀ b ∈ (ProbComp.eval (pkeFullNoiseFailureExperiment failureParams)).support,
      b = true := by
    intro b hb
    obtain ⟨y, hy, x, hx, coins, hcoins, hb⟩ :=
      (mem_support_pkeFullNoiseFailureExperiment_iff failureParams).mp hb
    have hone : ∀ z : RingWord failureParams, weight z = 1 → z = one := by
      decide
    have hy' := hone y
      (weight_of_mem_support_sampleFixedWeight failureParams failureParams.omega_le_n hy)
    have hx' := hone x
      (weight_of_mem_support_sampleFixedWeight failureParams failureParams.omega_le_n hx)
    obtain ⟨hr2, he, hr1⟩ := pkeSampleCoins_support failureParams hcoins
    have hr2' := hone coins.r2 hr2
    have he' := hone coins.e he
    have hr1' := hone coins.r1 hr1
    have hcoins' : coins = failingCoins := by
      cases coins with
      | mk r2 e r1 =>
          change r2 = one at hr2'
          change e = one at he'
          change r1 = one at hr1'
          subst r2
          subst e
          subst r1
          rfl
    rw [hb]
    rw [hx', hy', hcoins']
    decide
  apply Set.Subset.antisymm
  · intro b hb
    exact Set.mem_singleton_iff.mpr (hall b hb)
  · intro b hb
    simp only [Set.mem_singleton_iff] at hb
    subst b
    obtain ⟨b, hb⟩ :=
      (ProbComp.eval (pkeFullNoiseFailureExperiment failureParams)).support_nonempty
    have hb' := hall b hb
    simpa only [hb'] using hb

example : pkeFullNoiseFailureProbability failureParams = 1 := by
  exact (pkeFullNoiseFailureProbability_eq_one_iff failureParams).2
    failureExperiment_support_eq

private theorem fullNoiseFailureMass_le_one (P : PKEParams) :
    pkeFullNoiseFailureMass P ≤ 1 := by
  rw [pkeFullNoiseFailureMass_eq_iterated_expect]
  refine (ProbComp.expect_mono fun _ => ?_).trans_eq (ProbComp.expect_const _ 1)
  refine (ProbComp.expect_mono fun _ => ?_).trans_eq (ProbComp.expect_const _ 1)
  refine (ProbComp.expect_mono fun _ => ?_).trans_eq (ProbComp.expect_const _ 1)
  refine (ProbComp.expect_mono fun _ => ?_).trans_eq (ProbComp.expect_const _ 1)
  refine (ProbComp.expect_mono fun _ => ?_).trans_eq (ProbComp.expect_const _ 1)
  split <;> simp only [le_refl, zero_le]

example :
    (toExplicitCoinPKE failureParams failureEncode failureDecode).DeltaCorrect 1 := by
  apply pkeDeltaCorrect_of_fullNoiseFailureProbability_le failureParams failureEncode failureDecode
    failureDecoder_corrects
  rw [pkeFullNoiseFailureProbability_eq_toReal_mass]
  simpa only [ENNReal.toReal_one] using
    ENNReal.toReal_mono (by simp) (fullNoiseFailureMass_le_one failureParams)

end CslibFrontierTests.HQCCorrectness

end

section

namespace CslibFrontierTests.HQCSupportSampling

open Cslib Cslib.Crypto.HQC Cslib.Probability Finset
open scoped ENNReal

-- The descending pass uses the corrected suffix. The duplicate at index one becomes one;
-- index zero then sees a collision with the retained four and becomes zero.
example : scanSupport 0 ![4, 4, 4] = ![0, 1, 4] := by decide
example : supportFromWords 3 5 ![7, 7, 7] = {0, 1, 4} := by decide
example : supportFromWords 3 5 ![6, 4] = {0, 3} := by decide

-- The source's scan and the set-level resolver agree even without range or freshness premises.
example : scanSupport 0 ![0, 0, 0] = ![0, 1, 0] := by decide
example : (resolveSupport 0 ![0, 0, 0]).card = 2 := by decide

-- This fibre distinguishes multiply-high from reduction modulo five, and also handles `M = 0`.
example : Nat.card {u : Fin 8 // u.val * 5 / 8 = 2} = 1 := by
  rw [Cslib.ForMathlib.Nat.card_mul_div_fiber (M := 8) (d := 5) ⟨2, by decide⟩]
  decide
example : Nat.card {u : Fin 0 // u.val * 5 / 0 = 2} = 0 := by
  rw [Cslib.ForMathlib.Nat.card_mul_div_fiber (M := 0) (d := 5) ⟨2, by decide⟩]
  decide
example : Fintype.card {u : Fin 8 // u.val % 5 = 2} = 2 := by decide

-- Of the 64 equiprobable two-word arrays, four give {2,4}; the ideal law gives mass 1/10.
private theorem toy_fiber :
    Nat.card {words : Fin 2 → Fin 8 // supportFromWords 3 5 words = {2, 4}} = 4 := by
  rw [Nat.card_eq_fintype_card]
  decide

example : (ProbComp.eval (sampleSupport2 3 5 2) {2, 4}).toReal = 1 / 16 := by
  rw [eval_sampleSupport2, PMF.uniformOfFintype_map_apply]
  change ((Nat.card {words : Fin 2 → Fin 8 // supportFromWords 3 5 words = {2, 4}} : ℝ≥0∞) /
    Fintype.card (Fin 2 → Fin 8)).toReal = _
  rw [toy_fiber]
  norm_num [ENNReal.toReal_div]

example : (ProbComp.eval (sampleSupportFrom (idealCandidate 5) 0 2) {2, 4}).toReal = 1 / 10 := by
  rw [eval_idealSupport (by decide)]
  norm_num [PMF.uniformOfFinset_apply, Finset.mem_powersetCard, Finset.card_powersetCard,
    Finset.subset_iff, ENNReal.toReal_inv, Nat.choose]

example : (supportLowerDensity 3 5 0 2).toReal = 5 / 8 ∧
    (supportUpperDensity 3 5 0 2).toReal = 15 / 8 := by
  rw [supportLowerDensity_toReal, supportUpperDensity_toReal (by decide)]
  norm_num [Fin.prod_univ_succ]

-- Empty and full supports instantiate the abstract bounds without a positivity assumption on w.
example : supportLowerDensity 0 0 0 0 = 1 ∧ supportUpperDensity 0 0 0 0 = 1 := by
  simp [supportLowerDensity, supportUpperDensity]

-- A constant negative payoff refutes the unqualified real-valued formulation printed in Lemma 6.5.
example : ¬ ((-1 : ℝ) ≤ (15 / 8) * (-1)) := by norm_num

-- HQC v5.1 Tables 8 and 17: both secret and encryption weights fit the support, every index fits
-- 16 bits, and every shrinking interval is at most the 32-bit word range.
example : 67 ≤ 17669 ∧ 76 ≤ 17669 ∧ 17669 < 2 ^ 16 ∧ 17669 ≤ 2 ^ 32 := by decide
example : 101 ≤ 35851 ∧ 114 ≤ 35851 ∧ 35851 < 2 ^ 16 ∧ 35851 ≤ 2 ^ 32 := by decide
example : 132 ≤ 57637 ∧ 150 ≤ 57637 ∧ 57637 < 2 ^ 16 ∧ 57637 ≤ 2 ^ 32 := by decide

-- Executable regression tests at HQC-128 weight `w = 66` (`n = 17669`), exercising the `@[csimp]`
-- implementation `scanSupportImpl` on all-colliding, cascading-collision, and word-derived inputs.
section

set_option linter.hashCommand false

#guard List.ofFn (scanSupport 0 (fun _ : Fin 66 => 17000)) == List.range 65 ++ [17000]
#guard List.ofFn (scanSupport 0 (fun j : Fin 66 => if j.val = 65 then 65 else j.val + 1)) ==
  List.range 66
#guard
  let words : Fin 66 → Fin (2 ^ 32) :=
    fun j => ⟨(1000000007 * (j.val + 1)) % 2 ^ 32, Nat.mod_lt _ (by decide)⟩
  let cands : Fin 66 → ℕ :=
    fun j => j.val + (words j).val * (17669 - j.val) / 2 ^ 32
  let out := List.ofFn (scanSupport 0 cands)
  out.length == 66 && out.toFinset == supportFromWords 32 17669 words

end

end CslibFrontierTests.HQCSupportSampling

end

section

namespace CslibFrontierTests.HQCSyndrome

open Cslib Cslib.BitString Cslib.Crypto Cslib.Crypto.HQC Cslib.Probability Finset

-- The source's ideal support sampler supplies exactly the fixed-weight law used by the
-- distributions, including the boundary layers.
example :
    (ProbComp.eval (sampleSupportFrom (idealCandidate 4) 0 0)).map (indicatorVector 4) =
      PMF.uniformOfFinset (weightLayer 4 0) (weightLayer_nonempty (by decide)) :=
  eval_idealSupport_map_indicatorVector (by decide)

example :
    (ProbComp.eval (sampleSupportFrom (idealCandidate 4) 0 4)).map (indicatorVector 4) =
      PMF.uniformOfFinset (weightLayer 4 4) (weightLayer_nonempty (by decide)) :=
  eval_idealSupport_map_indicatorVector (by decide)

private def delta0 : BitString 4 := ![true, false, false, false]
private def e1 : BitString 4 := ![false, true, false, false]
private def e2 : BitString 4 := ![false, false, true, false]
private def e3 : BitString 4 := ![false, false, false, true]

-- Full uniform sampling is not a valid comparison baseline for a parity-constrained syndrome:
-- this odd word is supported by the former and excluded by the required even-parity law.
example : delta0 ∈ (PMF.uniformOfFintype (BitString 4)).support ∧
    delta0 ∉ (uniformParity 4 (syndromeParity 1 true)).support := by
  constructor
  · exact PMF.mem_support_uniformOfFintype delta0
  · rw [mem_support_uniformParity]
    decide

-- Both the real and comparison two-block laws expose the same deterministic parity test.
example :
    (realSyndromeLaw 4 1 (by decide) true).map (fun sample => parity 4 sample.value) =
      PMF.pure false := by
  simpa [syndromeParity] using map_parity_realSyndromeLaw (n := 4) (w := 1) (by decide) true

example :
    (uniformSyndromeLaw 4 1 true).map (fun sample => parity 4 sample.value) =
      PMF.pure false := by
  simpa [syndromeParity] using map_parity_uniformSyndromeLaw 4 1 true

private def parityContinuation (sample : SyndromeSample 4) : Experiment :=
  pure (parity 4 sample.value)

-- The distribution laws compose directly with the existing security-game continuation API.
example :
    Game.withSetup (realSyndromeLaw 4 1 (by decide) true) parityContinuation =
      PMF.pure false := by
  change (realSyndromeLaw 4 1 (by decide) true).bind
      (PMF.pure ∘ fun sample => parity 4 sample.value) = PMF.pure false
  rw [PMF.bind_pure_comp]
  simpa [syndromeParity] using map_parity_realSyndromeLaw (n := 4) (w := 1) (by decide) true

example :
    Game.withSetup (uniformSyndromeLaw 4 1 true) parityContinuation = PMF.pure false := by
  change (uniformSyndromeLaw 4 1 true).bind
      (PMF.pure ∘ fun sample => parity 4 sample.value) = PMF.pure false
  rw [PMF.bind_pure_comp]
  simpa [syndromeParity] using map_parity_uniformSyndromeLaw 4 1 true

-- Retaining no coordinates produces the unique empty second block.
example :
    (realTruncatedSyndromeLaw 4 0 1 (by decide) (by decide) true true).map
        (fun sample => sample.secondValue) = PMF.pure ![] := by
  apply PMF.map_eq_pure_iff.mpr
  intro sample _
  funext i
  exact Fin.elim0 i

-- Retaining all coordinates exposes the complete second syndrome from the shared witness.
example {sample : TruncatedSyndromeSample 4 4}
    (hs : sample ∈
      (realTruncatedSyndromeLaw 4 4 1 (by decide) (by decide) true true).support) :
    ∃ x y z : BitString 4,
      weight x = 1 ∧ weight y = 1 ∧ weight z = 1 ∧
        sample.firstValue = syndrome sample.firstBlock x z ∧
          sample.secondValue = syndrome sample.secondBlock y z := by
  rw [mem_support_realTruncatedSyndromeLaw_iff] at hs
  obtain ⟨_, _, x, y, z, hx, hy, hz, hfirst, hsecond⟩ := hs
  refine ⟨x, y, z, hx, hy, hz, hfirst, ?_⟩
  simpa using hsecond

private def sharedSecretCounterexample : TruncatedSyndromeSample 4 3 :=
  ⟨delta0, delta0, ![true, true, false, false], ![false, false, true]⟩

private theorem syndrome_delta0 (x z : BitString 4) : syndrome delta0 x z = x + z := by
  ext i
  fin_cases i <;>
    simp [syndrome, delta0, Matrix.mulVec, dotProduct, Matrix.circulant_apply, Fin.sum_univ_succ,
      Bool.mul_eq_and, Bool.add_eq_xor]

private theorem sharedSecretCounterexample_redrawn :
    sharedSecretCounterexample =
      ⟨delta0, delta0, syndrome delta0 e1 delta0,
        syndrome delta0 e3 e2 ∘ Fin.castLEEmb (by decide : 3 ≤ 4)⟩ := by
  rw [syndrome_delta0, syndrome_delta0]
  unfold sharedSecretCounterexample delta0 e1 e2 e3
  congr 1 <;> funext i <;> fin_cases i <;> rfl

private theorem no_shared_third :
    ¬∃ x y z : BitString 4,
      weight x = 1 ∧ weight y = 1 ∧ weight z = 1 ∧
        x + z = ![true, true, false, false] ∧
          (y + z) ∘ Fin.castLEEmb (by decide : 3 ≤ 4) =
            (![false, false, true] : BitString 3) := by
  decide

private theorem mem_weightOne {value : BitString 4} (hvalue : weight value = 1) :
    value ∈ (PMF.uniformOfFinset (weightLayer 4 1) (weightLayer_nonempty (by decide))).support :=
  (PMF.mem_support_uniformOfFinset_iff _ value).mpr (mem_weightLayer.mpr hvalue)

/-- An intentionally incorrect variant that redraws the third secret between components. -/
private noncomputable def redrawnTruncatedSyndromeLaw : PMF (TruncatedSyndromeSample 4 3) := do
  let h₁ ← uniformParity 4 true
  let h₂ ← uniformParity 4 true
  let x ← PMF.uniformOfFinset (weightLayer 4 1) (weightLayer_nonempty (by decide))
  let y ← PMF.uniformOfFinset (weightLayer 4 1) (weightLayer_nonempty (by decide))
  let z₁ ← PMF.uniformOfFinset (weightLayer 4 1) (weightLayer_nonempty (by decide))
  let z₂ ← PMF.uniformOfFinset (weightLayer 4 1) (weightLayer_nonempty (by decide))
  return ⟨h₁, h₂, syndrome h₁ x z₁, syndrome h₂ y z₂ ∘ Fin.castLEEmb (by decide : 3 ≤ 4)⟩

-- The displayed sample is possible with `z₁ = e0`, `z₂ = e2`, `x = e1`, and `y = e3`.
example : sharedSecretCounterexample ∈ redrawnTruncatedSyndromeLaw.support := by
  simp only [redrawnTruncatedSyndromeLaw, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
  refine ⟨delta0, ?_, delta0, ?_, e1, ?_, e3, ?_, delta0, ?_, e2, ?_, ?_⟩
  · exact (mem_support_uniformParity true delta0).mpr (by decide)
  · exact (mem_support_uniformParity true delta0).mpr (by decide)
  · exact mem_weightOne (by decide)
  · exact mem_weightOne (by decide)
  · exact mem_weightOne (by decide)
  · exact mem_weightOne (by decide)
  · exact sharedSecretCounterexample_redrawn

-- No single weight-one `z` can produce both displayed components, so the source law excludes it.
example : sharedSecretCounterexample ∉
    (realTruncatedSyndromeLaw 4 3 1 (by decide) (by decide) true true).support := by
  rw [mem_support_realTruncatedSyndromeLaw_iff]
  rintro ⟨_, _, x, y, z, hx, hy, hz, hfirst, hsecond⟩
  apply no_shared_third
  refine ⟨x, y, z, hx, hy, hz, ?_, ?_⟩
  · simpa only [sharedSecretCounterexample, syndrome_delta0] using hfirst.symm
  · simpa only [sharedSecretCounterexample, syndrome_delta0] using hsecond.symm

private def suffixThree (value : BitString 4) : BitString 3 :=
  fun i => value ⟨i.val + 1, by omega⟩

/-- An intentionally incorrect variant that retains the last three coordinates. -/
private noncomputable def suffixTruncatedSyndromeLaw : PMF (TruncatedSyndromeSample 4 3) := do
  let h₁ ← uniformParity 4 true
  let h₂ ← uniformParity 4 true
  let x ← PMF.uniformOfFinset (weightLayer 4 1) (weightLayer_nonempty (by decide))
  let y ← PMF.uniformOfFinset (weightLayer 4 1) (weightLayer_nonempty (by decide))
  let z ← PMF.uniformOfFinset (weightLayer 4 1) (weightLayer_nonempty (by decide))
  return ⟨h₁, h₂, syndrome h₁ x z, suffixThree (syndrome h₂ y z)⟩

private theorem sharedSecretCounterexample_suffix :
    sharedSecretCounterexample =
      ⟨delta0, delta0, syndrome delta0 e1 delta0,
        suffixThree (syndrome delta0 e3 delta0)⟩ := by
  rw [syndrome_delta0, syndrome_delta0]
  unfold sharedSecretCounterexample suffixThree delta0 e1 e3
  congr 1 <;> funext i <;> fin_cases i <;> rfl

-- Retaining a suffix instead of the source's designated prefix admits the displayed sample,
-- even though the actual source law above excludes it while using the same third secret.
example : sharedSecretCounterexample ∈ suffixTruncatedSyndromeLaw.support := by
  simp only [suffixTruncatedSyndromeLaw, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
  refine ⟨delta0, ?_, delta0, ?_, e1, ?_, e3, ?_, delta0, ?_, ?_⟩
  · exact (mem_support_uniformParity true delta0).mpr (by decide)
  · exact (mem_support_uniformParity true delta0).mpr (by decide)
  · exact mem_weightOne (by decide)
  · exact mem_weightOne (by decide)
  · exact mem_weightOne (by decide)
  · exact sharedSecretCounterexample_suffix

end CslibFrontierTests.HQCSyndrome

end

section

namespace CslibFrontierTests.HQCSupportCircuit

open Cslib Cslib.Crypto.HQC Cslib.Circuits Cslib.Circuits.Boolean Cslib.Quantum
open Finset Probability BitString
open Turing.MultiTapeTM ComputableInPolyTime

private def candidateBit (width : ℕ) : Circuits.Circuit signature width 1 :=
  (Circuits.Circuit.wiring signature (fun _ : Fin 1 => (0 : Fin 3))).comp
    (candidateCircuit width 3 5 1)

private theorem candidateBit_polyTime :
    ComputableInPolyTime (fun width => (candidateBit width).code) encUnary encCode := by
  have h := computableInPolyTime_compCode unary_to_binary
    (const (Circuits.Circuit.wiring signature (fun _ : Fin 1 => (0 : Fin 3))).code)
    (computableInPolyTime_candidateCircuit id' (const 3) (const 5) (const 1))
  simpa only [candidateBit, compCode_code] using h

def candidateFamily : UniformCircuitFamily :=
  .ofBooleanCircuits candidateBit candidateBit_polyTime

private theorem candidateFamily_accept (x : List Bool) :
    candidateFamily.acceptProb x =
      if (1 + (BitString.equivFin x.length (fun i => x[i]) : ℕ) * 4 / 2 ^ x.length).testBit 0
      then 1 else 0 := by
  rw [candidateFamily, UniformCircuitFamily.acceptProb_ofBooleanCircuits]
  simp only [candidateBit, Circuits.Circuit.eval_comp, Circuits.Circuit.eval_wiring,
    Function.comp_apply]
  rw [← BitString.testBit_equivFin
    ((candidateCircuit x.length 3 5 1).eval interpretation (fun i => x[i])) (0 : Fin 3),
    val_eval_candidateCircuit (by decide : 1 < 5) (by decide : 5 < 2 ^ 3)]
  rfl

-- Actual compiled quantum execution distinguishes two different fair-word inputs.
example : candidateFamily.acceptProb [false, false] = 1 := by
  rw [candidateFamily_accept]
  norm_num [BitString.val_equivFin_eq_sum, Fin.sum_univ_two]
  decide

example : candidateFamily.acceptProb [true, false] = 0 := by
  rw [candidateFamily_accept]
  norm_num [BitString.val_equivFin_eq_sum, Fin.sum_univ_two]
  decide

-- The first shrinking interval can have three elements, so this is not dyadic reduction.
example : (BitString.equivFin 2 ((candidateCircuit 2 2 3 0).eval interpretation ![true, true]) : ℕ)
    = 2 := by
  rw [val_eval_candidateCircuit (by decide) (by decide)]
  norm_num [BitString.val_equivFin_eq_sum, Fin.sum_univ_succ]

-- A zero-bit random word gives the lower endpoint, without abort or an uncharged random draw.
example : (BitString.equivFin 3 ((candidateCircuit 0 3 5 2).eval interpretation Fin.elim0) : ℕ)
    = 2 := by
  rw [val_eval_candidateCircuit (by decide) (by decide)]
  norm_num [BitString.val_equivFin_eq_sum]

-- Raw generation remains total for invalid intervals and empty outputs.
example : (candidateCode 0 0 0 1).2 = [] := by decide

example (width : ℕ) : (candidateBit width).size ≤
    63 * (width + 4) ^ 2 + 342 := by
  have h := size_candidateCircuit_le width 3 5 1
  simpa [candidateBit, Nat.add_assoc] using h

-- A collision replaces the current word, while a different later word leaves it alone.
example : (collisionStepCircuit 2 1).eval interpretation
    (Fin.append ![false, true] ![false, true]) = ![true, false] := by
  rw [eval_collisionStepCircuit]
  decide

example : (collisionStepCircuit 2 1).eval interpretation
    (Fin.append ![false, true] ![true, true]) = ![false, true] := by
  rw [eval_collisionStepCircuit]
  decide

example : (collisionStepCode 0 7).2 = [] := by decide

-- After a collision, later comparisons retain the replacement and leave the suffix intact.
example : (collisionScanCircuit 2 0 2 [0, 1]).eval interpretation
    (Fin.append ![true, true] (BitString.blocksEquiv.symm ![![true, true], ![true, false]])) =
      Fin.append ![false, false] (BitString.blocksEquiv.symm ![![true, true], ![true, false]]) := by
  rw [eval_collisionScanCircuit]
  decide

example (bits offset count : ℕ) :
    (collisionScanCircuit bits offset count (List.finRange count)).size =
      count * (13 * bits + 6) := by
  rw [size_collisionScanCircuit, List.length_finRange]

-- The head must scan the corrected suffix: raw candidates [1, 2, 2] become [0, 1, 2].
-- Comparing the head against only the original suffix would incorrectly retain 1.
example : (fun j => (BitString.equivFin 2 (BitString.block
    ((supportScanCircuit 2 0 3).eval interpretation
      (BitString.blocksEquiv.symm ![![true, false], ![false, true], ![false, true]])) j) : ℕ)) =
      ![0, 1, 2] := by
  rw [val_eval_supportScanCircuit (by decide)]
  decide

example (bits offset : ℕ) : (supportScanCircuit bits offset 0).size = 0 := by
  rw [size_supportScanCircuit]
  simp

example : (supportScanCircuit 0 0 2).size = 6 := by
  rw [size_supportScanCircuit]
  decide

-- A small non-dyadic specialization with two one-bit words and two-bit corrected positions.
private def nonDyadicSupportCircuit : Circuits.Circuit signature 2 3 :=
  supportSamplerCircuit 1 2 3 2

-- Words producing the duplicate nonzero raw candidate array `(1, 1)`.
private def nonDyadicCollisionWords : Fin 2 → Fin 2 := fun j => if j = 0 then 1 else 0

-- The corresponding two fair seed bits.
private def nonDyadicCollisionSeed : BitString 2 :=
  blocksEquiv.symm fun j => (equivFin 1).symm (nonDyadicCollisionWords j)

-- Both source candidate formulas return the nonzero value `1`.
example :
    (fun j : Fin 2 => j.val + (nonDyadicCollisionWords j).val * (3 - j.val) / 2 ^ 1) =
      fun _ => 1 := by
  decide

-- The descending collision rule replaces the first duplicate `1` by its offset `0`.
private theorem supportFromWords_nonDyadicCollision :
    supportFromWords 1 3 nonDyadicCollisionWords = {0, 1} := by
  decide

-- The concrete circuit exposes that correction in its fixed-weight output support.
example :
    nonDyadicSupportCircuit.eval interpretation nonDyadicCollisionSeed =
      indicatorVector 3 {0, 1} := by
  rw [nonDyadicSupportCircuit, eval_supportSamplerCircuit (by decide) (by decide)]
  have hseed : (fun j => equivFin 1 (block nonDyadicCollisionSeed j)) =
      nonDyadicCollisionWords := by
    funext j
    change equivFin 1
      (block (blocksEquiv.symm fun j => (equivFin 1).symm (nonDyadicCollisionWords j)) j) = _
    rw [congrFun (block_blocksEquiv_symm _) j, Equiv.apply_symm_apply]
  rw [hseed, supportFromWords_nonDyadicCollision]

-- The complete native sampler has the implemented support law and its separate resource bounds.
example :
    Reversible.samplerDist nonDyadicSupportCircuit =
      (ProbComp.eval (sampleSupport2 1 3 2)).map (indicatorVector 3) := by
  simpa only [nonDyadicSupportCircuit] using
    samplerDist_supportSamplerCircuit (width := 1) (bits := 2) (n := 3) (count := 2)
      (by decide) (by decide)

example :
    CloseTo (Reversible.samplerDist nonDyadicSupportCircuit)
      ((PMF.uniformOfFinset ((range 3).powersetCard 2)
        (powersetCard_nonempty.mpr (by decide))).map (indicatorVector 3))
      (ENNReal.ofReal (1 - (supportLowerDensity 1 3 0 2).toReal)) := by
  simpa only [nonDyadicSupportCircuit] using
    supportSamplerDist_closeTo_ideal (width := 1) (bits := 2) (n := 3) (count := 2)
      (by decide) (by decide)

example (x : BitString 2) :
    weight (nonDyadicSupportCircuit.eval interpretation x) = 2 := by
  simpa only [nonDyadicSupportCircuit] using
    weight_eval_supportSamplerCircuit (width := 1) (bits := 2) (n := 3) (count := 2)
      (by decide) (by decide) x

end CslibFrontierTests.HQCSupportCircuit

end

section

namespace CslibFrontierTests.HQCRMRS

open Cslib Cslib.BitString Cslib.Code Cslib.Crypto.HQC Cslib.Crypto.HQC.RMRS Finset

/-- Kernel-checked `HQC-128`, `HQC-192`, and `HQC-256` concatenated RMRS dimensions, decoding
radii, concatenated minimum distance bounds, and ring truncation identities. -/
theorem hqc_rmrs_parameters_verified :
    messageBits .hqc1 = 128 ∧
    codewordBits .hqc1 = 17664 ∧
    ringLen .hqc1 = 17669 ∧
    hqc128Params.codeLen = codewordBits .hqc1 ∧
    guaranteedRadius .hqc1 = 1535 ∧
    concatenatedMinDistBound .hqc1 = 5952 ∧
    messageBits .hqc3 = 192 ∧
    codewordBits .hqc3 = 35840 ∧
    ringLen .hqc3 = 35851 ∧
    hqc192Params.codeLen = codewordBits .hqc3 ∧
    guaranteedRadius .hqc3 = 2719 ∧
    concatenatedMinDistBound .hqc3 = 10560 ∧
    messageBits .hqc5 = 256 ∧
    codewordBits .hqc5 = 57600 ∧
    ringLen .hqc5 = 57637 ∧
    hqc256Params.codeLen = codewordBits .hqc5 ∧
    guaranteedRadius .hqc5 = 4799 ∧
    concatenatedMinDistBound .hqc5 = 18880 := by
  decide

/-- Explicit block-counting boundary error vector for `HQC-128` of weight
`1536 = guaranteedRadius .hqc1 + 1`: places `96 = innerThreshold .hqc1` bit flips (32 flips in each
of the 3 RM copies) in each of the first `16 = capacity .hqc1 + 1` inner blocks and `0` elsewhere.
Witnesses sharpness of the block-counting radius bound (not full outer `rmrsDecode` failure). -/
private def rmrs128BoundaryError : BitString (codewordBits .hqc1) :=
  fun idx =>
    let q := (codewordIndexEquiv .hqc1).symm idx
    decide (q.fst.val < 16 ∧ (BitString.equivFin 7 q.snd.snd).val < 32)

private theorem weight_rmrs128BoundaryError_block (i : Fin (outerBlockLen .hqc1)) :
    weight (blockSlice .hqc1 rmrs128BoundaryError i) = if i.val < 16 then 96 else 0 := by
  have hslice : blockSlice .hqc1 rmrs128BoundaryError i = fun x =>
      decide (i.val < 16 ∧ (BitString.equivFin 7 x.snd).val < 32) := by
    funext x
    simp only [blockSlice, rmrs128BoundaryError, Equiv.symm_apply_apply]
  rw [hslice]
  by_cases hi : i.val < 16
  · rw [ite_eq_left hi]
    have hfilt : (Finset.univ.filter fun x : Fin (multiplicity .hqc1) × RMPoint =>
        decide (i.val < 16 ∧ (BitString.equivFin 7 x.snd).val < 32) = true) =
        (Finset.univ : Finset (Fin (multiplicity .hqc1))) ×ˢ
          (Finset.univ.filter fun p : RMPoint => (BitString.equivFin 7 p).val < 32) := by
      ext ⟨d, p⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq, hi,
        Finset.mem_product]
    rw [weight, hfilt, Finset.card_product, Finset.card_univ, Fintype.card_fin]
    have hrm : (Finset.univ.filter fun p : RMPoint =>
        (BitString.equivFin 7 p).val < 32).card = 32 := by
      have heq : (Finset.univ.filter fun p : RMPoint =>
          (BitString.equivFin 7 p).val < 32).card =
          (Finset.univ.filter fun k : Fin (2 ^ 7) => k.val < 32).card := by
        refine Finset.card_bij (fun p _ => BitString.equivFin 7 p) ?_ ?_ ?_
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          exact hp
        · intro p₁ _ p₂ _ h
          exact (BitString.equivFin 7).injective h
        · intro k hk
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
          refine ⟨(BitString.equivFin 7).symm k, ?_, Equiv.apply_symm_apply _ k⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply]
          exact hk
      rw [heq]
      decide
    rw [hrm]
    decide
  · rw [ite_eq_right hi]
    rw [weight, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x _
    simp only [decide_eq_true_eq, hi, false_and, not_false_eq_true]

/-- **RMRS block-counting radius sharpness (`HQC-128`)**: `rmrs128BoundaryError` has exact binary
Hamming weight `1536 = guaranteedRadius .hqc1 + 1` and drives `16 = capacity .hqc1 + 1` inner
blocks to error weight `96 = innerThreshold .hqc1` (exceeding outer capacity `t₁ = 15`). -/
theorem rmrs128BoundaryError_sharpness :
    weight rmrs128BoundaryError = guaranteedRadius .hqc1 + 1 ∧
    (Finset.univ.filter fun i : Fin (outerBlockLen .hqc1) =>
      innerThreshold .hqc1 ≤ weight (blockSlice .hqc1 rmrs128BoundaryError i)).card =
      HQCReedSolomonInstance.hqc1.capacity + 1 := by
  constructor
  · rw [weight_eq_sum_blockSlice]
    have hsum : (∑ i : Fin (outerBlockLen .hqc1),
        weight (blockSlice .hqc1 rmrs128BoundaryError i)) =
        ∑ i : Fin (outerBlockLen .hqc1), if i.val < 16 then 96 else 0 :=
      Finset.sum_congr rfl fun i _ => weight_rmrs128BoundaryError_block i
    rw [hsum]
    decide
  · have hfilt : (Finset.univ.filter fun i : Fin (outerBlockLen .hqc1) =>
        innerThreshold .hqc1 ≤ weight (blockSlice .hqc1 rmrs128BoundaryError i)) =
        Finset.univ.filter fun i : Fin (outerBlockLen .hqc1) => i.val < 16 := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, weight_rmrs128BoundaryError_block]
      by_cases hi : i.val < 16
      · rw [ite_eq_left hi]
        exact ⟨fun _ => hi, fun _ => by decide⟩
      · rw [ite_eq_right hi]
        exact ⟨fun h => absurd h (by decide), fun h => absurd h hi⟩
    rw [hfilt]
    decide

private theorem card_rmPoint_bit0_bit1 (b : Bool) :
    (Finset.univ.filter fun p : RMPoint => (p 0 && (p 1 == b)) = true).card = 32 := by
  have hbij : (Finset.univ.filter fun p : RMPoint => (p 0 && (p 1 == b)) = true).card =
      (Finset.univ : Finset (BitString 5)).card := by
    refine Finset.card_bij (fun p _ => fun i : Fin 5 => p ⟨i.val + 2, by omega⟩)
      (fun _ _ => mem_univ _) ?_ ?_
    · intro p₁ hp₁ p₂ hp₂ h
      have hp₁' := (mem_filter.mp hp₁).2
      have hp₂' := (mem_filter.mp hp₂).2
      simp only [Bool.and_eq_true, beq_iff_eq] at hp₁' hp₂'
      funext ⟨k, hk⟩
      match k with
      | 0 => exact hp₁'.1.trans hp₂'.1.symm
      | 1 => exact hp₁'.2.trans hp₂'.2.symm
      | k + 2 => exact congrFun h ⟨k, by omega⟩
    · intro q _
      refine ⟨Fin.cons true (Fin.cons b q), ?_, funext fun _ => rfl⟩
      simp only [mem_filter, mem_univ, true_and, Fin.cons_zero, Bool.true_and]
      exact beq_self_eq_true b
  rw [hbij, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  decide

/-- **Inner `dRM` threshold decoding-failure witness (`HQC-128`, `μ = 3`)**: an explicit weight-`96`
(`= innerThreshold .hqc1`) error causes `drmDecode` to misdecode `⟨false, Pi.single 0 true⟩` to
`⟨false, 0⟩`, confirming that the strict inner threshold `weight < 96` is sharp. -/
theorem drmDecode_fails_at_innerThreshold :
    let m : RMMessage := ⟨false, Pi.single 0 true⟩
    let e : DRMWord (RMRS.multiplicity .hqc1) := fun x => x.snd 0 && (x.snd 1 == true)
    weight e = innerThreshold .hqc1 ∧
      drmDecode (drmEncode (RMRS.multiplicity .hqc1) m + e) ≠ m := by
  intro m e
  have hμ : RMRS.multiplicity .hqc1 = 3 := rfl
  set w : DRMWord (RMRS.multiplicity .hqc1) := drmEncode (RMRS.multiplicity .hqc1) m + e
  have hw_eq : w = fun x => x.snd 0 && (x.snd 1 == false) := by
    funext ⟨_, p⟩
    have hdot : (Pi.single (0 : Fin 7) true : BitString 7) ⬝ᵥ p = p 0 := by
      rw [dotProduct, Finset.sum_eq_single (0 : Fin 7)
        (fun i _ hi => by simp [hi]) (fun h => absurd (mem_univ _) h)]
      simp [Bool.mul_eq_and]
    simp only [w, e, m, Pi.add_apply, drmEncode_apply, rmEncode, hadamardCode_apply,
      Bool.add_eq_xor, hdot]
    cases p 0 <;> cases p 1 <;> decide
  have hwt_dup (f : RMPoint → Bool) :
      weight (fun x : Fin (RMRS.multiplicity .hqc1) × RMPoint => f x.snd) =
        3 * (Finset.univ.filter fun p : RMPoint => f p = true).card := by
    have hfilt : (Finset.univ.filter fun x : Fin (RMRS.multiplicity .hqc1) × RMPoint =>
        f x.snd = true) =
        (Finset.univ : Finset (Fin (RMRS.multiplicity .hqc1))) ×ˢ
          (Finset.univ.filter fun p : RMPoint => f p = true) := by
      ext ⟨_, p⟩
      simp
    rw [weight, hfilt, Finset.card_product, Finset.card_univ, Fintype.card_fin, hμ]
  have hwt_e : weight e = innerThreshold .hqc1 := by
    rw [show e = fun x => x.snd 0 && (x.snd 1 == true) from rfl,
      hwt_dup (fun p => p 0 && (p 1 == true)), card_rmPoint_bit0_bit1]
    decide
  have hwt_w : weight w = 96 := by
    rw [hw_eq, hwt_dup (fun p => p 0 && (p 1 == false)), card_rmPoint_bit0_bit1]
  have hcoeff0 : drmHadamardCoeff w 0 = -96 := by
    have hzero : drmEncode (RMRS.multiplicity .hqc1) ⟨false, 0⟩ = 0 :=
      funext fun _ => by simp [drmEncode, rmEncode_zero_slope, Bool.zero_eq_false]
    rw [drmHadamardCoeff_eq_hammingDist_sub, hammingDist_eq_weight_add, hzero, zero_add, hwt_w, hμ]
    omega
  have hmax : ∀ a : RMPoint, (drmHadamardCoeff w a).natAbs ≤ (drmHadamardCoeff w 0).natAbs := by
    intro a
    by_cases ha : a = 0
    · rw [ha]
    · rw [hcoeff0]
      have hle : |drmHadamardCoeff w a| ≤
          ∑ p : RMPoint, |walshSign a p * drmExpandAndSum w p| := by
        rw [drmHadamardCoeff, drmHadamardTransform_eq_sum, ite_eq_right ha, Nat.cast_zero,
          sub_zero]
        exact Finset.abs_sum_le_sum_abs _ _
      have hterm (p : RMPoint) :
          |walshSign a p * drmExpandAndSum w p| =
            if (p 0 && (p 1 == false)) = true then 3 else 0 := by
        rw [abs_mul,
          show |walshSign a p| = 1 from by
            unfold walshSign
            split_ifs <;> decide,
          one_mul,
          show drmExpandAndSum w p = if (p 0 && (p 1 == false)) = true then 3 else 0 from by
            simp only [drmExpandAndSum, hw_eq, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, hμ]
            cases p 0 <;> cases p 1 <;> decide]
        split_ifs <;> decide
      have hsum : (∑ p : RMPoint, |walshSign a p * drmExpandAndSum w p|) = 96 := by
        simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
          nsmul_eq_mul, card_rmPoint_bit0_bit1]
        decide
      exact Int.ofNat_le.mp <| (Int.natCast_natAbs _).symm ▸ hle.trans_eq hsum
  refine ⟨hwt_e, fun hdec => ?_⟩
  have hslope : drmFindPeak w = Pi.single 0 true := congrArg RMMessage.slope hdec
  rw [drmFindPeak_eq_zero_of_max w hmax] at hslope
  exact absurd (congrFun hslope 0) (by decide)

end CslibFrontierTests.HQCRMRS

end
