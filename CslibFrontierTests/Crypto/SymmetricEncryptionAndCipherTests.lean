/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Fin
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Crypto.Computational.Encryption.Bitwise.Concrete
import CslibFrontier.Crypto.Computational.Encryption.Cipher.Perfect
import CslibFrontier.Crypto.Computational.Encryption.CompositionCounterexamples
import CslibFrontier.Crypto.Computational.Encryption.EncForge.Concrete
import CslibFrontier.Crypto.Computational.Encryption.EncryptThenMAC.Concrete
import CslibFrontier.Crypto.Computational.Encryption.MessageRecovery.Concrete
import CslibFrontier.Crypto.Computational.Encryption.ParityPrediction.Concrete
import CslibFrontier.Crypto.Computational.Encryption.RandomFunctionHybrid.Concrete
import CslibFrontier.Crypto.Computational.Encryption.RepeatingCiphertexts.Concrete
import CslibFrontier.Crypto.Computational.Encryption.Roulette.Concrete
import CslibFrontier.Crypto.Game.UntilBad
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryBoundedSimulation
import CslibFrontier.Probability.BitString.List
import CslibFrontier.Probability.Guessing.UniformList
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PPT
import CslibFrontierTests.Crypto.RepeatingCiphertexts

/-!
# Symmetric encryption, composition counterexamples, and concrete boundary tests

Consolidated perfect-secrecy, composition counterexamples, bitwise encryption forgery,
Encrypt-then-MAC decryption-query boundary, and message-recovery/roulette tests.
-/

set_option linter.privateModule false

/-! ## CipherPerfect -/

section CipherPerfectSection

namespace CslibFrontierTests.Crypto.CipherPerfect

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.Cipher
open Cslib.Crypto.Protocols.PerfectSecrecy
open scoped NNReal

/-- Probe 1: dropping equal-length admissibility in `variableLengthOTPCipher 1` yields
`Experiment.advantage = 1` by distinguishing `[]` from `[false]` via ciphertext length. -/
def lenDistinguisher :
    TwoStage Unit (MessagePair {w : List Bool // w.length ≤ 1})
      {w : List Bool // w.length ≤ 1} Bool Unit where
  choose _ := pure (⟨⟨[], by decide⟩, ⟨[false], by decide⟩⟩, ())
  guess _ ct := pure (decide (ct.val.length = 0))

theorem lenDistinguisher_advantage :
    Experiment.advantage
        ((variableLengthOTPCipher 1).oneTimeExperiment (ProbComp.uniform (BitString 1))
          (fun _ _ => true) lenDistinguisher false)
        ((variableLengthOTPCipher 1).oneTimeExperiment (ProbComp.uniform (BitString 1))
          (fun _ _ => true) lenDistinguisher true) = 1 := by
  have heval : ∀ b : Bool,
      ProbComp.eval ((variableLengthOTPCipher 1).oneTimeExperiment (ProbComp.uniform (BitString 1))
        (fun _ _ => true) lenDistinguisher b) = PMF.pure (!b) := by
    intro b
    cases b <;>
      simp only [Cipher.oneTimeExperiment, variableLengthOTPCipher, ofPure, lenDistinguisher,
        lrExperiment, ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform,
        PMF.pure_bind, MessagePair.select_false, MessagePair.select_true, ↓reduceIte,
        length_varXor, List.length_nil, List.length_singleton, decide_true,
        Bool.not_false, Bool.not_true, PMF.bind_const]
    exact congrArg PMF.pure (by decide)
  rw [Experiment.advantage, heval false, heval true]
  simp [Game.advantage, Game.succProbability]

/-- Probe 2: running `otpCipher 1` with a non-uniform key sampler `pure 0` breaks semantic
security (`Experiment.advantage = 1`). -/
def bitVecZeroDistinguisher :
    TwoStage Unit (MessagePair (BitVec 1)) (BitVec 1) Bool Unit where
  choose _ := pure (⟨0, 1⟩, ())
  guess _ ct := pure (decide (ct = 0))

theorem bitVecZeroDistinguisher_advantage :
    Experiment.advantage
        ((otpCipher 1).oneTimeExperiment (pure 0) (fun _ _ => true)
          bitVecZeroDistinguisher false)
        ((otpCipher 1).oneTimeExperiment (pure 0) (fun _ _ => true)
          bitVecZeroDistinguisher true) = 1 := by
  have heval : ∀ b : Bool,
      ProbComp.eval ((otpCipher 1).oneTimeExperiment (pure 0) (fun _ _ => true)
        bitVecZeroDistinguisher b) = PMF.pure (!b) := by
    intro b
    cases b <;>
      simp [Cipher.oneTimeExperiment, otpCipher, ofPure, bitVecZeroDistinguisher, lrExperiment]
  rw [Experiment.advantage, heval false, heval true]
  simp [Game.advantage, Game.succProbability]

/-- Probe 3: the identity cipher under a uniform key has `Experiment.advantage = 1`, showing that
equal-ciphertext-law security (and `henc` when compared to a perfectly secret scheme) fails without
matching ciphertext distributions. -/
def idCipherBool : Cipher Bool Bool Bool :=
  ofPure (fun _ m => m) (fun _ c => c)

def boolDistinguisher :
    TwoStage Unit (MessagePair Bool) Bool Bool Unit where
  choose _ := pure (⟨false, true⟩, ())
  guess _ ct := pure (!ct)

theorem idCipherBool_advantage :
    Experiment.advantage
        (idCipherBool.oneTimeExperiment (ProbComp.uniform Bool) (fun _ _ => true)
          boolDistinguisher false)
        (idCipherBool.oneTimeExperiment (ProbComp.uniform Bool) (fun _ _ => true)
          boolDistinguisher true) = 1 := by
  have heval : ∀ b : Bool,
      ProbComp.eval (idCipherBool.oneTimeExperiment (ProbComp.uniform Bool) (fun _ _ => true)
        boolDistinguisher b) = PMF.pure (!b) := by
    intro b
    cases b <;>
      simp only [Cipher.oneTimeExperiment, idCipherBool, ofPure, boolDistinguisher, lrExperiment,
        ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform, PMF.pure_bind,
        MessagePair.select_false, MessagePair.select_true, ↓reduceIte, Bool.not_false,
        Bool.not_true, PMF.bind_const]
  rw [Experiment.advantage, heval false, heval true]
  simp [Game.advantage, Game.succProbability]

/-- A randomized cipher: a fresh uniform bit beside the padded message bit. -/
noncomputable def nonceCipher : Cipher Bool Bool (Bool × Bool) where
  encrypt k m := do
    let r ← ProbComp.uniform Bool
    pure (r, m ^^ k)
  decrypt k c := some (c.2 ^^ k)

theorem nonceCipher_ciphertextDist_eq (m₀ m₁ : Bool) :
    nonceCipher.ciphertextDist (ProbComp.uniform Bool) m₀ =
      nonceCipher.ciphertextDist (ProbComp.uniform Bool) m₁ := by
  ext ⟨r, c⟩
  simp only [ciphertextDist, nonceCipher, ProbComp.eval_bind, ProbComp.eval_uniform,
    ProbComp.eval_pure, PMF.bind_apply, PMF.uniformOfFintype_apply, Fintype.card_bool,
    tsum_bool, PMF.pure_apply]
  cases m₀ <;> cases m₁ <;> cases r <;> cases c <;> simp [add_comm]

example {σ : Type} (A : TwoStage Unit (MessagePair Bool) (Bool × Bool) Bool σ) :
    Experiment.advantage
      (nonceCipher.oneTimeExperiment (ProbComp.uniform Bool) (fun _ _ => true) A false)
      (nonceCipher.oneTimeExperiment (ProbComp.uniform Bool) (fun _ _ => true) A true) = 0 :=
  advantage_oneTimeExperiment_eq_zero_of_ciphertextDist_eq _ _ _
    (fun m₀ m₁ _ => nonceCipher_ciphertextDist_eq m₀ m₁) A

/-- Client holding `EncScheme.CiphertextIndist` directly via
`advantage_oneTimeExperiment_eq_zero_of_ciphertextDist_eq` and `ciphertextDist_eq_encScheme`. -/
example {K M C σ : Type} (S : EncScheme M K C) (hS : S.CiphertextIndist)
    (E : Cipher K M C) (sampleKey : ProbComp K)
    (hgen : S.gen = ProbComp.eval sampleKey)
    (henc : ∀ k m, ProbComp.eval (E.encrypt k m) = S.enc k m)
    (A : TwoStage Unit (MessagePair M) C Bool σ) :
    Experiment.advantage (E.oneTimeExperiment sampleKey (fun _ _ => true) A false)
      (E.oneTimeExperiment sampleKey (fun _ _ => true) A true) = 0 := by
  refine advantage_oneTimeExperiment_eq_zero_of_ciphertextDist_eq E sampleKey _
    (fun m₀ m₁ _ => ?_) A
  rw [ciphertextDist_eq_encScheme E sampleKey S hgen henc m₀,
    ciphertextDist_eq_encScheme E sampleKey S hgen henc m₁]
  exact hS m₀ m₁

/-- Theorem 2.10 instance for `Cipher.oneTimeExperiment` via
`Experiment.advantage_eq_two_mul_guessingAdvantage_guessBit`: for `idCipherBool` and
`boolDistinguisher`, `2 * guessingAdvantage = 1`. -/
example :
    2 * Game.guessingAdvantage (ProbComp.eval (Experiment.guessBit
      (idCipherBool.oneTimeExperiment (ProbComp.uniform Bool) (fun _ _ => true)
        boolDistinguisher))) = 1 := by
  rw [← Experiment.advantage_eq_two_mul_guessingAdvantage_guessBit, idCipherBool_advantage]

/-- Theorem 2.10 instance for `variableLengthOTPCipher 2`: every adversary has bit-guessing
advantage `0`. -/
example {σ : Type}
    (A : TwoStage Unit (MessagePair {w : List Bool // w.length ≤ 2})
      {w : List Bool // w.length ≤ 2} Bool σ) :
    Game.guessingAdvantage (ProbComp.eval (Experiment.guessBit
      ((variableLengthOTPCipher 2).oneTimeExperiment (ProbComp.uniform (BitString 2))
        (fun m₀ m₁ => decide (m₀.val.length = m₁.val.length)) A))) = 0 := by
  have h := Experiment.advantage_eq_two_mul_guessingAdvantage_guessBit
    ((variableLengthOTPCipher 2).oneTimeExperiment (ProbComp.uniform (BitString 2))
      (fun m₀ m₁ => decide (m₀.val.length = m₁.val.length)) A)
  rw [advantage_oneTimeExperiment_variableLengthOTPCipher] at h
  have hcoe : (2 : ℝ≥0) * _ = 0 := h.symm
  rcases mul_eq_zero.mp hcoe with h2 | hg
  · norm_num at h2
  · exact hg

end CslibFrontierTests.Crypto.CipherPerfect

end CipherPerfectSection

/-! ## CompositionCounterexamples -/

section CompositionCounterexamplesSection

namespace CslibFrontierTests.Crypto.CompositionCounterexamples

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-- Concrete message-echo family `fun _ x => x`, used to exercise `prfCipher`, `prfMAC`,
`prfEncryptThenMAC`, `tailFallback`, and `prfEncryptThenMACRedundantTag` on concrete inputs. -/
def echoFamily (_ x : List Bool) : List Bool := x

theorem echoFamily_polyTime :
    ComputableInPolyTime (fun p : List Bool × List Bool => echoFamily p.1 p.2)
      (encProd encBits encBits) encBits := by
  dsimp [echoFamily]
  polytime

theorem echoFamily_length (key query : List Bool) (h : query.length = key.length) :
    (echoFamily key query).length = key.length :=
  h

/-- Concrete instantiation of the randomized `prfCipher` on `echoFamily`. -/
noncomputable def echoPrfCipher : SymmetricCipher :=
  prfCipher echoFamily echoFamily_polyTime echoFamily_length

/-- Concrete reindexed `prfMAC` on `echoFamily` authenticating `2 * n`-bit ciphertexts. -/
noncomputable def echoPrfMAC : MACScheme :=
  (prfMAC echoFamily echoFamily_polyTime).reindex (fun n => 2 * n) (by polytime)

/-- Concrete instantiation of `prfEncryptThenMAC` on `echoFamily`. -/
noncomputable def echoPrfEtM : SymmetricCipher :=
  prfEncryptThenMAC echoFamily echoFamily_polyTime echoFamily_length

/-- Concrete instantiation of `prfEncryptThenMACRedundantTag` on `echoFamily`. -/
noncomputable def echoPrfEtMRedundant : SymmetricCipher :=
  prfEncryptThenMACRedundantTag echoFamily echoFamily_polyTime echoFamily_length

/-- Zero-query CI adversary that outputs `0^n`. -/
def zeroCIAdversary : CIAdversary :=
  fun n _ => ProbOracleComp.sample (pure (List.replicate n false))

theorem isOraclePPT_zeroCIAdversary : IsOraclePPT encBits zeroCIAdversary := by
  have hrep : ComputableInPolyTime
      (fun p : ℕ × List Bool => List.replicate p.1 false)
      (encProd encUnary encBits) encBits := by polytime
  exact hrep.isPPTOn.isOraclePPTOn.isOraclePPT

theorem isQueryBounded_zeroCIAdversary (n : ℕ) :
    (zeroCIAdversary n []).IsQueryBounded 0 :=
  ProbOracleComp.IsQueryBounded.sample (pure (List.replicate n false))

/-- Every `echoPrfMAC` tag under a key sampled at parameter `n` has length at most `2 * n`. -/
theorem echoPrfMAC_tag_length_le (n : ℕ) (km : List Bool)
    (hkm : km ∈ (ProbComp.eval (echoPrfMAC.keyGen n)).support)
    (m : List Bool) (_hm : m.length = echoPrfMAC.msgLen n)
    (tag : List Bool) (htag : tag ∈ (ProbComp.eval (echoPrfMAC.sign km m)).support) :
    tag.length ≤ 2 * n := by
  change km ∈ (ProbComp.eval (BitString.sampleList (2 * n))).support at hkm
  rw [BitString.eval_sampleList, BitString.mem_support_uniformList_iff] at hkm
  change tag ∈ (ProbComp.eval (pure (prfOracle echoFamily km.length km m))).support at htag
  rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at htag
  subst htag
  unfold prfOracle
  split_ifs with hlen
  · exact (echoFamily_length km m hlen).le.trans hkm.le
  · simp

/-! ### Concrete Evaluation of `tailFallback`, `redundantTag`, and `prfEncryptThenMACRedundantTag`
-/

-- Both an honest `echoPrfEtM` ciphertext `ct` and its prepended-`false` maul `false :: ct`
-- decrypt to the same plaintext under `echoPrfEtM.tailFallback`.
example :
    echoPrfEtM.tailFallback.decrypt 2
      (encProd encBits encBits ([true, false], [false, true, true, false]))
      (encProd encBits encBits
        ([true, false, false, true], [true, false, false, true])) =
      some [true, true] ∧
    echoPrfEtM.tailFallback.decrypt 2
      (encProd encBits encBits ([true, false], [false, true, true, false]))
      (false :: encProd encBits encBits
        ([true, false, false, true], [true, false, false, true])) =
      some [true, true] := by
  exact ⟨rfl, rfl⟩

-- `echoPrfMAC.redundantTag.verify` accepts both the honest tag and `false :: tag`, while
-- rejecting a tag whose direct and tail verifications both fail.
example :
    echoPrfMAC.redundantTag.verify
      [false, true, true, false]
      [true, false, false, true]
      [true, false, false, true] = true ∧
    echoPrfMAC.redundantTag.verify
      [false, true, true, false]
      [true, false, false, true]
      [false, true, false, false, true] = true ∧
    echoPrfMAC.redundantTag.verify
      [false, true, true, false]
      [true, false, false, true]
      [false, false, false, true] = false := by
  exact ⟨rfl, rfl, rfl⟩

-- `echoPrfEtMRedundant.decrypt` accepts both the honest ciphertext `encProd (c, tag)` and its
-- tag-prepended maul `encProd (c, false :: tag)`.
example :
    echoPrfEtMRedundant.decrypt 2
      (encProd encBits encBits ([true, false], [false, true, true, false]))
      (encProd encBits encBits
        ([true, false, false, true], [true, false, false, true])) =
      some [true, true] ∧
    echoPrfEtMRedundant.decrypt 2
      (encProd encBits encBits ([true, false], [false, true, true, false]))
      (encProd encBits encBits
        ([true, false, false, true], [false, true, false, false, true])) =
      some [true, true] := by
  exact ⟨rfl, rfl⟩

/-! ### Composed `IsPPT` and `IsOraclePPT` Certificates -/

example (bit : Bool) (n : ℕ) :
    IsPPT encBool (fun n _ => echoPrfEtM.encForgeGame zeroCIAdversary n) ∧
    IsPPT encBool
      (fun n _ =>
        echoPrfEtM.encForgeGame (SymmetricCipher.tailCIAdversary zeroCIAdversary) n) ∧
    IsPPT encBool
      (fun n _ =>
        echoPrfEtM.tailFallback.ciOneTimeGame
          (SymmetricCipher.prependFalseBitCIAdversary false (fun m => 6 * m + 2)) n) ∧
    IsPPT encBool
      (fun n _ =>
        echoPrfEtM.tailFallback.ccaOneTimeGame
          (SymmetricCipher.tailFallbackCCAAdversary (fun m => 6 * m + 2)) bit n) ∧
    IsPPT encBool
      (fun n _ =>
        echoPrfMAC.redundantTag.sufOneTimeGame
          (echoPrfMAC.redundantTagForger (fun m => 2 * m)) n) ∧
    IsPPT encBool
      (fun n _ =>
        echoPrfEtMRedundant.ciOneTimeGame
          (etmRedundantCIAdversary (fun m => 6 * m + 2)) n) ∧
    IsPPT encBool
      (fun n _ =>
        echoPrfEtMRedundant.ccaOneTimeGame
          (etmRedundantCCAAdversary (fun m => 6 * m + 2)) bit n) ∧
    (SymmetricCipher.tailCIAdversary zeroCIAdversary n []).IsQueryBounded 0 :=
  ⟨echoPrfEtM.isPPT_encForgeGame isOraclePPT_zeroCIAdversary,
   echoPrfEtM.isPPT_encForgeGame
    (SymmetricCipher.isOraclePPT_tailCIAdversary isOraclePPT_zeroCIAdversary),
   echoPrfEtM.tailFallback.isPPT_ciOneTimeGame
    (SymmetricCipher.isOraclePPT_prependFalseBitCIAdversary false (by polytime)),
   echoPrfEtM.tailFallback.isPPT_ccaOneTimeGame
    (SymmetricCipher.isOraclePPT_tailFallbackCCAAdversary (by polytime)) bit,
   echoPrfMAC.redundantTag.isPPT_sufOneTimeGame
    (echoPrfMAC.isOraclePPT_redundantTagForger (by polytime)),
   echoPrfEtMRedundant.isPPT_ciOneTimeGame
    (isOraclePPT_etmRedundantCIAdversary (by polytime)),
   echoPrfEtMRedundant.isPPT_ccaOneTimeGame
    (isOraclePPT_etmRedundantCCAAdversary (by polytime)) bit,
   SymmetricCipher.isQueryBounded_tailCIAdversary zeroCIAdversary n []
    (isQueryBounded_zeroCIAdversary n)⟩

/-! ### Quantitative `encForgeGame` and `eufCmaGame` Bounds -/

example (n : ℕ) (forger : Forger) :
    Game.succProbability (ProbComp.eval (echoPrfEtM.encForgeGame zeroCIAdversary n)) ≤
      Game.succProbability (ProbComp.eval (echoPrfEtM.ciGame zeroCIAdversary n)) ∧
    Game.succProbability (ProbComp.eval (echoPrfEtM.encForgeGame zeroCIAdversary n)) ≤
      Game.succProbability
        (ProbComp.eval
          (echoPrfMAC.eufCmaGame
            (etmToMACForger echoPrfCipher echoPrfMAC (fun n => 2 * n) zeroCIAdversary) n)) ∧
    Game.succProbability
        (ProbComp.eval (echoPrfEtM.tailFallback.encForgeGame zeroCIAdversary n)) ≤
      Game.succProbability (ProbComp.eval (echoPrfEtM.encForgeGame zeroCIAdversary n)) +
        Game.succProbability
          (ProbComp.eval
            (echoPrfEtM.encForgeGame (SymmetricCipher.tailCIAdversary zeroCIAdversary) n)) ∧
    Game.succProbability (ProbComp.eval (echoPrfMAC.redundantTag.eufCmaGame forger n)) ≤
      Game.succProbability (ProbComp.eval (echoPrfMAC.eufCmaGame forger n)) +
        Game.succProbability
          (ProbComp.eval (echoPrfMAC.eufCmaGame (MACScheme.tailTagForger forger) n)) := by
  exact ⟨echoPrfEtM.succProbability_encForgeGame_le_ciGame zeroCIAdversary n,
    succProbability_encForgeGame_encryptThenMAC_le echoPrfCipher echoPrfMAC
      (prfCipher_ciphertext_length echoFamily echoFamily_polyTime echoFamily_length)
      (fun n => 2 * n) zeroCIAdversary n (echoPrfMAC_tag_length_le n),
    echoPrfEtM.succProbability_encForgeGame_tailFallback_le zeroCIAdversary n,
    echoPrfMAC.succProbability_eufCmaGame_redundantTag_le forger n⟩

/-! ### Concrete Attack Evaluations and Insecurity of `echoPrfEtM.tailFallback` (KL Ex. 5.10) -/

example (n : ℕ) :
    ProbComp.eval
      (echoPrfEtM.tailFallback.ciOneTimeGame
        (SymmetricCipher.prependFalseBitCIAdversary false (fun m => 6 * m + 2)) n) =
        PMF.pure true ∧
    ProbComp.eval
      (echoPrfEtM.tailFallback.ciGame
        (SymmetricCipher.prependFalseBitCIAdversary false (fun m => 6 * m + 2)) n) =
        PMF.pure true ∧
    ¬ echoPrfEtM.tailFallback.OneTimeCiphertextIntegrity ∧
    ¬ echoPrfEtM.tailFallback.CiphertextIntegrity ∧
    ¬ echoPrfEtM.tailFallback.OneTimeAuthenticatedEncryption ∧
    ¬ echoPrfEtM.tailFallback.AuthenticatedEncryption := by
  have hctLen : ∀ m ke, ke ∈ (ProbComp.eval (echoPrfCipher.keyGen m)).support →
      ∀ msg, msg.length = m →
      ∀ c ∈ (ProbComp.eval (echoPrfCipher.encrypt m ke msg)).support,
        c.length = echoPrfMAC.msgLen m :=
    prfCipher_ciphertext_length echoFamily echoFamily_polyTime echoFamily_length
  have hct (k : List Bool) (hk : k ∈ (ProbComp.eval (echoPrfEtM.keyGen n)).support)
      (m : List Bool) (hm : m.length = n)
      (ct : List Bool) (hct : ct ∈ (ProbComp.eval (echoPrfEtM.encrypt n k m)).support) :
      ct.length ≤ 6 * n + 2 := by
    change k ∈ (ProbComp.eval
      ((encryptThenMAC echoPrfCipher echoPrfMAC hctLen).keyGen n)).support at hk
    simp only [encryptThenMAC, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hk
    obtain ⟨ke, hke, km, hkm, rfl⟩ := hk
    change ct ∈ (ProbComp.eval ((encryptThenMAC echoPrfCipher echoPrfMAC hctLen).encrypt n
      (encProd encBits encBits (ke, km)) m)).support at hct
    simp only [encryptThenMAC, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hct
    obtain ⟨c, hc, tag, htag, rfl⟩ := hct
    rw [undelimit_encProd_encBits] at hc
    rw [dropDelimited_encProd_encBits] at htag
    have hcLen : c.length = 2 * n :=
      prfCipher_ciphertext_length echoFamily echoFamily_polyTime echoFamily_length n ke hke m hm
        c hc
    have htagLen := echoPrfMAC_tag_length_le n km hkm c hcLen tag htag
    simp only [length_encProd, encBits_apply, hcLen]
    omega
  exact ⟨echoPrfEtM.eval_ciOneTimeGame_tailFallback_prependFalseBitCIAdversary
      false (fun m => 6 * m + 2) n hct,
    echoPrfEtM.eval_ciGame_tailFallback_prependFalseBitCIAdversary
      false (fun m => 6 * m + 2) n hct,
    echoPrfEtM.not_oneTimeCiphertextIntegrity_tailFallback,
    echoPrfEtM.not_ciphertextIntegrity_tailFallback,
    echoPrfEtM.not_oneTimeAuthenticatedEncryption_tailFallback,
    echoPrfEtM.not_authenticatedEncryption_tailFallback⟩

/-! ### Concrete Attack Evaluations and Insecurity of `echoPrfMAC.redundantTag` and
`echoPrfEtMRedundant` (KL Ex. 5.4) -/

example (n : ℕ) :
    ProbComp.eval
      (echoPrfMAC.redundantTag.sufOneTimeGame
        (echoPrfMAC.redundantTagForger (fun m => 2 * m)) n) = PMF.pure true ∧
    ProbComp.eval
      (echoPrfMAC.redundantTag.sufCmaGame
        (echoPrfMAC.redundantTagForger (fun m => 2 * m)) n) = PMF.pure true ∧
    ProbComp.eval
      (echoPrfEtMRedundant.ciOneTimeGame
        (etmRedundantCIAdversary (fun m => 6 * m + 2)) n) = PMF.pure true ∧
    ProbComp.eval
      (echoPrfEtMRedundant.ciGame
        (etmRedundantCIAdversary (fun m => 6 * m + 2)) n) = PMF.pure true ∧
    ¬ echoPrfMAC.redundantTag.OneTimeSUFCMA ∧
    ¬ echoPrfMAC.redundantTag.SUFCMA ∧
    ¬ echoPrfEtMRedundant.OneTimeCiphertextIntegrity ∧
    ¬ echoPrfEtMRedundant.CiphertextIntegrity ∧
    ¬ echoPrfEtMRedundant.OneTimeAuthenticatedEncryption ∧
    ¬ echoPrfEtMRedundant.AuthenticatedEncryption ∧
    ¬ echoPrfEtMRedundant.OneTimeINDCCA ∧
    ¬ echoPrfEtMRedundant.INDCCA := by
  have htag_le := echoPrfMAC_tag_length_le n
  have hctLen : ∀ m ke, ke ∈ (ProbComp.eval (echoPrfCipher.keyGen m)).support →
      ∀ msg, msg.length = m →
      ∀ c ∈ (ProbComp.eval (echoPrfCipher.encrypt m ke msg)).support,
        c.length = echoPrfMAC.msgLen m :=
    prfCipher_ciphertext_length echoFamily echoFamily_polyTime echoFamily_length
  have hctBound (k : List Bool) (hk : k ∈ (ProbComp.eval (echoPrfEtMRedundant.keyGen n)).support)
      (m : List Bool) (hm : m.length = n)
      (ct : List Bool) (hct : ct ∈ (ProbComp.eval (echoPrfEtMRedundant.encrypt n k m)).support) :
      ct.length ≤ 6 * n + 2 := by
    change k ∈ (ProbComp.eval
      ((encryptThenMAC echoPrfCipher echoPrfMAC.redundantTag hctLen).keyGen n)).support at hk
    simp only [encryptThenMAC, MACScheme.redundantTag, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hk
    obtain ⟨ke, hke, km, hkm, rfl⟩ := hk
    change ct ∈ (ProbComp.eval
      ((encryptThenMAC echoPrfCipher echoPrfMAC.redundantTag hctLen).encrypt n
        (encProd encBits encBits (ke, km)) m)).support at hct
    simp only [encryptThenMAC, MACScheme.redundantTag, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hct
    obtain ⟨c, hc, tag, htag, rfl⟩ := hct
    rw [undelimit_encProd_encBits] at hc
    rw [dropDelimited_encProd_encBits] at htag
    have hcLen : c.length = 2 * n := hctLen n ke hke m hm c hc
    have htagLen : tag.length ≤ 2 * n := htag_le km hkm c hcLen tag htag
    simp only [length_encProd, encBits_apply, hcLen]
    omega
  exact ⟨echoPrfMAC.eval_sufOneTimeGame_redundantTag_redundantTagForger (fun m => 2 * m) n htag_le,
    echoPrfMAC.eval_sufCmaGame_redundantTag_redundantTagForger (fun m => 2 * m) n htag_le,
    eval_ciOneTimeGame_encryptThenMAC_redundantTag_etmRedundantCIAdversary
      echoPrfCipher echoPrfMAC hctLen (fun m => 6 * m + 2) n hctBound,
    eval_ciGame_encryptThenMAC_redundantTag_etmRedundantCIAdversary
      echoPrfCipher echoPrfMAC hctLen (fun m => 6 * m + 2) n hctBound,
    echoPrfMAC.not_oneTimeSUFCMA_redundantTag,
    echoPrfMAC.not_sufCma_redundantTag,
    not_oneTimeCiphertextIntegrity_encryptThenMAC_redundantTag echoPrfCipher echoPrfMAC hctLen,
    not_ciphertextIntegrity_encryptThenMAC_redundantTag echoPrfCipher echoPrfMAC hctLen,
    not_oneTimeAuthenticatedEncryption_encryptThenMAC_redundantTag echoPrfCipher echoPrfMAC hctLen,
    not_authenticatedEncryption_encryptThenMAC_redundantTag echoPrfCipher echoPrfMAC hctLen,
    not_oneTimeINDCCA_encryptThenMAC_redundantTag echoPrfCipher echoPrfMAC hctLen,
    not_indcca_encryptThenMAC_redundantTag echoPrfCipher echoPrfMAC hctLen⟩

end CslibFrontierTests.Crypto.CompositionCounterexamples

end CompositionCounterexamplesSection

/-! ## ConcreteBitwiseEncForgeRfh -/

section ConcreteBitwiseEncForgeRfhSection

namespace Cslib.Crypto.Tests

open Cslib.Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### Bitwise concrete and converse checks -/

private def emptyKeyGen : ℕ → ProbComp (List Bool × List Bool) :=
  fun _ => pure ([], [])

private def leakyBitEncrypt : ℕ → List Bool → Bool → ProbComp (List Bool) :=
  fun _ _ b => pure [b]

private def leakySingleBitDistinguisher : Encryption.Adversary where
  choose _ _ := pure { msg₀ := false, msg₁ := true, state := [] }
  guess _ _ ct := pure (ct == [true])

private theorem isPPT_leakySingleBitDistinguisher : leakySingleBitDistinguisher.IsPPT where
  choose :=
    (ComputableInPolyTime.const
      ({ msg₀ := false, msg₁ := true, state := [] } : Encryption.ChoiceOut Bool)).isPPTOn.congr
      fun _ => rfl
  guess := by
    have hcomp : ComputableInPolyTime
        (fun x : ℕ × List Bool × List Bool => x.2.2 == [true])
        Encryption.encGuessInput encBool := by
      have hsub : ComputableInPolyTime (fun x : ℕ × List Bool × List Bool => x.2.2)
          Encryption.encGuessInput encBits := by
        dsimp only [Encryption.encGuessInput]; fun_prop
      exact ComputableInPolyTime.beq (encB := encBits) hsub (ComputableInPolyTime.const [true])
    exact hcomp.isPPTOn.congr fun ⟨_, _, _⟩ => rfl

private theorem not_indcpa_leakyBitEncrypt :
    ¬ Encryption.INDCPA emptyKeyGen leakyBitEncrypt := by
  intro hind
  have hadv : ∀ n, Encryption.advantage
      (Encryption.game emptyKeyGen leakyBitEncrypt leakySingleBitDistinguisher) n = 1 := by
    intro n
    have hfalse : ProbComp.eval
        (Encryption.game emptyKeyGen leakyBitEncrypt leakySingleBitDistinguisher false n) =
        PMF.pure false := by
      simp [Encryption.game, Encryption.gameOn, emptyKeyGen, leakyBitEncrypt,
        leakySingleBitDistinguisher]
    have htrue : ProbComp.eval
        (Encryption.game emptyKeyGen leakyBitEncrypt leakySingleBitDistinguisher true n) =
        PMF.pure true := by
      simp [Encryption.game, Encryption.gameOn, emptyKeyGen, leakyBitEncrypt,
        leakySingleBitDistinguisher]
    rw [Encryption.advantage, hfalse, htrue]
    simp [Game.succProbability]
  have hneg := hind leakySingleBitDistinguisher isPPT_leakySingleBitDistinguisher
  have h1 : ∀ᶠ n in Filter.atTop, (1 : ℝ≥0) ≤ Game.advantage
      (ProbComp.eval
        (Encryption.game emptyKeyGen leakyBitEncrypt leakySingleBitDistinguisher false n))
      (ProbComp.eval
        (Encryption.game emptyKeyGen leakyBitEncrypt leakySingleBitDistinguisher true n)) :=
    Filter.eventually_atTop.mpr ⟨0, fun n _ => (hadv n).ge⟩
  exact not_negligible_const one_ne_zero (by negligible eventually h1)

private theorem not_wordINDCPA_bitwise_leaky :
    ¬ Encryption.WordINDCPA emptyKeyGen (Encryption.bitwiseEncrypt leakyBitEncrypt) :=
  fun hword => not_indcpa_leakyBitEncrypt
    (Encryption.indcpa_of_indcpaOn_bitwiseEncrypt (fun _ _ _ _ _ => rfl) hword)

-- Concrete `< 1` regimes comparing `dyadicSize L * ε₁` vs direct `L * ε₁ + 2⁻ᵗ`.
example :
    (100 : ℝ≥0) * (1 / 200) + ((2 : ℝ≥0) ^ 20)⁻¹ <
        (dyadicSize 100 : ℝ≥0) * (1 / 200) ∧
      (100 : ℝ≥0) * (1 / 200) + ((2 : ℝ≥0) ^ 20)⁻¹ < 1 ∧
      (dyadicSize 4 : ℝ≥0) * (1 / 16 : ℝ≥0) < 1 := by
  have hd100 : dyadicSize 100 = 128 := by decide
  have hd4 : dyadicSize 4 = 8 := by decide
  rw [hd100, hd4]
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

-- Non-vacuity on raw `(emptyKeyGen, constEncrypt)` (non-correct constant ciphertext, exercising a
-- nonzero profile-dependent `ε₁` so `ov.controlProfile B` is not erased) plus equal-length
-- necessity (`WordINDCPA ∧ ¬ INDCPAOf`).
example :
    let constEncrypt : ℕ → List Bool → Bool → ProbComp (List Bool) := fun _ _ _ => pure [false]
    let ε₁ : ℕ → Encryption.StageControlProfile → ℝ≥0 :=
      fun n B => (B.choose.tapes : ℝ≥0) * ((2 : ℝ≥0) ^ n)⁻¹
    (∃ ov : Encryption.BitwiseStageOverhead,
      Game.IndistinguishableWithin
        (fun A n => ProbComp.eval (Encryption.gameOn (Encryption.validBoundedWords (fun _ => 4))
          emptyKeyGen (Encryption.bitwiseEncrypt constEncrypt) A false n))
        (fun A n => ProbComp.eval (Encryption.gameOn (Encryption.validBoundedWords (fun _ => 4))
          emptyKeyGen (Encryption.bitwiseEncrypt constEncrypt) A true n))
        (Encryption.WithinStageControl encBits)
        fun n B => (dyadicSize 4 : ℝ≥0) * ε₁ n (ov.controlProfile B)) ∧
    (∃ ov : Encryption.BitwiseStageOverhead,
      Game.IndistinguishableWithin
        (fun A n => ProbComp.eval (Encryption.gameOn (Encryption.validBoundedWords (fun _ => 4))
          emptyKeyGen (Encryption.bitwiseEncrypt constEncrypt) A false n))
        (fun A n => ProbComp.eval (Encryption.gameOn (Encryption.validBoundedWords (fun _ => 4))
          emptyKeyGen (Encryption.bitwiseEncrypt constEncrypt) A true n))
        (Encryption.WithinStageControl encBits)
        fun n B => (4 : ℝ≥0) * ε₁ n (ov.controlProfile B) + ((2 : ℝ≥0) ^ 3)⁻¹) ∧
    Encryption.INDCPAOn (Encryption.validBoundedWords (fun _ => 4)) encBits emptyKeyGen
      (Encryption.bitwiseEncrypt constEncrypt) ∧
    Encryption.WordINDCPA emptyKeyGen (Encryption.bitwiseEncrypt constEncrypt) ∧
    ¬ Encryption.INDCPAOf encBits emptyKeyGen (Encryption.bitwiseEncrypt constEncrypt) := by
  intro constEncrypt ε₁
  have henc : IsPPTOn (encKeyedInput encBool) encBits (fun ⟨n, pk, b⟩ => constEncrypt n pk b) :=
    (ComputableInPolyTime.const [false]).isPPTOn
  have hCPA : Game.IndistinguishableWithin
      (fun D n => ProbComp.eval (Encryption.game emptyKeyGen constEncrypt D false n))
      (fun D n => ProbComp.eval (Encryption.game emptyKeyGen constEncrypt D true n))
      (Encryption.WithinStageControl encBool) ε₁ := by
    intro n B D _
    have heq : ProbComp.eval (Encryption.game emptyKeyGen constEncrypt D false n) =
        ProbComp.eval (Encryption.game emptyKeyGen constEncrypt D true n) := by
      simp [Encryption.game, Encryption.gameOn, constEncrypt]
    simp [Game.advantage, heq]
  have hneg : ∀ b : Encryption.StageControlProfile,
      PolynomiallyBounded b.choose.profile → PolynomiallyBounded b.guess.profile →
        Negligible fun n => ε₁ n b := fun b _ _ => by
    dsimp only [ε₁]; negligible
  have hc4 : ComputableInPolyTime (fun _ : ℕ => 4) encUnary encUnary :=
    ComputableInPolyTime.const 4
  have hc3 : ComputableInPolyTime (fun _ : ℕ => 3) encUnary encUnary :=
    ComputableInPolyTime.const 3
  have hvalid := Encryption.computableInPolyTime_validBoundedWords hc4
  have hlen : ∀ n, ∀ keys ∈ (ProbComp.eval (emptyKeyGen n)).support, ∀ m₀ m₁,
      Encryption.validBoundedWords (fun _ => 4) n keys.1 m₀ m₁ = true →
        m₀.length = m₁.length ∧ m₀.length ≤ 4 := fun _ _ _ _ _ hv => by
    simpa only [Encryption.validBoundedWords, Bool.and_eq_true, beq_iff_eq,
      decide_eq_true_eq] using hv
  obtain ⟨ov₁, h₁⟩ := Encryption.indcpaControlWithin_bitwiseEncrypt
    (keyGen := emptyKeyGen) (encrypt := constEncrypt) hvalid henc hc4 hlen
  obtain ⟨ov₂, h₂⟩ := Encryption.indcpaControlWithin_bitwiseEncrypt_interval
    (keyGen := emptyKeyGen) (encrypt := constEncrypt) hvalid henc hc4 hc3 hlen
  refine ⟨⟨ov₁, h₁ hCPA⟩, ⟨ov₂, h₂ hCPA⟩,
    Encryption.indcpaOn_bitwiseEncrypt_of_controlWithin hCPA hneg hvalid henc
      (PolynomiallyBounded.const 4) hlen,
    Encryption.wordINDCPA_bitwiseEncrypt_of_controlWithin (pkBound := fun _ => 0)
      (PolynomiallyBounded.const 0)
      (fun _ keys hk => by
        have : keys = ([], []) := by simpa [emptyKeyGen] using hk
        subst this; rfl) hCPA hneg henc,
    Encryption.not_indcpaOf_bitwiseEncrypt emptyKeyGen constEncrypt⟩

/-! ### EncForge concrete checks -/

private theorem encForge_keyTagXor_zeroQuery_n4 (A : CIAdversary) (hq : Game.WithinQueries 4 0 A) :
    Game.succProbability (ProbComp.eval (keyTagXorCipher.encForgeGame A 4)) ≤
      (1 / 16 : ℝ≥0) := by
  have hle := succProbability_encForgeGame_keyTagXorCipher_zeroQueries_le A 4 hq
  norm_num at hle ⊢
  exact hle

private theorem encForge_keyTagXor_oneQuery_refutes_withinQueries_4 :
    ¬ Game.SuccWithin (fun A n => ProbComp.eval (keyTagXorCipher.encForgeGame A n))
      (fun n (_ : Unit) A => Game.WithinQueries n 1 A)
      (fun _ _ => (1 / 2 : ℝ≥0)) := by
  refine Game.SuccWithin.not_of_lt 4 ()
    (SymmetricCipher.maulCIAdversary (fun n ct => ct.take n ++ flipHeadBit (ct.drop n))
      false (fun n => 2 * n))
    (SymmetricCipher.isQueryBounded_maulCIAdversary _ _ _ 4 []) ?_
  rw [succProbability_encForgeGame_keyTagXorCipher_oneQuery 4 (by decide)]
  norm_num

private theorem encForge_keyTagXor_oneQuery_n0_vs_n1 :
    Game.succProbability
        (ProbComp.eval (keyTagXorCipher.encForgeGame
          (SymmetricCipher.maulCIAdversary (fun n ct => ct.take n ++ flipHeadBit (ct.drop n))
            false (fun n => 2 * n)) 0)) = 0 ∧
      Game.succProbability
        (ProbComp.eval (keyTagXorCipher.encForgeGame
          (SymmetricCipher.maulCIAdversary (fun n ct => ct.take n ++ flipHeadBit (ct.drop n))
            false (fun n => 2 * n)) 1)) = 1 :=
  ⟨succProbability_encForgeGame_keyTagXorCipher_oneQuery_zero,
    succProbability_encForgeGame_keyTagXorCipher_oneQuery 1 le_rfl⟩

private theorem eval_ciGame_eq_encForgeGame_zero {E : SymmetricCipher} {A : CIAdversary}
    {n : ℕ} (hq : Game.WithinQueries n 0 A) :
    ProbComp.eval (E.ciGame A n) = ProbComp.eval (E.encForgeGame A n) := by
  simp only [SymmetricCipher.ciGame, SymmetricCipher.encForgeGame,
    ProbComp.eval_bind, ProbComp.eval_pure]
  refine congrArg (PMF.bind (ProbComp.eval (E.keyGen n))) (funext fun k => ?_)
  have hrun :
      ProbComp.eval ((OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
          (E.ciEncryptionOracle n k)) (A n [])).run []) =
      ProbComp.eval ((OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
          (E.encForgeOracle n k)) (A n [])).run []) := by
    rw [ProbOracleComp.eval_run_interpret_eq_runWith,
      ProbOracleComp.eval_run_interpret_eq_runWith]
    exact ProbOracleComp.runWith_of_isQueryBounded_zero _ _ hq []
  rw [hrun, PMF.ext_iff]
  intro b
  simp only [PMF.bind_apply]
  refine tsum_congr fun out => ?_
  by_cases hout : out.2 = []
  · simp [hout, Bool.and_comm]
  · have hp0 : ProbComp.eval ((OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
          (E.encForgeOracle n k)) (A n [])).run []) out = 0 := by
      by_contra hne
      rw [ProbOracleComp.eval_run_interpret_eq_runWith,
        ProbOracleComp.runWith_eq_run_interpret] at hne
      have hinv := ProbOracleComp.IsQueryBounded.run_interpret_invariant
        (fun q state => (E.encForgeOracle n k q state).eval)
        (fun rem s' => rem = 0 ∧ s' = [])
        (fun _ _ ⟨h0, _⟩ => by omega) (fun _ _ _ ⟨h0, _⟩ _ _ _ => by omega)
        hq ⟨rfl, rfl⟩ out.1 out.2 ((PMF.mem_support_iff _ out).mpr hne)
      exact hout hinv.2
    simp [hp0]

private def plainIdCipher : SymmetricCipher where
  keyGen _ := pure []
  encrypt _ _ msg := pure msg
  decrypt _ _ ct := some ct
  keyGen_ppt := (ComputableInPolyTime.const ([] : List Bool)).isPPTOn.congr fun _ => rfl
  encrypt_ppt := (show ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => p.2.2)
    (encProd encUnary (encProd encBits encBits)) encBits by fun_prop).isPPTOn
  decrypt_polyTime :=
    (ComputableInPolyTime.optionSome encBits).comp (by fun_prop)
  decrypt_encrypt _ _ _ _ _ _ hct := by
    rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hct
    simp [hct]

private noncomputable def xorPadMAC : MACScheme where
  keyGen n := BitString.sampleList n
  sign sk msg := pure (List.zipWith xor msg sk)
  verify sk msg tag := tag == List.zipWith xor msg sk
  keyGen_ppt := ComputableInPolyTime.sampleList ComputableInPolyTime.id'
  sign_ppt := (ComputableInPolyTime.bitsZipWithInput xor
    (by fun_prop) (by fun_prop)).isPPTOn
  verify_polyTime := ComputableInPolyTime.beq (encB := encBits) (by fun_prop)
    (ComputableInPolyTime.bitsZipWithInput xor (by fun_prop) (by fun_prop))
  verify_sign _ _ _ _ _ _ htag := by
    rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at htag
    simp [htag]

private theorem plainIdCipher_ciphertextLength (n : ℕ) :
    plainIdCipher.CiphertextLength n (xorPadMAC.msgLen n) := by
  intro _ _ msg hmsg ct hct
  change ct ∈ (ProbComp.eval (pure msg)).support at hct
  rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hct
  subst hct
  exact hmsg

private theorem succProbability_xorPadMAC_eufCma_zero (A : Forger) (n : ℕ)
    (hq : Game.WithinQueries n 0 A) :
    Game.succProbability (ProbComp.eval (xorPadMAC.eufCmaGame A n)) ≤
      ((2 : ℝ≥0) ^ n)⁻¹ := by
  let dummyO : Unit × List Bool → StateT (List (List Bool)) ProbComp (List Bool) :=
    fun _ s => pure ([], s)
  have hrun (sk : List Bool) :
      ProbComp.eval ((OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
          (xorPadMAC.signingOracle n sk)) (A n [])).run []) =
      ProbComp.eval ((OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
          dummyO) (A n [])).run []) := by
    rw [ProbOracleComp.eval_run_interpret_eq_runWith,
      ProbOracleComp.eval_run_interpret_eq_runWith]
    exact ProbOracleComp.runWith_of_isQueryBounded_zero _ _ hq []
  have hcomm : ProbComp.eval (xorPadMAC.eufCmaGame A n) =
      ((OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m)) dummyO)
        (A n [])).run []).eval.bind fun out =>
          (BitString.uniformList n).bind fun sk =>
            PMF.pure ((out.1.1.length == n && !out.2.contains out.1.1) &&
              (out.1.2 == List.zipWith xor out.1.1 sk)) := by
    simp only [MACScheme.eufCmaGame, ProbComp.eval_bind, ProbComp.eval_pure]
    simp_rw [hrun]
    simp only [xorPadMAC, BitString.eval_sampleList, Bool.and_assoc]
    rw [PMF.bind_comm]
  have hle : ProbComp.eval (xorPadMAC.eufCmaGame A n) true ≤ (1 : ℝ≥0∞) / 2 ^ n := by
    rw [hcomm]
    refine Probability.PMF.bind_uniformList_apply_true_le_of_unique _ n _
      (fun out => List.zipWith xor out.1.1 out.1.2) fun out _ sk hsk hne => ?_
    have hskLen : sk.length = n := BitString.length_of_mem_support_uniformList hsk
    by_cases hmsgLen : out.1.1.length = n
    · have hfalse : (out.1.2 == List.zipWith xor out.1.1 sk) = false := by
        rw [beq_eq_false_iff_ne]
        intro htag
        apply hne
        have hinv := congrArg (List.zipWith xor out.1.1) htag
        rw [BitString.zipWith_xor_self_left out.1.1 sk (hmsgLen.trans hskLen.symm)] at hinv
        exact hinv.symm
      simp [hfalse]
    · have hlenF : (out.1.1.length == n) = false := beq_false_of_ne hmsgLen
      simp [hlenF]
  refine (ENNReal.toNNReal_mono
    (ENNReal.div_ne_top ENNReal.one_ne_top (pow_ne_zero n (by norm_num : (2 : ℝ≥0∞) ≠ 0)))
    hle).trans_eq ?_
  simp [ENNReal.toNNReal_ofNat]

private theorem encForge_etm_concrete_zeroQuery :
    Game.SuccWithin (fun A n =>
        ProbComp.eval ((encryptThenMAC plainIdCipher xorPadMAC
          plainIdCipher_ciphertextLength).encForgeGame A n))
      Game.WithinQueries (fun n q => if q = 0 then ((2 : ℝ≥0) ^ n)⁻¹ else 1) := by
  have hmac : Game.SuccWithin (fun A n => ProbComp.eval (xorPadMAC.eufCmaGame A n))
      Game.WithinQueries (fun n q => if q = 0 then ((2 : ℝ≥0) ^ n)⁻¹ else 1) := by
    intro n q A hq
    by_cases hq0 : q = 0
    · subst hq0
      simpa using succProbability_xorPadMAC_eufCma_zero A n hq
    · simpa [hq0] using Game.succProbability_le_one _
  exact encryptThenMAC_encForge_succWithin_withinQueries_of_eufCma plainIdCipher xorPadMAC
    plainIdCipher_ciphertextLength hmac

private theorem encForge_etm_concrete_n4_lt_one (A : CIAdversary) (hq : Game.WithinQueries 4 0 A) :
    Game.succProbability (ProbComp.eval ((encryptThenMAC plainIdCipher xorPadMAC
      plainIdCipher_ciphertextLength).encForgeGame A 4)) < (1 : ℝ≥0) := by
  have hle := encForge_etm_concrete_zeroQuery 4 0 A hq
  simp only [↓reduceIte] at hle
  exact hle.trans_lt (by norm_num)

private theorem zeroQuery_sample_invariant
    (oracle₁ oracle₂ : (q : Unit × List Bool) → StateT (List Bool) PMF (List Bool)) :
    let prog : FunctionOracleComp Unit Bool := do
      let x ← ProbOracleComp.sample (ProbComp.unifFin 3)
      return (x.val == 0)
    ProbOracleComp.runWith oracle₁ prog [] = ProbOracleComp.runWith oracle₂ prog [] := by
  refine ProbOracleComp.runWith_of_isQueryBounded_zero oracle₁ oracle₂ ?_ []
  simpa using (ProbOracleComp.IsQueryBounded.sample (ProbComp.unifFin 3)).bind
    (fun x => OracleComp.IsCostBounded.pure (x.val == 0) 0)

/-! ### RandomFunctionHybrid concrete checks -/

private theorem rfh_twoQuery_advantage_15_16 :
    Game.advantage (ProbComp.eval (PRF.idealExperiment (twoQueryRepeatDistinguisher 4)))
        ((ProbOracleComp.runWith freshStep (twoQueryRepeatDistinguisher 4)
          ([], false)).map Prod.fst) =
      15 / 16 := by
  rw [advantage_twoQueryRepeatDistinguisher_eq 4]
  apply NNReal.eq
  rw [NNReal.coe_sub (by rw [← NNReal.coe_le_coe]; norm_num)]
  norm_num

private theorem rfh_twoQuery_boundary_n_zero :
    Game.advantage (ProbComp.eval (PRF.idealExperiment (twoQueryRepeatDistinguisher 0)))
        ((ProbOracleComp.runWith freshStep (twoQueryRepeatDistinguisher 0)
          ([], false)).map Prod.fst) =
      0 := by
  rw [advantage_twoQueryRepeatDistinguisher_eq 0]
  simp

private theorem rfh_twoQuery_freshStep_repeated_one :
    ((ProbOracleComp.runWith freshStep (twoQueryRepeatDistinguisher 4)
        ([], false)).toOuterMeasure {x | x.2.repeated = true}).toReal = 1 := by
  rw [toOuterMeasure_repeated_freshStep_twoQueryRepeat 4, ENNReal.toReal_one]

private theorem rfh_twoQuery_refutes_isQueryBounded_4 :
    ¬ Game.IndistinguishableWithin
      (fun (A : ∀ k, PRF.Adversary (BitString k) (BitString k)) k =>
        ProbComp.eval (PRF.idealExperiment (A k)))
      (fun A k => (ProbOracleComp.runWith freshStep (A k) ([], false)).map Prod.fst)
      (fun n q A => (A n).IsQueryBounded q) (fun _ _ => (1 / 2 : ℝ≥0)) := by
  refine Game.IndistinguishableWithin.not_of_lt 4 2 twoQueryRepeatDistinguisher
    (isQueryBounded_twoQueryRepeatDistinguisher 4) ?_
  rw [advantage_twoQueryRepeatDistinguisher_eq 4, ← NNReal.coe_lt_coe,
    NNReal.coe_sub (by rw [← NNReal.coe_le_coe]; norm_num)]
  norm_num

end Cslib.Crypto.Tests

end ConcreteBitwiseEncForgeRfhSection

/-! ## ConcreteEncryptThenMAC -/

section ConcreteEncryptThenMACSection

namespace CslibFrontierTests.Crypto.ConcreteEncryptThenMAC

open Cslib Cslib.Crypto Cslib.Probability ProbOracleComp Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### Shared IT Primitives -/

private noncomputable def otpCipher : SymmetricCipher where
  keyGen n := BitString.sampleList n
  encrypt _ k msg := pure (List.zipWith Bool.xor k msg)
  decrypt _ k ct := some (List.zipWith Bool.xor k ct)
  keyGen_ppt := ComputableInPolyTime.sampleList (ComputableInPolyTime.id' (encIn := encUnary))
  encrypt_ppt :=
    (ComputableInPolyTime.bitsZipWithInput Bool.xor (by fun_prop) (by fun_prop)).isPPTOn
  decrypt_polyTime :=
    (ComputableInPolyTime.optionSome encBits).comp
      (ComputableInPolyTime.bitsZipWithInput Bool.xor (by fun_prop) (by fun_prop))
  decrypt_encrypt n k hk msg hmsg ct hct := by
    change k ∈ (ProbComp.eval (BitString.sampleList n)).support at hk
    rw [BitString.eval_sampleList] at hk
    have hkLen : k.length = n := BitString.length_of_mem_support_uniformList hk
    rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hct
    subst hct
    simp [BitString.zipWith_xor_self_left k msg (hkLen.trans hmsg.symm)]

private theorem otpCipher_ctLen (n : ℕ) : otpCipher.CiphertextLength n n := by
  intro k hk msg hmsg ct hct
  change k ∈ (ProbComp.eval (BitString.sampleList n)).support at hk
  rw [BitString.eval_sampleList] at hk
  have hkLen : k.length = n := BitString.length_of_mem_support_uniformList hk
  change ct ∈ (ProbComp.eval (pure (List.zipWith Bool.xor k msg))).support at hct
  rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hct
  subst hct
  simp [hkLen, hmsg]

private noncomputable def secretKeyTagMAC : MACScheme where
  keyGen n := BitString.sampleList n
  sign sk _ := pure sk
  verify sk _ tag := tag == sk
  keyGen_ppt := ComputableInPolyTime.sampleList (ComputableInPolyTime.id' (encIn := encUnary))
  sign_ppt := (ComputableInPolyTime.fst encBits encBits).isPPTOn
  verify_polyTime := ComputableInPolyTime.beq (encB := encBits) (by fun_prop) (by fun_prop)
  verify_sign _ _ _ _ _ _ htag := by
    rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at htag
    simp [htag]

private theorem secretKeyTagMAC_tagBound (n : ℕ) :
    ∀ km ∈ (ProbComp.eval (secretKeyTagMAC.keyGen n)).support,
      ∀ c, c.length = secretKeyTagMAC.msgLen n →
      ∀ tag ∈ (ProbComp.eval (secretKeyTagMAC.sign km c)).support, tag.length ≤ n := by
  intro km hkm _ _ tag htag
  change km ∈ (ProbComp.eval (BitString.sampleList n)).support at hkm
  rw [BitString.eval_sampleList] at hkm
  change tag ∈ (ProbComp.eval (pure km)).support at htag
  rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at htag
  subst htag
  exact (BitString.length_of_mem_support_uniformList hkm).le

/-! ### 2. Decryption-Query Boundary (`advantage_ccaGame_encryptThenMAC_le`) -/

private noncomputable def oneEncZeroDecAdv : CCAAdversary := fun n _ => do
  let ct ← ProbOracleComp.query (false, encProd encBits encBits
    (List.replicate n false, List.replicate n true))
  return ct.headD false

private theorem etm_cca_posEnc_zeroDec_boundary (n : ℕ) :
    SymmetricCipher.IsDecryptionQueryBounded (oneEncZeroDecAdv n []) 0 ∧
    ¬ (oneEncZeroDecAdv n []).IsQueryBounded 0 ∧
    Game.advantage (ProbComp.eval
        ((encryptThenMAC otpCipher secretKeyTagMAC otpCipher_ctLen).ccaGame oneEncZeroDecAdv false
          n))
      (ProbComp.eval
        ((encryptThenMAC otpCipher secretKeyTagMAC otpCipher_ctLen).ccaGame oneEncZeroDecAdv true
          n)) ≤
      Game.advantage
        (ProbComp.eval
          (otpCipher.cpaGame (etmToCPAAdversary secretKeyTagMAC
            (SymmetricCipher.ccaToCPAAdversary (fun m => 2 * (m + 1) + m) oneEncZeroDecAdv))
            false n))
        (ProbComp.eval
          (otpCipher.cpaGame (etmToCPAAdversary secretKeyTagMAC
            (SymmetricCipher.ccaToCPAAdversary (fun m => 2 * (m + 1) + m) oneEncZeroDecAdv))
            true n)) := by
  have hdec : SymmetricCipher.IsDecryptionQueryBounded (oneEncZeroDecAdv n []) 0 := by
    unfold oneEncZeroDecAdv ProbOracleComp.query
    refine OracleComp.IsCostBounded.bind (n := 0) (m := 0) ?_ fun _ =>
      OracleComp.IsCostBounded.pure _ 0
    simpa using OracleComp.IsCostBounded.query
      (spec := probOracleSpec (fun _ : Bool × List Bool => List Bool))
      (cost := Sum.elim (fun _ => 0) (fun req : Bool × List Bool => if req.1 then 1 else 0))
      (Sum.inr (false, encProd encBits encBits (List.replicate n false, List.replicate n true)))
  have hnot0 : ¬ (oneEncZeroDecAdv n []).IsQueryBounded 0 := by
    intro h0
    unfold oneEncZeroDecAdv ProbOracleComp.IsQueryBounded at h0
    obtain ⟨hle, -⟩ := OracleComp.IsCostBounded.liftBind_iff.mp h0
    simp only [Sum.elim_inr] at hle
    exact Nat.not_succ_le_zero 0 hle
  have hct : (encryptThenMAC otpCipher secretKeyTagMAC otpCipher_ctLen).CiphertextLengthLE n
      (2 * (n + 1) + n) := by
    intro k hk msg hmsg ct hct'
    change k ∈ (ProbComp.eval (do
      let ke ← otpCipher.keyGen n
      let km ← secretKeyTagMAC.keyGen n
      pure (encProd encBits encBits (ke, km)))).support at hk
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
      PMF.support_pure, Set.mem_singleton_iff] at hk
    rcases hk with ⟨ke, hke, km, hkm, rfl⟩
    simp only [encryptThenMAC, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.mem_support_bind_iff, PMF.support_pure, Set.mem_singleton_iff,
      undelimit_encProd_encBits, dropDelimited_encProd_encBits] at hct'
    rcases hct' with ⟨c, hc, tag, htag', rfl⟩
    have hcLen : c.length = n := otpCipher_ctLen n ke hke msg hmsg c hc
    have htagLen : tag.length ≤ n := secretKeyTagMAC_tagBound n km hkm c hcLen tag htag'
    rw [length_encProd, encBits_apply, encBits_apply, hcLen]
    dsimp only
    omega
  have hbd := advantage_ccaGame_encryptThenMAC_le otpCipher secretKeyTagMAC otpCipher_ctLen
    (fun m => 2 * (m + 1) + m) (fun m => m) oneEncZeroDecAdv n 0 hct
    (secretKeyTagMAC_tagBound n) hdec
  exact ⟨hdec, hnot0, by simpa only [Nat.cast_zero, mul_zero, zero_mul, add_zero] using hbd⟩


end CslibFrontierTests.Crypto.ConcreteEncryptThenMAC

end ConcreteEncryptThenMACSection

/-! ## ConcreteMsgRecParityRepeatRoulette -/

section ConcreteMsgRecParityRepeatRouletteSection

namespace CslibFrontierTests.Crypto.ConcreteMsgRecParityRepeatRoulette

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.Encryption Cslib.Crypto.SymmetricCipher
open CslibFrontierTests.Crypto.RepeatingCiphertexts Turing.MultiTapeTM
open scoped NNReal

section MessageRecoveryConcreteTests

/-- Concrete message-recovery winning probability bound `1 / 16 < 1` for `otpKeyWordEncrypt` at
`n = 4` (`msgLen = 4`) against any well-typed adversary outputting 4-bit guesses. -/
private theorem otp_messageRecovery_bound (A : ℕ → List Bool → ProbComp (List Bool))
    (hA_len : ∀ n ct mHat, mHat ∈ (ProbComp.eval (A n ct)).support → mHat.length = 4) :
    Game.succProbability (ProbComp.eval (messageRecoveryWordExperiment
        (fun _ => 4) (fun _ => 4) (otpKeyWordEncrypt (fun _ => 4)) A 4)) ≤ 1 / 16 ∧
      (1 / 16 : ℝ≥0) < 1 := by
  let valid : ℕ → List Bool → List Bool → List Bool → Bool :=
    fun _ _ m₀ m₁ => m₀.length == 4 && m₁.length == 4
  have hzero : messageRecoveryWordAdvantage
      (fun _ => 4) (fun _ => 4) (otpKeyWordEncrypt (fun _ => 4)) A 4 = 0 := by
    rw [messageRecoveryWordAdvantage_eq_demKeyGameOn
      (fun _ => 4) (fun _ => 4) (otpKeyWordEncrypt (fun _ => 4)) A hA_len 4]
    rw [← eval_demKeyGame_restrict valid (fun _ => 4) (otpKeyWordEncrypt (fun _ => 4)) _ false 4,
      ← eval_demKeyGame_restrict valid (fun _ => 4) (otpKeyWordEncrypt (fun _ => 4)) _ true 4]
    exact advantage_demKeyGame_otpKeyWordEncrypt_eq_zero (fun _ => 4) 4 _
  have hbound := succProbability_messageRecoveryWordExperiment_le
    (fun _ => 4) (fun _ => 4) (otpKeyWordEncrypt (fun _ => 4)) A 4
  rw [hzero, zero_add] at hbound
  norm_num at hbound ⊢
  exact hbound

private noncomputable def keyTagLeakEncrypt (_n : ℕ) (k m : List Bool) : ProbComp (List Bool) :=
  pure (k ++ m)

private def prefixDecoder (n : ℕ) (ct : List Bool) : List Bool :=
  ct.drop n

private theorem isPPTOn_prefixRecoveryAdversary :
    IsPPTOn (encProd encUnary encBits) encBits
      (fun p => (pure (prefixDecoder p.1 p.2) : ProbComp (List Bool))) :=
  (ComputableInPolyTime.bitsDropWithInput
    (ComputableInPolyTime.snd encUnary encBits)
    (ComputableInPolyTime.fst encUnary encBits)).isPPTOn

private theorem keyTagLeak_attack_and_refutation :
    Game.succProbability (ProbComp.eval (messageRecoveryWordExperiment
        (fun _ => 4) (fun _ => 4) keyTagLeakEncrypt
        (fun n ct => pure (prefixDecoder n ct)) 4)) = 1 ∧
      messageRecoveryWordAdvantage (fun _ => 4) (fun _ => 4) keyTagLeakEncrypt
        (fun n ct => pure (prefixDecoder n ct)) 4 = 15 / 16 ∧
      AdversaryOf.IsPPT encBits
        (messageRecoveryWordToDEMAdversary (fun _ => 4)
          (fun n ct => pure (prefixDecoder n ct))) ∧
      ¬ Game.IndistinguishableWithin
        (fun B m => ProbComp.eval (demKeyGameOn
          (fun _ _ m₀ m₁ => m₀.length == 4 && m₁.length == 4)
          (fun _ => 4) keyTagLeakEncrypt B false m))
        (fun B m => ProbComp.eval (demKeyGameOn
          (fun _ _ m₀ m₁ => m₀.length == 4 && m₁.length == 4)
          (fun _ => 4) keyTagLeakEncrypt B true m))
        (fun m (_ : Unit) B => m = 4 ∧
          B = messageRecoveryWordToDEMAdversary (fun _ => 4)
            (fun n ct => pure (prefixDecoder n ct)))
        (fun _ _ => (1 / 2 : ℝ≥0)) := by
  have hrec : ∀ k ∈ (ProbComp.eval (BitString.sampleList 4)).support,
      ∀ m, m.length = 4 → ∀ ct ∈ (ProbComp.eval (keyTagLeakEncrypt 4 k m)).support,
        ∀ mHat ∈ (ProbComp.eval (pure (prefixDecoder 4 ct) : ProbComp (List Bool))).support,
          mHat = m := by
    intro k hk m hm ct hct mHat hmHat
    rw [BitString.eval_sampleList] at hk
    have hkLen : k.length = 4 := BitString.length_of_mem_support_uniformList hk
    simp only [keyTagLeakEncrypt, ProbComp.eval_pure, PMF.support_pure,
      Set.mem_singleton_iff] at hct hmHat
    subst hct hmHat
    simp [prefixDecoder, hkLen]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact succProbability_messageRecoveryWordExperiment_of_recovery
      (fun _ => 4) (fun _ => 4) keyTagLeakEncrypt (fun n ct => pure (prefixDecoder n ct)) hrec
  · rw [messageRecoveryWordAdvantage_of_recovery
      (fun _ => 4) (fun _ => 4) keyTagLeakEncrypt (fun n ct => pure (prefixDecoder n ct)) hrec]
    apply NNReal.coe_injective
    rw [NNReal.coe_sub (by rw [← NNReal.coe_le_coe]; norm_num)]
    norm_num
  · exact isPPT_messageRecoveryWordToDEMAdversary
      (ComputableInPolyTime.const 4) isPPTOn_prefixRecoveryAdversary
  · have hadv := advantage_demKeyGameOn_of_recovery (fun _ => 4) (fun _ => 4)
      keyTagLeakEncrypt (fun n ct => pure (prefixDecoder n ct)) hrec
    refine Game.IndistinguishableWithin.not_of_lt 4 () _ ⟨rfl, rfl⟩ ?_
    rw [hadv]
    apply NNReal.coe_lt_coe.mp
    rw [NNReal.coe_sub (by rw [← NNReal.coe_le_coe]; norm_num)]
    norm_num

end MessageRecoveryConcreteTests

section ParityPredictionConcreteTests

/-- Concrete parity-prediction winning probability bound `1 / 2 < 1` for `otpKeyWordEncrypt` at
`n = 1` (`msgLen = 3`) against any predictor. -/
private theorem otp_parity_bound (A : ℕ → List Bool → ProbComp Bool) :
    Game.succProbability (ProbComp.eval (parityWordExperiment
        (fun _ => 3) (fun _ => 3) (otpKeyWordEncrypt (fun _ => 3)) A 1)) ≤ 1 / 2 ∧
      (1 / 2 : ℝ≥0) < 1 := by
  let valid : ℕ → List Bool → List Bool → List Bool → Bool :=
    fun _ _ m₀ m₁ => m₀.length == 3 && m₁.length == 3
  have hzero : parityWordAdvantage
      (fun _ => 3) (fun _ => 3) (otpKeyWordEncrypt (fun _ => 3)) A 1 = 0 := by
    have heq := parityWordAdvantage_eq_half_mul_demKeyGameOn
      (fun _ => 3) (fun _ => 3) (otpKeyWordEncrypt (fun _ => 3)) A (n := 1) (by decide)
    rw [← eval_demKeyGame_restrict valid (fun _ => 3) (otpKeyWordEncrypt (fun _ => 3)) _ false 1,
      ← eval_demKeyGame_restrict valid (fun _ => 3) (otpKeyWordEncrypt (fun _ => 3)) _ true 1,
      advantage_demKeyGame_otpKeyWordEncrypt_eq_zero] at heq
    apply NNReal.coe_injective
    simpa using heq
  have hbound := succProbability_parityWordExperiment_le
    (fun _ => 3) (fun _ => 3) (otpKeyWordEncrypt (fun _ => 3)) A 1
  rw [hzero, zero_add] at hbound
  exact ⟨hbound, by norm_num⟩

private noncomputable def prependParityEncrypt (_n : ℕ) (k m : List Bool) :
    ProbComp (List Bool) :=
  pure (BitString.wordParity m :: (k ++ m))

private def headParityPred (_n : ℕ) (ct : List Bool) : Bool :=
  ct.headD false

private theorem isPPTOn_headParityAdversary :
    IsPPTOn (encProd encUnary encBits) encBool
      (fun p => (pure (headParityPred p.1 p.2) : ProbComp Bool)) :=
  ((ComputableInPolyTime.headD false).comp (ComputableInPolyTime.snd encUnary encBits)).isPPTOn

private theorem prependParity_attack_and_refutation :
    Game.succProbability (ProbComp.eval (parityWordExperiment
        (fun _ => 3) (fun _ => 3) prependParityEncrypt
        (fun n ct => pure (headParityPred n ct)) 1)) = 1 ∧
      parityWordAdvantage (fun _ => 3) (fun _ => 3) prependParityEncrypt
        (fun n ct => pure (headParityPred n ct)) 1 = 1 / 2 ∧
      AdversaryOf.IsPPT encBits
        (parityWordToDEMAdversary (fun _ => 3) (fun n ct => pure (headParityPred n ct))) ∧
      ¬ Game.IndistinguishableWithin
        (fun B m => ProbComp.eval (demKeyGameOn
          (fun _ _ m₀ m₁ => m₀.length == 3 && m₁.length == 3)
          (fun _ => 3) prependParityEncrypt B false m))
        (fun B m => ProbComp.eval (demKeyGameOn
          (fun _ _ m₀ m₁ => m₀.length == 3 && m₁.length == 3)
          (fun _ => 3) prependParityEncrypt B true m))
        (fun m (_ : Unit) B => m = 1 ∧
          B = parityWordToDEMAdversary (fun _ => 3) (fun n ct => pure (headParityPred n ct)))
        (fun _ _ => (1 / 2 : ℝ≥0)) := by
  have hpar : ∀ k ∈ (ProbComp.eval (BitString.sampleList 3)).support,
      ∀ m, m.length = 3 → ∀ ct ∈ (ProbComp.eval (prependParityEncrypt 1 k m)).support,
        ∀ b ∈ (ProbComp.eval (pure (headParityPred 1 ct) : ProbComp Bool)).support,
          b = BitString.wordParity m := by
    intro k _ m _ ct hct b hb
    simp only [prependParityEncrypt, ProbComp.eval_pure, PMF.support_pure,
      Set.mem_singleton_iff] at hct hb
    subst hct hb
    rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact succProbability_parityWordExperiment_of_predict
      (fun _ => 3) (fun _ => 3) prependParityEncrypt (fun n ct => pure (headParityPred n ct)) hpar
  · exact parityWordAdvantage_of_predict
      (fun _ => 3) (fun _ => 3) prependParityEncrypt (fun n ct => pure (headParityPred n ct)) hpar
  · exact isPPT_parityWordToDEMAdversary (ComputableInPolyTime.const 3) isPPTOn_headParityAdversary
  · have hadv := advantage_demKeyGameOn_of_predict
      (fun _ => 3) (fun _ => 3) prependParityEncrypt
      (fun n ct => pure (headParityPred n ct)) (n := 1) (by decide) hpar
    exact Game.IndistinguishableWithin.not_of_lt 1 () _ ⟨rfl, rfl⟩ (by rw [hadv]; norm_num)

end ParityPredictionConcreteTests

section RepeatingCiphertextsConcreteTests

private def selectPad : ℕ → List Bool → ℕ → List Bool → List Bool
  | 0, _, n, k => k.take n
  | b + 1, false :: rs, n, k => selectPad b rs n (k.take (2 ^ b * n))
  | b + 1, true :: rs, n, k => selectPad b rs n (k.drop (2 ^ b * n))
  | _ + 1, [], n, k => k.take n

private theorem length_selectPad :
    ∀ (b : ℕ) {r k : List Bool} {n : ℕ}, r.length = b → k.length = 2 ^ b * n →
      (selectPad b r n k).length = n
  | 0, r, k, n, _, hk => by
    simp only [pow_zero, one_mul] at hk
    simp [selectPad, hk]
  | _ + 1, [], _, _, hr, _ => by simp at hr
  | b + 1, false :: rs, k, n, hr, hk => by
    have hmul : 2 ^ b * n ≤ 2 ^ (b + 1) * n := by
      rw [pow_succ, mul_right_comm]
      exact Nat.le_mul_of_pos_right _ (by norm_num)
    exact length_selectPad b (by simpa using hr) (by simp [hk, hmul])
  | b + 1, true :: rs, k, n, hr, hk => by
    have hsub : 2 ^ (b + 1) * n - 2 ^ b * n = 2 ^ b * n := by
      rw [pow_succ, mul_two, add_mul, Nat.add_sub_cancel]
    exact length_selectPad b (by simpa using hr) (by simp [hk, hsub])

private theorem computableInPolyTime_selectPad :
    ∀ b : ℕ, ComputableInPolyTime (fun p : List Bool × (ℕ × List Bool) =>
      selectPad b p.1 p.2.1 p.2.2)
      (encProd encBits (encProd encUnary encBits)) encBits
  | 0 => by
    change ComputableInPolyTime (fun p : List Bool × (ℕ × List Bool) => p.2.2.take p.2.1) _ _
    polytime
  | b + 1 => by
    have ih := computableInPolyTime_selectPad b
    have hbody : (fun p : List Bool × (ℕ × List Bool) => selectPad (b + 1) p.1 p.2.1 p.2.2) =
        fun p =>
          if p.1.isEmpty then p.2.2.take p.2.1
          else if p.1.headD false then
            selectPad b p.1.tail p.2.1 (p.2.2.drop (2 ^ b * p.2.1))
          else
            selectPad b p.1.tail p.2.1 (p.2.2.take (2 ^ b * p.2.1)) := by
      funext ⟨r, n, k⟩
      cases r with
      | nil => rfl
      | cons hd tl => cases hd <;> rfl
    rw [hbody]
    have h1 : ComputableInPolyTime
        (fun p : List Bool × (ℕ × List Bool) =>
          selectPad b p.1.tail p.2.1 (p.2.2.drop (2 ^ b * p.2.1)))
        (encProd encBits (encProd encUnary encBits)) encBits :=
      ih.comp ((by polytime : ComputableInPolyTime
        (fun p : List Bool × (ℕ × List Bool) => (p.1.tail, (p.2.1, p.2.2.drop (2 ^ b * p.2.1))))
        (encProd encBits (encProd encUnary encBits))
        (encProd encBits (encProd encUnary encBits))))
    have h2 : ComputableInPolyTime
        (fun p : List Bool × (ℕ × List Bool) =>
          selectPad b p.1.tail p.2.1 (p.2.2.take (2 ^ b * p.2.1)))
        (encProd encBits (encProd encUnary encBits)) encBits :=
      ih.comp ((by polytime : ComputableInPolyTime
        (fun p : List Bool × (ℕ × List Bool) => (p.1.tail, (p.2.1, p.2.2.take (2 ^ b * p.2.1))))
        (encProd encBits (encProd encUnary encBits))
        (encProd encBits (encProd encUnary encBits))))
    polytime

private theorem multiPad_keyGen_ppt (b : ℕ) :
    IsPPTOn encUnary encBits (fun n => BitString.sampleList (2 ^ b * n)) := by
  ppt

private theorem multiPad_encrypt_ppt (b : ℕ) :
    IsPPTOn (encProd encUnary (encProd encBits encBits)) encBits
      (fun p => do
        let r ← BitString.sampleList b
        return r ++ List.zipWith xor (selectPad b r p.1 p.2.1) p.2.2) := by
  have _ := computableInPolyTime_selectPad b
  ppt

private theorem multiPad_decrypt_polyTime (b : ℕ) :
    ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool =>
        if p.2.2.length == b + p.1 then
          some (List.zipWith xor (selectPad b (p.2.2.take b) p.1 p.2.1) (p.2.2.drop b))
        else none)
      (encProd encUnary (encProd encBits encBits)) (encOption encBits) := by
  have _ := computableInPolyTime_selectPad b
  polytime

private theorem multiPad_decrypt_encrypt (b n : ℕ) (k : List Bool)
    (hk : k ∈ (ProbComp.eval (BitString.sampleList (2 ^ b * n))).support)
    (msg : List Bool) (hmsg : msg.length = n) (ct : List Bool)
    (hct : ct ∈ (ProbComp.eval (do
      let r ← BitString.sampleList b
      return r ++ List.zipWith xor (selectPad b r n k) msg)).support) :
    (if ct.length == b + n then
      some (List.zipWith xor (selectPad b (ct.take b) n k) (ct.drop b))
    else none) = some msg := by
  have hkLen : k.length = 2 ^ b * n :=
    BitString.length_of_mem_support_uniformList (BitString.eval_sampleList _ ▸ hk)
  simp only [ProbComp.eval_bind, BitString.eval_sampleList, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hct
  obtain ⟨r, hr, rfl⟩ := hct
  have hrLen : r.length = b := BitString.length_of_mem_support_uniformList hr
  have hpLen : (selectPad b r n k).length = n := length_selectPad b hrLen hkLen
  have hcLen : (List.zipWith xor (selectPad b r n k) msg).length = n := by simp [hpLen, hmsg]
  simp only [List.length_append, hrLen, hcLen, beq_self_eq_true, ↓reduceIte,
    List.take_left' hrLen, List.drop_left' hrLen]
  exact congrArg some (BitString.zipWith_xor_self_left _ msg (hpLen.trans hmsg.symm))

/-- Long-key random-slot multi-pad `SymmetricCipher` with `2 ^ b` independent `n`-bit pads
(key length `2 ^ b * n`): encryption samples a uniform `b`-bit slot `r` and outputs
`r ++ (pad_r ⊕ msg)`. Provides a concrete information-theoretic witness realizing `< 1` multi-query
`Game.WithinQueries` security below the Shannon key-length barrier. -/
private noncomputable def multiPadCipher (b : ℕ) : SymmetricCipher where
  keyGen n := BitString.sampleList (2 ^ b * n)
  encrypt n k msg := do
    let r ← BitString.sampleList b
    return r ++ List.zipWith xor (selectPad b r n k) msg
  decrypt n k ct :=
    if ct.length == b + n then
      some (List.zipWith xor (selectPad b (ct.take b) n k) (ct.drop b))
    else none
  ctSpace n ct := ct.length == b + n
  keyGen_ppt := multiPad_keyGen_ppt b
  encrypt_ppt := multiPad_encrypt_ppt b
  decrypt_polyTime := multiPad_decrypt_polyTime b
  decrypt_encrypt n k hk msg hmsg ct hct := multiPad_decrypt_encrypt b n k hk msg hmsg ct hct
  decrypt_eq_none_of_ctSpace_eq_false _ _ _ h := by simp [h]

private def selectPadTable (b n : ℕ) (k : List Bool) (r : BitString b) : BitString n :=
  BitString.ofList n (selectPad b (List.ofFn r) n k)

private theorem uniformList_map_selectPadTable (b n : ℕ) :
    (BitString.uniformList (2 ^ b * n)).map (selectPadTable b n) =
      PMF.pi (fun _ : BitString b => PMF.uniformOfFintype (BitString n)) := by
  induction b with
  | zero =>
    rw [pow_zero, one_mul]
    ext f
    simp only [BitString.uniformList, PMF.map_comp, PMF.pi_apply, Fintype.prod_unique,
      PMF.map_apply, PMF.uniformOfFintype_apply, tsum_fintype]
    have htab (x : BitString n) : selectPadTable 0 n (List.ofFn x) = fun _ => x := by
      funext _; simp [selectPadTable, selectPad, List.take_of_length_le List.length_ofFn.le,
        BitString.ofList_ofFn]
    rw [Finset.sum_eq_single (f default)]
    · have hf : (fun _ : BitString 0 => f default) = f :=
        funext fun r => congrArg f (Subsingleton.elim default r)
      simp only [Function.comp_apply, htab, hf, ↓reduceIte]
    · intro x _ hne
      simp [htab, show f ≠ fun _ => x from fun h => hne (congrFun h default).symm]
    · intro h; exact (h (Finset.mem_univ _)).elim
  | succ b ih =>
    have hsplit : 2 ^ (b + 1) * n = 2 ^ b * n + 2 ^ b * n := by rw [pow_succ, mul_two, add_mul]
    rw [hsplit, BitString.uniformList_add, PMF.map_bind]
    have hstep :
        ((BitString.uniformList (2 ^ b * n)).bind fun k0 =>
          ((BitString.uniformList (2 ^ b * n)).map (k0 ++ ·)).map (selectPadTable (b + 1) n)) =
        ((BitString.uniformList (2 ^ b * n)).map (selectPadTable b n)).bind fun f0 =>
          ((BitString.uniformList (2 ^ b * n)).map (selectPadTable b n)).map fun f1 r =>
            if r 0 then f1 (r ∘ Fin.succ) else f0 (r ∘ Fin.succ) := by
      simp only [PMF.bind_map, PMF.map_comp, Function.comp_def]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun k0 hk0 =>
        Probability.PMF.map_congr_on_support _ _ _ fun _ _ => funext fun r => ?_
      have hk0Len := BitString.length_of_mem_support_uniformList hk0
      cases hr0 : r 0 <;> simp [selectPadTable, List.ofFn_succ, hr0, selectPad,
        List.take_left' hk0Len, List.drop_left' hk0Len]
    rw [hstep, ih]
    ext f
    let f0 : BitString b → BitString n := fun rs => f (Fin.cons false rs)
    let f1 : BitString b → BitString n := fun rs => f (Fin.cons true rs)
    simp only [PMF.bind_apply, PMF.map_apply, tsum_fintype]
    rw [Finset.sum_eq_single f0, Finset.sum_eq_single f1]
    · have hrec : (fun r : BitString (b + 1) =>
          if r 0 then f1 (r ∘ Fin.succ) else f0 (r ∘ Fin.succ)) = f := funext fun r => by
        cases hr0 : r 0 <;>
          exact congrArg f (funext fun i => by cases i using Fin.cases <;> simp [hr0])
      simp only [hrec, ↓reduceIte, PMF.pi_apply]
      rw [← Fintype.prod_equiv (Fin.consEquiv fun _ : Fin (b + 1) => Bool)
        (fun p => PMF.uniformOfFintype (BitString n) (f (Fin.cons p.1 p.2)))
        (fun r => PMF.uniformOfFintype (BitString n) (f r)) (fun _ => rfl),
        Fintype.prod_prod_type, Fintype.prod_bool, mul_comm]
    · intro g1 _ hne
      simp [show f ≠ fun r : BitString (b + 1) =>
          if r 0 then g1 (r ∘ Fin.succ) else f0 (r ∘ Fin.succ) from fun h =>
        hne (funext fun rs => by simpa [f1] using (congrFun h (Fin.cons true rs)).symm)]
    · intro h; exact (h (Finset.mem_univ _)).elim
    · intro g0 _ hne
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun g1 _ => ?_)
      simp [show f ≠ fun r : BitString (b + 1) =>
          if r 0 then g1 (r ∘ Fin.succ) else g0 (r ∘ Fin.succ) from fun h =>
        hne (funext fun rs => by simpa [f0] using (congrFun h (Fin.cons false rs)).symm)]
    · intro h; exact (h (Finset.mem_univ _)).elim

private abbrev MultiPadCache (b n : ℕ) := RandomOracle.Cache (fun _ : BitString b => BitString n)

private noncomputable def multiPadLazyStep (b n : ℕ) (bit : Bool)
    (req : Unit × List Bool) (cache : MultiPadCache b n) :
    PMF (List Bool × (MultiPadCache b n × Bool)) :=
  let m0 := undelimit req.2
  let m1 := dropDelimited req.2
  if (m0.length == n) && (m1.length == n) then
    (PMF.uniformOfFintype (BitString b)).bind fun r =>
      let m := if bit then m1 else m0
      match cache r with
      | some pad => PMF.pure (List.ofFn r ++ List.zipWith xor (List.ofFn pad) m, (cache, true))
      | none => (PMF.uniformOfFintype (BitString n)).map fun pad =>
          (List.ofFn r ++ List.zipWith xor (List.ofFn pad) m,
            (Function.update cache r (some pad), false))
  else PMF.pure ([], (cache, false))

private noncomputable def multiPadFreshStep (b n : ℕ) (bit : Bool)
    (req : Unit × List Bool) (cache : MultiPadCache b n) :
    PMF (List Bool × (MultiPadCache b n × Bool)) :=
  let m0 := undelimit req.2
  let m1 := dropDelimited req.2
  if (m0.length == n) && (m1.length == n) then
    (PMF.uniformOfFintype (BitString b)).bind fun r =>
      let m := if bit then m1 else m0
      (PMF.uniformOfFintype (BitString n)).map fun pad =>
        (List.ofFn r ++ List.zipWith xor (List.ofFn pad) m,
          (Function.update cache r (some pad), (cache r).isSome))
  else PMF.pure ([], (cache, false))

private noncomputable def multiPadIdealOracle (b n : ℕ)
    (req : Unit × List Bool) : StateT Unit PMF (List Bool) :=
  fun _ =>
    if ((undelimit req.2).length == n) && ((dropDelimited req.2).length == n) then
      (PMF.uniformOfFintype (BitString b)).bind fun r =>
        (BitString.uniformList n).map fun c => (List.ofFn r ++ c, ())
    else PMF.pure ([], ())

private theorem eval_cpaGame_multiPadCipher_eq_lazy (b n : ℕ) (bit : Bool)
    (A : OracleDistinguisher) :
    ProbComp.eval ((multiPadCipher b).cpaGame A bit n) =
      (ProbOracleComp.runWith (OracleComp.withBadFlag (multiPadLazyStep b n bit))
        (A n []) (fun _ => none, false)).map Prod.fst := by
  let dist : (r : BitString b) → PMF (BitString n) := fun _ => PMF.uniformOfFintype (BitString n)
  let unflagged : (Unit × List Bool) → StateT (MultiPadCache b n) PMF (List Bool) :=
    fun req cache => (multiPadLazyStep b n bit req cache).map (Prod.map id Prod.fst)
  let tableStep : (Unit × List Bool) → (BitString b → BitString n) → PMF (List Bool) :=
    fun req table =>
      if ((undelimit req.2).length == n) && ((dropDelimited req.2).length == n) then
        (PMF.uniformOfFintype (BitString b)).map fun r =>
          List.ofFn r ++ List.zipWith xor (List.ofFn (table r))
            (if bit then dropDelimited req.2 else undelimit req.2)
      else PMF.pure []
  have hdrop := congrArg (PMF.map Prod.fst)
    (ProbOracleComp.runWith_withBadFlag_map_fst (multiPadLazyStep b n bit) unflagged
      (fun _ _ => rfl) (A n []) (fun _ => none) false)
  have hsim := congrArg (PMF.map Prod.fst)
    (ProbOracleComp.runWith_simulation unflagged
      (fun req table => (tableStep req table).map (·, table)) (RandomOracle.complete dist)
      (fun req cache => by
        dsimp only [unflagged, tableStep, multiPadLazyStep]
        by_cases hv : ((undelimit req.2).length == n && (dropDelimited req.2).length == n) = true
        · simp only [hv, ↓reduceIte, PMF.bind_bind, PMF.map, Function.comp_def]
          rw [PMF.bind_comm (RandomOracle.complete dist cache)]
          refine congrArg (PMF.bind _) (funext fun r => ?_)
          have hm := congrArg (PMF.map fun p : BitString n × (BitString b → BitString n) =>
              (List.ofFn r ++ List.zipWith xor (List.ofFn p.1)
                (if bit then dropDelimited req.2 else undelimit req.2), p.2))
            (RandomOracle.answer_complete dist cache r)
          cases hcr : cache r <;>
            simpa [RandomOracle.answer, hcr, dist, PMF.monad_bind_eq_bind, PMF.map_bind,
              PMF.bind_map, PMF.map, Function.comp_def] using hm
        · simp [hv, PMF.map, Function.comp_def]) (A n []) (fun _ => none))
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, RandomOracle.complete_empty,
    ProbOracleComp.runWith_readOnly] at hsim
  simp only [PMF.map, Function.comp_def, PMF.bind_const, PMF.bind_pure] at hsim
  simp only [SymmetricCipher.cpaGame, symmetricCPAGameOn, multiPadCipher,
    BitString.eval_sampleList, ProbComp.eval_bind, PMF.map_comp, Function.comp_def,
    Prod.map_fst, id_eq] at hdrop ⊢
  rw [hdrop, PMF.map, Function.comp_def, hsim, ← uniformList_map_selectPadTable b n, PMF.bind_map]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun k hk => ?_
  rw [ProbOracleComp.eval_run_eq_evalWith]
  refine congrArg (fun h => OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle h)
    (A n [])) (funext fun req => ?_)
  dsimp only [tableStep, symmetricCPAReplyOn]
  by_cases hv : ((undelimit req.2).length == n && (dropDelimited req.2).length == n) = true
  · simp only [hv, ↓reduceIte, ProbComp.eval_bind, BitString.eval_sampleList, ProbComp.eval_pure,
      BitString.uniformList, PMF.bind_map, Function.comp_def]
    refine Probability.PMF.map_congr_on_support _ _ _ fun r _ => ?_
    simp [selectPadTable, BitString.ofFn_ofList
      (length_selectPad b List.length_ofFn (BitString.length_of_mem_support_uniformList hk))]
  · simp [hv]

private theorem runWith_multiPadFreshStep_eq_ideal (b n : ℕ) (bit : Bool)
    (A : OracleDistinguisher) :
    (ProbOracleComp.runWith (OracleComp.withBadFlag (multiPadFreshStep b n bit))
      (A n []) (fun _ => none, false)).map Prod.fst =
      (ProbOracleComp.runWith (multiPadIdealOracle b n) (A n []) ()).map Prod.fst := by
  have hsim := ProbOracleComp.runWith_map_state
    (OracleComp.withBadFlag (multiPadFreshStep b n bit))
    (multiPadIdealOracle b n) (fun _ => ())
    (fun req ⟨cache, flg⟩ => by
      dsimp only [OracleComp.withBadFlag, multiPadFreshStep, multiPadIdealOracle]
      by_cases hv : ((undelimit req.2).length == n && (dropDelimited req.2).length == n) = true
      · simp only [hv, ↓reduceIte, PMF.map_bind, PMF.map_comp, Function.comp_def]
        obtain ⟨hm0, hm1⟩ := by simpa only [Bool.and_eq_true, beq_iff_eq] using hv
        have hmLen : (if bit then dropDelimited req.2 else undelimit req.2).length = n := by
          cases bit <;> assumption
        refine congrArg (PMF.bind _) (funext fun r => ?_)
        have hxor := congrArg (PMF.map fun c => (List.ofFn r ++ c, ()))
          (BitString.uniformList_map_zipWith_xor
            (if bit then dropDelimited req.2 else undelimit req.2))
        rw [hmLen] at hxor
        simpa only [BitString.uniformList, PMF.map_comp, Function.comp_def, Prod.map_apply,
          id_eq] using hxor
      · simp [hv]) (A n []) (fun _ => none, false)
  simpa only [PMF.map_comp, Function.comp_def, Prod.map_fst, id_eq] using
    congrArg (PMF.map Prod.fst) hsim

private theorem step_bad_multiPadFreshStep_le (b n : ℕ) (bit : Bool)
    (req : Unit × List Bool) (cache : MultiPadCache b n) :
    (OracleComp.withBadFlag (multiPadFreshStep b n bit) req (cache, false)).toOuterMeasure
        {x | OracleComp.FlagBad x.2} ≤
      ((Finset.univ.filter fun r : BitString b => (cache r).isSome).card : ENNReal) *
        ((2 : ENNReal) ^ b)⁻¹ := by
  dsimp only [OracleComp.withBadFlag, multiPadFreshStep]
  by_cases hv : ((undelimit req.2).length == n && (dropDelimited req.2).length == n) = true
  · simp only [hv, ↓reduceIte, PMF.map_bind, PMF.map_comp, Function.comp_def, Prod.map_apply,
      id_eq, Bool.false_or]
    refine (Probability.PMF.toOuterMeasure_bind_failure_le
      (PMF.uniformOfFintype (BitString b)) _ {r | (cache r).isSome = false}
      {x : List Bool × (MultiPadCache b n × Bool) | OracleComp.FlagBad x.2} 0
      fun r _ hr => nonpos_iff_eq_zero.mpr <| (PMF.toOuterMeasure_apply_eq_zero_iff _ _).mpr <|
        Set.disjoint_left.mpr fun x hx hbad => by
          rcases (PMF.mem_support_map_iff _ _ _).mp hx with ⟨_, -, rfl⟩
          exact Bool.false_ne_true (hr.symm.trans hbad)).trans ?_
    rw [show {r : BitString b | (cache r).isSome = false}ᶜ =
        {r : BitString b | (cache r).isSome = true} from
          Set.ext fun r => by cases h : cache r <;> simp [h],
      add_zero, Probability.PMF.toOuterMeasure_uniformOfFintype]
    simp
  · simp [hv, OracleComp.FlagBad]

private theorem multiPadCipher_cpa_withinQueries (b : ℕ) :
    Game.IndistinguishableWithin
      (fun B n => ProbComp.eval ((multiPadCipher b).cpaGame B false n))
      (fun B n => ProbComp.eval ((multiPadCipher b).cpaGame B true n))
      Game.WithinQueries (fun _ q => 2 * ((q.choose 2 : ℝ≥0) / (2 : ℝ≥0) ^ b)) := by
  intro n q A hq
  have hhop (bit : Bool) :
      (Game.advantage (ProbComp.eval ((multiPadCipher b).cpaGame A bit n))
        ((ProbOracleComp.runWith (multiPadIdealOracle b n) (A n []) ()).map Prod.fst) : ℝ) ≤
        ((q.choose 2 : ℝ≥0) / (2 : ℝ≥0) ^ b : ℝ≥0) := by
    rw [eval_cpaGame_multiPadCipher_eq_lazy b n bit A,
      ← runWith_multiPadFreshStep_eq_ideal b n bit A]
    have hiub : ProbOracleComp.IdenticalUntilBad
        (OracleComp.withBadFlag (multiPadFreshStep b n bit))
        (OracleComp.withBadFlag (multiPadLazyStep b n bit)) OracleComp.FlagBad :=
      ProbOracleComp.identicalUntilBad_withBadFlag _ _ fun req cache _ _ => by
        dsimp only [multiPadFreshStep, multiPadLazyStep]
        by_cases hv : ((undelimit req.2).length == n && (dropDelimited req.2).length == n) = true
        · simp only [hv, ↓reduceIte, PMF.bind_apply]
          exact tsum_congr fun r => congrArg (_ * ·) (by cases cache r <;> simp)
        · simp [hv]
    have hadv := hiub.advantage_le (A n []) (fun _ => none, false) (fun x => PMF.pure x.1)
    have hbad := ProbOracleComp.toOuterMeasure_bad_choose_two_le
      (handler := OracleComp.withBadFlag (multiPadFreshStep b n bit)) (bad := OracleComp.FlagBad)
      (size := fun st : MultiPadCache b n × Bool =>
        (Finset.univ.filter fun r : BitString b => (st.1 r).isSome).card)
      (δ := ((2 : ENNReal) ^ b)⁻¹)
      (fun req ⟨cache, flg⟩ hgood => by
        obtain rfl : flg = false := Bool.eq_false_iff.mpr hgood
        exact step_bad_multiPadFreshStep_le b n bit req cache)
      (fun req ⟨cache, _⟩ _ x hx _ => by
        dsimp only [OracleComp.withBadFlag, multiPadFreshStep] at hx
        by_cases hv : ((undelimit req.2).length == n && (dropDelimited req.2).length == n) = true
        · simp only [hv, ↓reduceIte, PMF.map_bind, PMF.map_comp, Function.comp_def, Prod.map_apply,
            id_eq, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hx
          obtain ⟨r, -, _, -, rfl⟩ := hx
          refine (Finset.card_le_card (t := insert r
            (Finset.univ.filter fun u : BitString b => (cache u).isSome)) fun u hu => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert] at hu ⊢
              by_cases hur : u = r
              · exact Or.inl hur
              · exact Or.inr (by simpa [Function.update_of_ne hur] using hu)).trans
            (Finset.card_insert_le _ _)
        · simp only [hv, Bool.false_eq_true, ↓reduceIte, PMF.pure_map,
            PMF.mem_support_pure_iff] at hx
          subst hx; exact Nat.le_succ _)
      hq (s := (fun _ => none, false)) (by simp [OracleComp.FlagBad])
    simp only [Option.isSome_none, Bool.false_eq_true, Finset.filter_false, Finset.card_empty,
      mul_zero, zero_add] at hbad
    rw [Game.advantage_comm, PMF.map, PMF.map]
    refine hadv.trans ((ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (ENNReal.inv_ne_top.mpr (by positivity))) hbad).trans_eq (by simp [div_eq_mul_inv]))
  exact NNReal.coe_le_coe.mp <| (NNReal.coe_le_coe.mpr (Game.advantage_triangle
    (ProbComp.eval ((multiPadCipher b).cpaGame A false n))
    ((ProbOracleComp.runWith (multiPadIdealOracle b n) (A n []) ()).map Prod.fst)
    (ProbComp.eval ((multiPadCipher b).cpaGame A true n)))).trans <| by
    have h0 := hhop false; have h1 := hhop true; rw [Game.advantage_comm] at h1
    push_cast at h0 h1 ⊢; linarith

-- Positive non-vacuity witness for `repeatCiphertextGame_withinQueries_of_cpa`:
-- with zero assumed CPA hypotheses, the long-key `multiPadCipher 4` (`16` independent `n`-bit
-- pads, key length `16 * n`) satisfies `Game.WithinQueries` CPA security with bound
-- `2 * (q.choose 2 / 16)`, yielding concrete `repeatCiphertextGame` collision security that
-- evaluates to `0` at `q = 1` (even at `n = 0`), `1 / 4 < 1` at `n = 1, q = 2`, and `1` at
-- `n = 0, q = 2`.
example :
    let bound : ℕ → ℕ → ℝ≥0 := fun n q =>
      if q ≤ 1 then 0 else if 1 ≤ n then 2 * (2 * ((q.choose 2 : ℝ≥0) / (2 : ℝ≥0) ^ 4)) else 1
    Game.SuccWithin ((multiPadCipher 4).repeatCiphertextGame (α := Unit))
        Game.WithinQueries bound ∧
      bound 0 1 = 0 ∧ bound 1 2 < 1 ∧ bound 0 2 = 1 :=
  ⟨repeatCiphertextGame_withinQueries_of_cpa (multiPadCipher 4)
      (multiPadCipher_cpa_withinQueries 4),
    by norm_num, by norm_num, by norm_num⟩

-- Negative and boundary witnesses for the `q ≤ 1` regime and Shannon key-length barrier:
-- (1) at `q = 1, n = 0`, even deterministic `expandingOtpCipher` has `repeatCiphertextGame`
-- success probability `0`; (2) `expandingOtpCipher` (`keyLen n = n ≤ n`) hits
-- `cpa_withinQueries_shortKey_collapse`, refuting any `≤ 1 / 8` `2`-query `Game.WithinQueries`
-- CPA bound; and (3) `exists_keyLen_cpa_withinQueries_collapse` applies unconditionally even to
-- long-key `multiPadCipher 4` once `q` exceeds its polynomial key-length barrier
-- `K n + 3 ≤ n * q`.
example :
    Game.succProbability
        (expandingOtpCipher.repeatCiphertextGame (fun n _ => do
          let _ ← ProbOracleComp.query ((), List.replicate n false)
          pure ()) 0) = 0 ∧
      ¬ Game.IndistinguishableWithin
          (fun B n => ProbComp.eval (expandingOtpCipher.cpaGame B false n))
          (fun B n => ProbComp.eval (expandingOtpCipher.cpaGame B true n))
          Game.WithinQueries (fun _ q => if q ≤ 2 then (1 / 8 : ℝ≥0) else 1) ∧
      ∃ K : ℕ → ℕ, PolynomiallyBounded K ∧
        ∀ {n q : ℕ}, K n + 3 ≤ n * q →
          (3 : ℝ≥0) / 2 ≤ 2 * (2 * ((q.choose 2 : ℝ≥0) / (2 : ℝ≥0) ^ 4)) := by
  refine ⟨?_, ?_, ?_⟩
  · exact succProbability_repeatCiphertextGame_eq_zero_of_le_one expandingOtpCipher _
      ((ProbOracleComp.IsQueryBounded.query _).bind fun _ => .pure _ 0) le_rfl
  · intro hcpa
    have hkey : ∀ k ∈ (ProbComp.eval (expandingOtpCipher.keyGen 1)).support, k.length = 1 :=
      fun k hk => BitString.length_of_mem_support_uniformList (BitString.eval_sampleList 1 ▸ hk)
    have hcol := (cpa_withinQueries_shortKey_collapse expandingOtpCipher 1 hcpa
      (n := 1) (q := 2) hkey le_rfl le_rfl).2.1 le_rfl
    exact absurd (NNReal.coe_le_coe.mpr hcol) (by norm_num)
  · obtain ⟨K, hpoly, hcol⟩ := exists_keyLen_cpa_withinQueries_collapse (multiPadCipher 4)
      (multiPadCipher_cpa_withinQueries 4)
    exact ⟨K, hpoly, fun hq => (hcol hq).2⟩

/-- Concrete 2-query `Game.WithinQueries` refutations for both `repeatCiphertextGame` and
`cpaGame` on `expandingOtpCipher`. -/
private theorem expandingOtp_repeat_and_cpa_withinQueries_refutations :
    Game.succProbability (expandingOtpCipher.repeatCiphertextGame twoZeroRepeatAdversary 1) = 1 ∧
      IsOraclePPT (encFinEnum Unit) twoZeroRepeatAdversary ∧
      Game.WithinQueries 1 2 twoZeroRepeatAdversary ∧
      Game.WithinQueries 1 2
        (repeatToCPAAdversary (fun n => n + 1) twoZeroRepeatAdversary) ∧
      ¬ Game.SuccWithin (expandingOtpCipher.repeatCiphertextGame (α := Unit)) Game.WithinQueries
        (fun _ _ => (1 / 2 : ℝ≥0)) ∧
      ¬ Game.IndistinguishableWithin
        (fun B n => ProbComp.eval (expandingOtpCipher.cpaGame B false n))
        (fun B n => ProbComp.eval (expandingOtpCipher.cpaGame B true n))
        Game.WithinQueries (fun _ _ => (1 / 4 : ℝ≥0)) := by
  have hdet : ∀ k ∈ (ProbComp.eval (expandingOtpCipher.keyGen 1)).support,
      ∃ c, ProbComp.eval (expandingOtpCipher.encrypt 1 k (List.replicate 1 false)) =
        PMF.pure c :=
    fun k _ => ⟨_, ProbComp.eval_pure _⟩
  have hqRep : Game.WithinQueries 1 2 twoZeroRepeatAdversary :=
    isQueryBounded_twoZeroRepeatAdversary 1 []
  have hqCPA : Game.WithinQueries 1 2
      (repeatToCPAAdversary (fun n => n + 1) twoZeroRepeatAdversary) :=
    isQueryBounded_repeatToCPAAdversary (fun n => n + 1) [] hqRep
  have hcpaLB := le_advantage_cpaGame_repeatToCPAAdversary_twoZeroRepeat
    expandingOtpCipher (fun n => n + 1) (n := 1) le_rfl
    (fun k hk m hm ct hct =>
      (expandingOtpCipher_ciphertextLength 1 k hk m hm ct hct).le)
    hdet
  refine ⟨?_, isOraclePPT_twoZeroRepeatAdversary, hqRep, hqCPA, ?_, ?_⟩
  · exact succProbability_repeatCiphertextGame_twoZeroRepeatAdversary
      expandingOtpCipher 1 hdet
  · exact Game.SuccWithin.not_of_lt 1 2 twoZeroRepeatAdversary hqRep (by
      rw [succProbability_repeatCiphertextGame_twoZeroRepeatAdversary expandingOtpCipher 1 hdet]
      norm_num)
  · exact Game.IndistinguishableWithin.not_of_lt 1 2
      (repeatToCPAAdversary (fun n => n + 1) twoZeroRepeatAdversary) hqCPA
      (lt_of_lt_of_le (by norm_num) hcpaLB)

end RepeatingCiphertextsConcreteTests

section RouletteConcreteTests

private noncomputable def constIdealEncrypt (_n : ℕ) (_k : List Bool) (_r : Fin 37) :
    ProbComp (List Bool) :=
  BitString.sampleList 1

/-- Concrete roulette winning probability bound `74 / 256 + 18 / 37 < 1` at `width = 8`, `n = 1`
for spin-independent `constIdealEncrypt` against any adversary `A`. -/
private theorem constIdeal_rouletteDEM_bound (A : ℕ → List Bool → ProbComp RouletteBet) :
    Game.succProbability (ProbComp.eval (rouletteDEMExperiment id constIdealEncrypt A 1)) ≤
        (74 : ℝ≥0) / 2 ^ 8 + (18 / 37 : ℝ≥0) ∧
      ((74 : ℝ≥0) / 2 ^ 8 + (18 / 37 : ℝ≥0)) < 1 := by
  have heval : ProbComp.eval (demKeyGame id constIdealEncrypt
      (rouletteToDEMAdversary (fun _ => 8) A) false 1) =
      ProbComp.eval (demKeyGame id constIdealEncrypt
        (rouletteToDEMAdversary (fun _ => 8) A) true 1) := by
    simp only [demKeyGame, demKeyGameOn, constIdealEncrypt, ProbComp.eval_bind]
  have hadv0 : Experiment.advantage
      (demKeyGame id constIdealEncrypt (rouletteToDEMAdversary (fun _ => 8) A) false 1)
      (demKeyGame id constIdealEncrypt (rouletteToDEMAdversary (fun _ => 8) A) true 1) = 0 := by
    rw [Experiment.advantage, heval, Game.advantage_self]
  have hroul := rouletteDEMAdvantage_le_demKeyGame_add (fun _ => 8) id constIdealEncrypt A 1
  rw [hadv0, zero_add] at hroul
  have hsucc := succProbability_rouletteDEMExperiment_le id constIdealEncrypt A 1
  exact ⟨hsucc.trans (add_le_add hroul le_rfl), by norm_num⟩

private noncomputable def spinUnaryEncrypt (_n : ℕ) (_k : List Bool) (r : Fin 37) :
    ProbComp (List Bool) :=
  pure (List.replicate r.val true)

private def spinUnaryDecoder (_n : ℕ) (ct : List Bool) : Fin 37 :=
  ⟨ct.length % 37, Nat.mod_lt _ (by decide)⟩

private theorem isPPT_spinUnaryAdversary :
    Probability.IsPPT (encFinite RouletteBet) (spinBetAdversary spinUnaryDecoder) := by
  refine isPPT_spinBetAdversary (encIndex := encFinite (Fin 37)) ?_
  have hlen : ComputableInPolyTime (fun p : ℕ × List Bool => p.2.length)
      (encProd encUnary encBits) encUnary :=
    ComputableInPolyTime.length_bits_comp (ComputableInPolyTime.snd encUnary encBits)
  exact (ComputableInPolyTime.unary_finMod (by decide : 0 < 37) (encFinite (Fin 37))).comp hlen

private theorem spinUnary_attack_and_refutation :
    Game.succProbability (ProbComp.eval (rouletteDEMExperiment
        id spinUnaryEncrypt (spinBetAdversary spinUnaryDecoder) 1)) = 36 / 37 ∧
      rouletteDEMAdvantage id spinUnaryEncrypt (spinBetAdversary spinUnaryDecoder) 1 = 18 / 37 ∧
      AdversaryOf.IsPPT (encFinite (Fin 37))
        (rouletteToDEMAdversary (fun _ => 8) (spinBetAdversary spinUnaryDecoder)) ∧
      ¬ Game.IndistinguishableWithin
        (fun B m => ProbComp.eval (demKeyGame id spinUnaryEncrypt B false m))
        (fun B m => ProbComp.eval (demKeyGame id spinUnaryEncrypt B true m))
        (fun m (_ : Unit) B => m = 1 ∧
          B = rouletteToDEMAdversary (fun _ => 8) (spinBetAdversary spinUnaryDecoder))
        (fun _ _ => (1 / 6 : ℝ≥0)) := by
  have hspin : ∀ k ∈ (ProbComp.eval (BitString.sampleList 1)).support,
      ∀ r : Fin 37, ∀ ct ∈ (ProbComp.eval (spinUnaryEncrypt 1 k r)).support,
        spinUnaryDecoder 1 ct = r := by
    intro k _ r ct hct
    simp only [spinUnaryEncrypt, ProbComp.eval_pure, PMF.support_pure,
      Set.mem_singleton_iff] at hct
    subst hct
    ext
    simp [spinUnaryDecoder, Nat.mod_eq_of_lt r.isLt]
  have hdemLB := le_advantage_demKeyGame_add_spinBetAdversary
    (fun _ => 8) id spinUnaryEncrypt spinUnaryDecoder hspin
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact succProbability_rouletteDEMExperiment_spinBetAdversary
      id spinUnaryEncrypt spinUnaryDecoder hspin
  · exact rouletteDEMAdvantage_spinBetAdversary
      id spinUnaryEncrypt spinUnaryDecoder hspin
  · exact isPPT_rouletteToDEMAdversary (ComputableInPolyTime.const 8) isPPT_spinUnaryAdversary
  · refine Game.IndistinguishableWithin.not_of_lt 1 () _ ⟨rfl, rfl⟩ ?_
    apply NNReal.coe_lt_coe.mp
    have hcoe := NNReal.coe_le_coe.mpr hdemLB
    push_cast at hcoe ⊢
    linarith

end RouletteConcreteTests

end CslibFrontierTests.Crypto.ConcreteMsgRecParityRepeatRoulette

end ConcreteMsgRecParityRepeatRouletteSection
