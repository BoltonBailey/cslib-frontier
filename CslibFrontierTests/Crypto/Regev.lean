/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module

import CslibFrontier.Crypto.Computational.GPVIBE.Concrete
import CslibFrontier.Crypto.Computational.Homomorphic.GSW.Parameters
import CslibFrontier.Crypto.Computational.LWE.DualRegev.Concrete
import CslibFrontier.Crypto.Computational.LWE.Regev.RoundedGaussian
import CslibFrontier.Crypto.Computational.LWE.Trapdoor.SamplePre
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.QueryCount
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.Uniform
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases
import Mathlib.Analysis.Real.Pi.Bounds

/-!
Regression clients for Regev and dual-Regev encryption: concrete encryptions and decryptions with
nonzero errors, a gadget preimage sampler satisfying the trapdoor interface, and the growing
GSW parameter family, which satisfies every correctness and security premise apart from its
decision-LWE assumption.
-/

-- This regression module checks ordinary imports and exports no test fixtures.
set_option linter.privateModule false

namespace CslibFrontierTests.Regev

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.Regev Turing.MultiTapeTM
open scoped Matrix Encryption

/-! ### Regev -/

private def toyB : Matrix (Fin 2) (Fin 1) (ZMod (2 ^ 4)) := !![3; 7]
private def toySecret : Fin 1 → ZMod (2 ^ 4) := ![5]
private def toyError : Fin 2 → ℤ := ![1, -1]

-- Both bits round-trip with nonzero errors of both signs, and the coins select the noise.
example : decrypt toySecret
      (encryptWithCoins (LWE.publicMatrixInt toyB toySecret toyError) false ![true, false])
      = false ∧
    decrypt toySecret
      (encryptWithCoins (LWE.publicMatrixInt toyB toySecret toyError) true ![true, true])
      = true ∧
    noise ![true, false] toyError = 1 := by
  decide +kernel

-- The generic correctness theorem covers this instance: `4 * (2 * 1) < 2 ^ 4`.
example (μ : Bool) (x : Fin 2 → Bool) :
    decrypt toySecret (encryptWithCoins (LWE.publicMatrixInt toyB toySecret toyError) μ x)
      = μ :=
  decrypt_encryptWithCoins toyB toySecret toyError μ x (by norm_num) (bound := 1)
    (by decide) (by norm_num)

-- Without a noise margin, decryption can fail: errors of `±4` cross the quarter boundary.
example : decrypt toySecret
    (encryptWithCoins (LWE.publicMatrixInt toyB toySecret ![4, 0]) false ![true, false])
      = true := by
  decide +kernel

-- The parameter family's fresh-noise margin gives zero-error correctness for every generated key.
example (security : ℕ) (μ : Bool)
    {keys : PublicKey (Homomorphic.GSW.Parameters.dimension security)
        (Homomorphic.GSW.Parameters.samples security) (Homomorphic.GSW.Parameters.width security) ×
      (Fin (Homomorphic.GSW.Parameters.dimension security) →
        ZMod (2 ^ Homomorphic.GSW.Parameters.width security))}
    (hkeys : keys ∈ (ProbComp.eval (LWE.keyGen
      (Homomorphic.GSW.Parameters.dimension security) (Homomorphic.GSW.Parameters.samples security)
      (Homomorphic.GSW.Parameters.width security)
      (Homomorphic.GSW.Parameters.noise security))).support)
    {c : Ciphertext (Homomorphic.GSW.Parameters.dimension security)
      (Homomorphic.GSW.Parameters.width security)}
    (hc : c ∈ (ProbComp.eval (encrypt keys.1 μ)).support) : decrypt keys.2 c = μ := by
  have hmargin := Homomorphic.GSW.Parameters.fresh_margin security
  rw [Nat.mul_assoc] at hmargin
  exact keyGen_encrypt_correct (Homomorphic.GSW.Parameters.width_pos security) hmargin hkeys μ hc

-- An adaptive two-query adversary: the second query depends on the first ciphertext.
private noncomputable def adaptiveAdversary :
    LoRAdversary 1 2 4 (List (Ciphertext 1 4)) where
  start _ := PMF.pure []
  query transcript := PMF.pure (⟨false, (transcript.headD 0) 0 == 0⟩, transcript)
  receive transcript c := c :: transcript
  guess transcript := PMF.pure ((transcript.headD 0) 0 == 0)

-- The two-query bound applies to this adaptive adversary (numerically trivial at these sizes).
example : (Game.advantage
      (lorGame (PMF.uniformOfFintype (PublicKey 1 2 4)) 2 adaptiveAdversary false)
      (lorGame (PMF.uniformOfFintype (PublicKey 1 2 4)) 2 adaptiveAdversary true) : ℝ) ≤
    2 * Real.sqrt ((2 : ℝ) ^ ((1 + 1) * 4) / (2 : ℝ) ^ 2) := by
  exact_mod_cast lorGame_uniform_advantage_le 2 adaptiveAdversary

-- The reduction covers this adversary under the generated-key law with the actual noise law.
example : (Game.advantage
      (lorGame (LWE.publicMatrixLaw 1 2 (LWE.noiseLaw 4 1)) 2 adaptiveAdversary false)
      (lorGame (LWE.publicMatrixLaw 1 2 (LWE.noiseLaw 4 1)) 2 adaptiveAdversary
        true) : ℝ) ≤
    Game.advantage
        ((LWE.publicMatrixLaw 1 2 (LWE.noiseLaw 4 1)).bind
          (lorDistinguisher 2 adaptiveAdversary false))
        ((PMF.uniformOfFintype (PublicKey 1 2 4)).bind (lorDistinguisher 2 adaptiveAdversary false))
      + Game.advantage
        ((LWE.publicMatrixLaw 1 2 (LWE.noiseLaw 4 1)).bind
          (lorDistinguisher 2 adaptiveAdversary true))
        ((PMF.uniformOfFintype (PublicKey 1 2 4)).bind (lorDistinguisher 2 adaptiveAdversary true))
      + 2 * Real.sqrt ((2 : ℝ) ^ ((1 + 1) * 4) / (2 : ℝ) ^ 2) := by
  exact_mod_cast lorGame_advantage_le (LWE.noiseLaw 4 1) 2 adaptiveAdversary

-- A uniform PPT adversary choosing its messages from the public key and keeping it as state.
private def keyAdversary : Encryption.Adversary where
  choose _ pk := pure { msg₀ := pk.headD false, msg₁ := !pk.headD false, state := pk }
  guess _ state ciphertext := pure (state.headD false ^^ ciphertext.headD false)

private theorem keyAdversary_isPPT : keyAdversary.IsPPT := by
  constructor <;> simp only [keyAdversary] <;> ppt

-- The honest encryption and decryption programs are strict PPT / polynomial-time for the
-- growing parameter family, and decrypt every generated key and ciphertext with zero error.
example : IsPPTOn (encProd encUnary (encProd encBits encBool)) encBits
    (fun p => encryptSerialized (Homomorphic.GSW.Parameters.dimension p.1)
      (Homomorphic.GSW.Parameters.samples p.1) (Homomorphic.GSW.Parameters.width p.1)
      p.2.1 p.2.2) :=
  isPPTOn_encryptSerialized (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)

example : ComputableInPolyTime
    (fun p : ℕ × List Bool × List Bool =>
      decryptSerialized (Homomorphic.GSW.Parameters.dimension p.1)
        (Homomorphic.GSW.Parameters.width p.1) p.2.1 p.2.2)
    (encProd encUnary (encProd encBits encBits)) encBool :=
  computableInPolyTime_decryptSerialized (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)

-- Both bits round-trip on raw serialized keys and noisy ciphertexts via `decryptSerialized`.
example :
    decryptSerialized 1 4 (LWE.serializeSecret toySecret)
      (encryptWithCoinsSerialized 1 2 4
        (LWE.serializePublicMatrix (LWE.publicMatrixInt toyB toySecret toyError))
        false [true, false]) = false ∧
    decryptSerialized 1 4 (LWE.serializeSecret toySecret)
      (encryptWithCoinsSerialized 1 2 4
        (LWE.serializePublicMatrix (LWE.publicMatrixInt toyB toySecret toyError))
        true [true, true]) = true ∧
    decodeCiphertext 1 4
      (serializeCiphertext
        (encryptWithCoins (LWE.publicMatrixInt toyB toySecret toyError) true ![true, true])) =
      encryptWithCoins (LWE.publicMatrixInt toyB toySecret toyError) true ![true, true] := by
  decide +kernel

example (security : ℕ) (μ : Bool) {keys : List Bool × List Bool}
    (hkeys : keys ∈ (ProbComp.eval (LWE.keyGenSerialized
      (Homomorphic.GSW.Parameters.dimension security) (Homomorphic.GSW.Parameters.samples security)
      (Homomorphic.GSW.Parameters.width security)
      (Homomorphic.GSW.Parameters.noise security))).support)
    {ciphertext : List Bool}
    (hc : ciphertext ∈ (ProbComp.eval (encryptSerialized
      (Homomorphic.GSW.Parameters.dimension security) (Homomorphic.GSW.Parameters.samples security)
      (Homomorphic.GSW.Parameters.width security) keys.1 μ)).support) :
    decryptSerialized (Homomorphic.GSW.Parameters.dimension security)
      (Homomorphic.GSW.Parameters.width security) keys.2 ciphertext = μ := by
  have hmargin := Homomorphic.GSW.Parameters.fresh_margin security
  rw [Nat.mul_assoc] at hmargin
  exact keyGenSerialized_encryptSerialized_correct
    (Homomorphic.GSW.Parameters.width_pos security) hmargin hkeys μ hc

-- The asymptotic theorem applies to an actual family; only decision LWE remains assumed.
example (hLWE : DecisionLWE Homomorphic.GSW.Parameters.dimension
      Homomorphic.GSW.Parameters.samples Homomorphic.GSW.Parameters.width
      (fun k => LWE.noiseLaw (Homomorphic.GSW.Parameters.width k)
        (Homomorphic.GSW.Parameters.noise k))) :
    Negligible (fun k => Encryption.advantage
      (Encryption.game
        (fun k => LWE.keyGenSerialized (Homomorphic.GSW.Parameters.dimension k)
          (Homomorphic.GSW.Parameters.samples k) (Homomorphic.GSW.Parameters.width k)
          (Homomorphic.GSW.Parameters.noise k))
        (fun k => encryptSerialized (Homomorphic.GSW.Parameters.dimension k)
          (Homomorphic.GSW.Parameters.samples k) (Homomorphic.GSW.Parameters.width k))
        keyAdversary) k) :=
  indCPA_of_decisionLWE Homomorphic.GSW.Parameters.computableInPolyTime_dimension
    Homomorphic.GSW.Parameters.computableInPolyTime_samples
    Homomorphic.GSW.Parameters.computableInPolyTime_width
    (Filter.Eventually.of_forall Homomorphic.GSW.Parameters.entropy_margin) hLWE
    keyAdversary keyAdversary_isPPT

-- Non-vacuity witness for `decryptionError`: at `w = 4`, a constant quarter-modulus error `4`
-- fails whenever the single binary coin is `true` (probability exactly `1 / 2`).
private theorem witness_decryptionError_half :
    decryptionError 1 1 4 (PMF.pure 4) false = 1 / 2 := by
  rw [decryptionError_eq_apply_not, Bool.not_false]
  have hlaw : decryptLaw 1 1 4 (PMF.pure 4) false =
      (PMF.uniformOfFintype (Fin 1 → Bool)).map (fun x => x 0) := by
    simp only [decryptLaw, keyPairLaw, eval_encrypt, PMF.monad_bind_eq_bind,
      PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind, PMF.bind_map, Function.comp_def]
    have hpi : PMF.pi (fun _ : Fin 1 => PMF.pure (4 : ZMod (2 ^ 4))) =
        PMF.pure (fun _ : Fin 1 => (4 : ZMod (2 ^ 4))) := by
      ext e
      simp only [PMF.pi_apply, PMF.pure_apply, Fin.prod_univ_one]
      by_cases h : e = fun _ => 4
      · subst h
        simp
      · have h0 : e 0 ≠ 4 := fun h0 => h <| funext fun i => by
          rw [Fin.eq_zero i]
          exact h0
        simp [h, h0]
    rw [hpi]
    simp only [PMF.pure_bind]
    have hdec (s : Fin 1 → ZMod (2 ^ 4)) (B : Matrix (Fin 1) (Fin 1) (ZMod (2 ^ 4)))
        (x : Fin 1 → Bool) :
        decrypt s (encryptWithCoins (LWE.publicMatrix B s fun _ => 4) false x) = x 0 := by
      have hres := encryptWithCoins_dotProduct_secretVector B s (fun _ => (4 : ℤ)) false x
      have hmat : LWE.publicMatrix B s (fun _ => (4 : ZMod (2 ^ 4))) =
          LWE.publicMatrixInt B s (fun _ => (4 : ℤ)) := rfl
      rw [decrypt, hmat, hres]
      have hx : x = ![x 0] := funext fun i => by
        rw [Fin.eq_zero i]
        rfl
      rw [hx]
      cases x 0 <;> decide
    simp only [hdec, PMF.bind_const, PMF.map]
    rfl
  rw [hlaw, PMF.map_apply, tsum_fintype]
  have hsum : (∑ b : Fin 1 → Bool,
      @ite ENNReal (true = b 0) (Classical.propDecidable _)
        (PMF.uniformOfFintype (Fin 1 → Bool) b) 0) = (2 : ENNReal)⁻¹ := by
    rw [Finset.sum_eq_single (![true] : Fin 1 → Bool)]
    · simp [PMF.uniformOfFintype_apply]
    · intro x _ hne
      have h0 : x 0 = false := by
        cases hx : x 0
        · rfl
        · exact False.elim <| hne <| funext fun i => by
            rw [Fin.eq_zero i]
            exact hx
      simp [h0]
    · intro h
      exact (h (Finset.mem_univ _)).elim
  rw [hsum, ENNReal.toReal_inv, ENNReal.toReal_ofNat, one_div]

-- Concrete non-trivial rounded-Gaussian decryption bound: at `w = 8, m = 1, α = 1 / 64, t = 2`,
-- `decryptionError_roundedGaussian_le` certifies failure probability strictly below `1 / 1000`.
private theorem witness_roundedGaussian_decryptionError_lt :
    decryptionError 1 1 8 (ProbabilityTheory.roundedGaussian (2 ^ 8) (1 / 64)) false ≤
      2 * Real.exp (-Real.pi * 2 ^ 2) ∧
    2 * Real.exp (-Real.pi * 2 ^ 2) < 1 / 1000 := by
  refine ⟨decryptionError_roundedGaussian_le (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) false, ?_⟩
  have hpi : (12 : ℝ) < Real.pi * 2 ^ 2 := by linarith [Real.pi_gt_three]
  have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hexp12 : (4096 : ℝ) ≤ Real.exp 12 := by
    calc (4096 : ℝ) = (2 : ℝ) ^ (12 : ℕ) := by norm_num
      _ ≤ (Real.exp 1) ^ (12 : ℕ) := pow_le_pow_left₀ (by norm_num) h2e 12
      _ = Real.exp 12 := by
          rw [← Real.exp_natCast_mul]
          norm_num
  have hlt : Real.exp (-Real.pi * 2 ^ 2) < (4096 : ℝ)⁻¹ := by
    rw [show -Real.pi * 2 ^ 2 = -(Real.pi * 2 ^ 2) by ring, Real.exp_neg]
    exact inv_strictAnti₀ (by positivity) (hexp12.trans_lt (Real.exp_lt_exp.mpr hpi))
  linarith

-- Concrete values of the Corollary 1.4 parameter schedules and fixed-`k` IND-CPA instantiation.
example :
    sampleCount 2 4 = 44 ∧
    sampleCount 2 4 * ((2 * 4 + 1) * 4) = 1584 ∧
    growingFactor 1 16 = 2 ∧
    growingFactor 2 16 = 4 := by
  decide

example (hLWE : DecisionLWE (fun n => 2 * n) (fun n => sampleCount 2 n) id
      (fun n => ProbabilityTheory.roundedGaussian (2 ^ n) (noiseRate 2 n))) :
    Negligible fun security => Game.advantage
      (Encryption.publicKeyGame
        (LWE.realEnsemble (fun n => 2 * n) (fun n => sampleCount 2 n) id
          (fun n => ProbabilityTheory.roundedGaussian (2 ^ n) (noiseRate 2 n)) security)
        (fun n => encryptSerialized (2 * n) (sampleCount 2 n) n) keyAdversary false security)
      (Encryption.publicKeyGame
        (LWE.realEnsemble (fun n => 2 * n) (fun n => sampleCount 2 n) id
          (fun n => ProbabilityTheory.roundedGaussian (2 ^ n) (noiseRate 2 n)) security)
        (fun n => encryptSerialized (2 * n) (sampleCount 2 n) n) keyAdversary true security) :=
  indCPA_publicKeyGame_roundedGaussian_fixed_of_decisionLWE 2 hLWE keyAdversary keyAdversary_isPPT

-- A stateful word-level adaptive multi-challenge adversary whose queries depend on the saved
-- state and latest ciphertext word in the reverse transcript, updating the saved state at every
-- query step.
private def wordAdaptiveAdversary : Encryption.LoRAdversary where
  start _ pk := pure pk
  query _ st transcript :=
    let b := (transcript.headD []).headD false
    pure { msg₀ := st.headD false, msg₁ := b, state := b :: st }
  guess _ st transcript :=
    pure (st.headD false ^^ (transcript.headD []).headD false)

private theorem wordAdaptiveAdversary_isPPT : wordAdaptiveAdversary.IsPPT := by
  have htr : ComputableInPolyTime
      (fun x : ℕ × List Bool × List (List Bool) => x.2.2.headD [])
      Encryption.encLoRStageInput encBits :=
    (ComputableInPolyTime.headD (encA := encBits) (encL := encList encBits) []).comp
      (by fun_prop)
  refine ⟨?_, ?_, ?_, ⟨0, 1, 0, ?_⟩, ⟨0, 4, 0, ?_⟩⟩
  · simp only [wordAdaptiveAdversary]; ppt
  · simp only [wordAdaptiveAdversary]; ppt
  · simp only [wordAdaptiveAdversary]; ppt
  · intro _ st tr choice hchoice
    simp only [wordAdaptiveAdversary, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hchoice
    subst hchoice
    simp
  · intro _ _ _ _ _
    simp [encMessagePair_apply, encProd_apply, encBool_apply]

-- Both the per-bit and hidden-bit multi-challenge Decision-LWE distinguishers are uniform strict
-- PPT for any polynomial-time query schedule, and yield asymptotic Q-query security.
example (bit : Bool) :
    IsPPT encBool (lorDistinguisherSerialized Homomorphic.GSW.Parameters.dimension
      Homomorphic.GSW.Parameters.samples Homomorphic.GSW.Parameters.width
      (fun k => k + 2) wordAdaptiveAdversary bit) :=
  isPPT_lorDistinguisherSerialized (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    wordAdaptiveAdversary_isPPT bit

example :
    IsPPT encBool (lorLweDistinguisher Homomorphic.GSW.Parameters.dimension
      Homomorphic.GSW.Parameters.samples Homomorphic.GSW.Parameters.width
      (fun k => k + 2) wordAdaptiveAdversary) :=
  isPPT_lorLweDistinguisher (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    wordAdaptiveAdversary_isPPT

example (hLWE : DecisionLWE Homomorphic.GSW.Parameters.dimension
      Homomorphic.GSW.Parameters.samples Homomorphic.GSW.Parameters.width
      (fun k => LWE.noiseLaw (Homomorphic.GSW.Parameters.width k)
        (Homomorphic.GSW.Parameters.noise k))) :
    Negligible (fun k => Game.advantage
      (ProbComp.eval (lorGameSerialized Homomorphic.GSW.Parameters.dimension
        Homomorphic.GSW.Parameters.samples Homomorphic.GSW.Parameters.width
        Homomorphic.GSW.Parameters.noise (fun k => k + 2) wordAdaptiveAdversary false k))
      (ProbComp.eval (lorGameSerialized Homomorphic.GSW.Parameters.dimension
        Homomorphic.GSW.Parameters.samples Homomorphic.GSW.Parameters.width
        Homomorphic.GSW.Parameters.noise (fun k => k + 2) wordAdaptiveAdversary true k))) :=
  lorIndCPA_of_decisionLWE Homomorphic.GSW.Parameters.computableInPolyTime_dimension
    Homomorphic.GSW.Parameters.computableInPolyTime_samples
    Homomorphic.GSW.Parameters.computableInPolyTime_width (by fun_prop)
    (Filter.Eventually.of_forall Homomorphic.GSW.Parameters.entropy_margin) hLWE
    wordAdaptiveAdversary wordAdaptiveAdversary_isPPT

/-! ### Dual Regev -/

open Cslib.Crypto.DualRegev in
private def dualA : Matrix (Fin 2) (Fin 1) (ZMod (2 ^ 4)) := !![3; 6]

open Cslib.Crypto.DualRegev in
-- Both bits round-trip with a short secret and nonzero errors.
example : DualRegev.decrypt ![1, -1]
      (DualRegev.encryptWithCoins (publicKeyOf dualA ![1, -1]) false ![5] ![1, -1] 1) = false ∧
    DualRegev.decrypt ![1, -1]
      (DualRegev.encryptWithCoins (publicKeyOf dualA ![1, -1]) true ![5] ![1, 0] (-1)) = true := by
  decide +kernel

/-- The gadget matrix `(1, 2, 4)ᵀ` with binary decomposition as its preimage sampler. -/
private def gadgetTrapdoor : DualRegev.GPVTrapdoor 1 3 3 Unit where
  trapGen := pure (!![1; 2; 4], ())
  samplePre _ u := pure fun k => ((u 0).val.testBit k.val).toNat

private theorem gadget_preimage (u : Fin 1 → ZMod (2 ^ 3)) :
    DualRegev.castVector 3 (fun k : Fin 3 => (((u 0).val.testBit k.val).toNat : ℤ)) ᵥ*
      !![1; 2; 4] = u := by
  revert u
  decide +kernel

-- The trapdoor interface is satisfiable with entry bound one (a non-uniform gadget matrix).
example : gadgetTrapdoor.SamplesShortPreimages 1 := by
  intro keys hkeys u e he
  simp only [gadgetTrapdoor, ProbComp.eval_pure,
    PMF.mem_support_pure_iff] at hkeys he
  subst hkeys he
  exact ⟨gadget_preimage u, fun k => by simpa using Bool.toNat_le _⟩

open Cslib.Crypto.DualRegev in
private def dualToyPK : DualRegev.PublicKey 1 2 4 :=
  ⟨dualA, ![3]⟩

open Cslib.Crypto.DualRegev in
private def dualToyCT : DualRegev.Ciphertext 2 4 :=
  ⟨![2, 9], 11⟩

open Cslib.Crypto.DualRegev in
-- Checked `rfl` layout equalities confirming that migrating `DualRegev.PublicKey` and
-- `DualRegev.Ciphertext` from tuple `abbrev`s to `structure`s preserves exact serialized words.
example {n m w : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))
    (u : Fin n → ZMod (2 ^ w)) :
    DualRegev.serializePublicKey ⟨A, u⟩ =
      Cslib.Matrix.toBinary
        (_root_.Matrix.of (Fin.cons (α := fun _ => Fin n → ZMod (2 ^ w)) u (fun r => A r))) :=
  rfl

open Cslib.Crypto.DualRegev in
example {m w : ℕ} (b : Fin m → ZMod (2 ^ w)) (c₀ : ZMod (2 ^ w)) :
    DualRegev.serializeCiphertext ⟨b, c₀⟩ =
      Cslib.Matrix.toBinary (_root_.Matrix.of fun _ : Fin 1 => Fin.cons c₀ b) :=
  rfl

open Cslib.Crypto.DualRegev in
-- Canonical serialization and zero-padded decoding roundtrip for public keys, secrets, and
-- ciphertexts, including empty inputs, excess trailing padding, and concrete `decryptSerialized`
-- round-trips on `false` and `true` with nonzero errors.
example :
    DualRegev.decodePublicKey 1 2 4 (DualRegev.serializePublicKey dualToyPK) = dualToyPK ∧
      (DualRegev.serializePublicKey dualToyPK).length = 12 ∧
      DualRegev.decodePublicKey 1 2 4 [] = ⟨0, 0⟩ ∧
      DualRegev.decodePublicKey 1 2 4
        (DualRegev.serializePublicKey dualToyPK ++ [true, true]) = dualToyPK ∧
      DualRegev.decodeCiphertext 2 4 (DualRegev.serializeCiphertext dualToyCT) = dualToyCT ∧
      (DualRegev.serializeCiphertext dualToyCT).length = 12 ∧
      DualRegev.decodeSecret 2 (DualRegev.serializeSecret ![1, 0]) = ![1, 0] ∧
      (DualRegev.serializeSecret ![1, 0]).length = 2 ∧
      DualRegev.decryptSerialized 2 4 (DualRegev.serializeSecret ![1, 0])
        (DualRegev.encryptWithCoinsSerialized 1 2 4
          (DualRegev.serializePublicKey (DualRegev.publicKeyOf dualA ![1, 0]))
          false ⟨[5], [1, -1], 1⟩) = false ∧
      DualRegev.decryptSerialized 2 4 (DualRegev.serializeSecret ![1, 0])
        (DualRegev.encryptWithCoinsSerialized 1 2 4
          (DualRegev.serializePublicKey (DualRegev.publicKeyOf dualA ![1, 0]))
          true ⟨[5], [1, 0], -1⟩) = true := by
  decide +kernel

-- Serialized dual-Regev key generation and encryption satisfy strict uniform PPT certificates
-- on the GSW parameter family.
example :
    IsPPTOn encUnary (encProd encBits encBits) (fun k => DualRegev.keyGenSerialized
      (Homomorphic.GSW.Parameters.dimension k) (Homomorphic.GSW.Parameters.samples k)
      (Homomorphic.GSW.Parameters.width k)) :=
  DualRegev.isPPTOn_keyGenSerialized (by fun_prop) (by fun_prop) (by fun_prop)

example :
    IsPPTOn (encProd encUnary (encProd encBits encBool)) encBits (fun p =>
      DualRegev.encryptSerialized (Homomorphic.GSW.Parameters.dimension p.1)
        (Homomorphic.GSW.Parameters.samples p.1) (Homomorphic.GSW.Parameters.width p.1)
        (Homomorphic.GSW.Parameters.noise p.1) p.2.1 p.2.2) :=
  DualRegev.isPPTOn_encryptSerialized (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    (by fun_prop) (by fun_prop)

example :
    ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool =>
        DualRegev.decryptSerialized (Homomorphic.GSW.Parameters.samples p.1)
          (Homomorphic.GSW.Parameters.width p.1) p.2.1 p.2.2)
      (encProd encUnary (encProd encBits encBits)) encBool :=
  DualRegev.computableInPolyTime_decryptSerialized (by fun_prop) (by fun_prop) (by fun_prop)
    (by fun_prop)

-- The uniform hidden-bit (m + 1)-sample Decision-LWE reduction is uniform strict PPT.
example :
    IsPPT encBool (DualRegev.lweDistinguisher Homomorphic.GSW.Parameters.dimension
      Homomorphic.GSW.Parameters.samples Homomorphic.GSW.Parameters.width keyAdversary) :=
  DualRegev.isPPT_lweDistinguisher (by fun_prop) (by fun_prop) (by fun_prop) keyAdversary_isPPT

private theorem dualRegev_entropy_margin (security : ℕ) :
    Homomorphic.GSW.Parameters.width security * Homomorphic.GSW.Parameters.dimension security +
      2 * security ≤ Homomorphic.GSW.Parameters.samples security := by
  have hm := Homomorphic.GSW.Parameters.entropy_margin security
  rw [Homomorphic.GSW.Parameters.rows] at hm
  nlinarith

example (hLWE : DecisionLWE Homomorphic.GSW.Parameters.dimension
      (fun k => Homomorphic.GSW.Parameters.samples k + 1) Homomorphic.GSW.Parameters.width
      (fun k => LWE.noiseLaw (Homomorphic.GSW.Parameters.width k)
        (Homomorphic.GSW.Parameters.noise k))) :
    Negligible (fun k => Encryption.advantage
      (Encryption.game
        (fun k => DualRegev.keyGenSerialized (Homomorphic.GSW.Parameters.dimension k)
          (Homomorphic.GSW.Parameters.samples k) (Homomorphic.GSW.Parameters.width k))
        (fun k => DualRegev.encryptSerialized (Homomorphic.GSW.Parameters.dimension k)
          (Homomorphic.GSW.Parameters.samples k) (Homomorphic.GSW.Parameters.width k)
          (Homomorphic.GSW.Parameters.noise k))
        keyAdversary) k) :=
  DualRegev.indCPA_of_decisionLWE Homomorphic.GSW.Parameters.computableInPolyTime_dimension
    Homomorphic.GSW.Parameters.computableInPolyTime_samples
    Homomorphic.GSW.Parameters.computableInPolyTime_width
    (Filter.Eventually.of_forall dualRegev_entropy_margin) hLWE
    keyAdversary keyAdversary_isPPT

section DualRegevConcrete

open scoped NNReal

-- Non-vacuous hiding-error and total concrete error bounds `< 1`.
example :
    DualRegev.hidingError 1 8 4 < 1 ∧
      DualRegev.hidingError 1 8 4 ≤ (1 : ℝ≥0) / 2 ^ 2 ∧
      DualRegev.dualRegevConcreteError 1 8 4 (1 / 8 : ℝ≥0) < 1 := by
  refine ⟨DualRegev.hidingError_lt_one (by norm_num),
    DualRegev.hidingError_le_inv_two_pow (by norm_num),
    (add_le_add le_rfl
      (DualRegev.hidingError_le_inv_two_pow (s := 2) (by norm_num))).trans_lt (by norm_num)⟩

-- Finite-control concrete IND-CPA transfers and asymptotic recovery on GSW parameters.
example {ε : ℕ → Probability.ControlTime.ControlProfile → ℝ≥0}
    (hLWE : Game.IndistinguishableWithin
      (fun D k => LWE.realGame
        (PMF.uniformOfFintype
          (Fin (Homomorphic.GSW.Parameters.dimension k) →
            ZMod (2 ^ Homomorphic.GSW.Parameters.width k)))
        (PMF.pi fun _ : Fin (Homomorphic.GSW.Parameters.samples k + 1) =>
          LWE.noiseLaw (Homomorphic.GSW.Parameters.width k)
            (Homomorphic.GSW.Parameters.noise k))
        (D k))
      (fun D k => LWE.randomGame (D k))
      (LWE.WithinLWEControl Homomorphic.GSW.Parameters.dimension
        (fun k => Homomorphic.GSW.Parameters.samples k + 1)
        Homomorphic.GSW.Parameters.width)
      ε) :
    ∃ kGlue sGlue c d : ℕ, Game.IndistinguishableWithin
      (fun adversary k => ProbComp.eval (Encryption.game
        (fun j => DualRegev.keyGenSerialized (Homomorphic.GSW.Parameters.dimension j)
          (Homomorphic.GSW.Parameters.samples j) (Homomorphic.GSW.Parameters.width j))
        (fun j => DualRegev.encryptSerialized (Homomorphic.GSW.Parameters.dimension j)
          (Homomorphic.GSW.Parameters.samples j) (Homomorphic.GSW.Parameters.width j)
          (Homomorphic.GSW.Parameters.noise j))
        adversary false k))
      (fun adversary k => ProbComp.eval (Encryption.game
        (fun j => DualRegev.keyGenSerialized (Homomorphic.GSW.Parameters.dimension j)
          (Homomorphic.GSW.Parameters.samples j) (Homomorphic.GSW.Parameters.width j))
        (fun j => DualRegev.encryptSerialized (Homomorphic.GSW.Parameters.dimension j)
          (Homomorphic.GSW.Parameters.samples j) (Homomorphic.GSW.Parameters.width j)
          (Homomorphic.GSW.Parameters.noise j))
        adversary true k))
      (Encryption.WithinStageControl encBool)
      fun k B => DualRegev.dualRegevConcreteError
        (Homomorphic.GSW.Parameters.dimension k) (Homomorphic.GSW.Parameters.samples k)
        (Homomorphic.GSW.Parameters.width k)
        (ε k (Encryption.twoStageWrapperControlProfile kGlue sGlue c d B)) :=
  DualRegev.indcpaControlWithin Homomorphic.GSW.Parameters.computableInPolyTime_dimension
    Homomorphic.GSW.Parameters.computableInPolyTime_samples
    Homomorphic.GSW.Parameters.computableInPolyTime_width hLWE

example {maxLen : ℕ → ℕ} {ε : ℕ → Probability.StageControlBudget → ℝ≥0}
    (hLWE : Game.IndistinguishableWithin
      (fun (D : LWE.Distinguisher Homomorphic.GSW.Parameters.dimension
          (fun k => Homomorphic.GSW.Parameters.samples k + 1)
          Homomorphic.GSW.Parameters.width) k =>
        LWE.realGame
          (PMF.uniformOfFintype
            (Fin (Homomorphic.GSW.Parameters.dimension k) →
              ZMod (2 ^ Homomorphic.GSW.Parameters.width k)))
          (PMF.pi fun _ : Fin (Homomorphic.GSW.Parameters.samples k + 1) =>
            LWE.noiseLaw (Homomorphic.GSW.Parameters.width k)
              (Homomorphic.GSW.Parameters.noise k))
          (D k))
      (fun (D : LWE.Distinguisher Homomorphic.GSW.Parameters.dimension
          (fun k => Homomorphic.GSW.Parameters.samples k + 1)
          Homomorphic.GSW.Parameters.width) k =>
        LWE.randomGame (D k))
      (fun k b (D : LWE.Distinguisher Homomorphic.GSW.Parameters.dimension
          (fun j => Homomorphic.GSW.Parameters.samples j + 1)
          Homomorphic.GSW.Parameters.width) =>
        Probability.ControlTime.WithinControlProfileUpTo
          (LWE.encInput Homomorphic.GSW.Parameters.dimension
            (fun j => Homomorphic.GSW.Parameters.samples j + 1)
            Homomorphic.GSW.Parameters.width)
          encBool maxLen k b fun x => D x.secParam x.matrix x.target)
      ε) :
    ∃ kGlue sGlue c d : ℕ, Game.IndistinguishableWithin
      (fun adversary k => ProbComp.eval (Encryption.game
        (fun j => DualRegev.keyGenSerialized (Homomorphic.GSW.Parameters.dimension j)
          (Homomorphic.GSW.Parameters.samples j) (Homomorphic.GSW.Parameters.width j))
        (fun j => DualRegev.encryptSerialized (Homomorphic.GSW.Parameters.dimension j)
          (Homomorphic.GSW.Parameters.samples j) (Homomorphic.GSW.Parameters.width j)
          (Homomorphic.GSW.Parameters.noise j))
        adversary false k))
      (fun adversary k => ProbComp.eval (Encryption.game
        (fun j => DualRegev.keyGenSerialized (Homomorphic.GSW.Parameters.dimension j)
          (Homomorphic.GSW.Parameters.samples j) (Homomorphic.GSW.Parameters.width j))
        (fun j => DualRegev.encryptSerialized (Homomorphic.GSW.Parameters.dimension j)
          (Homomorphic.GSW.Parameters.samples j) (Homomorphic.GSW.Parameters.width j)
          (Homomorphic.GSW.Parameters.noise j))
        adversary true k))
      (Encryption.WithinStageControlUpTo encBool
        (fun k => Probability.ControlTime.gluePoly c d (maxLen k))
        (fun k tChoose => Encryption.stageGuessControlLen c d tChoose (maxLen k)))
      fun k B => DualRegev.dualRegevConcreteError
        (Homomorphic.GSW.Parameters.dimension k) (Homomorphic.GSW.Parameters.samples k)
        (Homomorphic.GSW.Parameters.width k)
        (ε k (Encryption.twoStageWrapperControlBudget kGlue sGlue c d B (maxLen k))) :=
  DualRegev.indcpaControlWithin_upTo Homomorphic.GSW.Parameters.computableInPolyTime_dimension
    Homomorphic.GSW.Parameters.computableInPolyTime_samples
    Homomorphic.GSW.Parameters.computableInPolyTime_width hLWE

example {ε : ℕ → Probability.ControlTime.ControlProfile → ℝ≥0}
    (hLWE : Game.IndistinguishableWithin
      (fun D k => LWE.realGame
        (PMF.uniformOfFintype
          (Fin (Homomorphic.GSW.Parameters.dimension k) →
            ZMod (2 ^ Homomorphic.GSW.Parameters.width k)))
        (PMF.pi fun _ : Fin (Homomorphic.GSW.Parameters.samples k + 1) =>
          LWE.noiseLaw (Homomorphic.GSW.Parameters.width k)
            (Homomorphic.GSW.Parameters.noise k))
        (D k))
      (fun D k => LWE.randomGame (D k))
      (LWE.WithinLWEControl Homomorphic.GSW.Parameters.dimension
        (fun k => Homomorphic.GSW.Parameters.samples k + 1)
        Homomorphic.GSW.Parameters.width)
      ε)
    (hneg : ∀ b : Probability.ControlTime.ControlProfile,
      PolynomiallyBounded b.profile → Negligible fun k => ε k b) :
    Encryption.INDCPA
      (fun k => DualRegev.keyGenSerialized (Homomorphic.GSW.Parameters.dimension k)
        (Homomorphic.GSW.Parameters.samples k) (Homomorphic.GSW.Parameters.width k))
      (fun k => DualRegev.encryptSerialized (Homomorphic.GSW.Parameters.dimension k)
        (Homomorphic.GSW.Parameters.samples k) (Homomorphic.GSW.Parameters.width k)
        (Homomorphic.GSW.Parameters.noise k)) :=
  DualRegev.indcpa_of_controlWithin Homomorphic.GSW.Parameters.computableInPolyTime_dimension
    Homomorphic.GSW.Parameters.computableInPolyTime_samples
    Homomorphic.GSW.Parameters.computableInPolyTime_width
    (Filter.Eventually.of_forall dualRegev_entropy_margin) hLWE hneg

-- Width-zero decryption collapse.
example (pk sk ct : List Bool) :
    DualRegev.decryptSerialized 2 0 sk ct = false ∧
      ProbComp.eval (do
        let c ← DualRegev.encryptSerialized 1 2 0 1 pk true
        return DualRegev.decryptSerialized 2 0 sk c) = PMF.pure false :=
  ⟨DualRegev.decryptSerialized_width_zero 2 sk ct,
    DualRegev.eval_decrypt_encrypt_true_width_zero 1 2 1 pk sk⟩

-- Degenerate `n = 0` strict-PPT `advantage = 1` break and asymptotic `INDCPA` refutation.
example :
    (DualRegev.trivialScalarAdversary (fun _ => 4)).IsPPT ∧
      Encryption.advantage (Encryption.game
        (fun _ => DualRegev.keyGenSerialized 0 4 4)
        (fun _ => DualRegev.encryptSerialized 0 4 4 1)
        (DualRegev.trivialScalarAdversary (fun _ => 4))) 0 = 1 ∧
      ¬ Encryption.INDCPA
        (fun _ => DualRegev.keyGenSerialized 0 4 4)
        (fun _ => DualRegev.encryptSerialized 0 4 4 1) :=
  ⟨DualRegev.isPPT_trivialScalarAdversary (by fun_prop),
    DualRegev.advantage_game_trivialScalarAdversary_eq_one (Or.inr rfl) (by norm_num)
      (by norm_num),
    DualRegev.not_indCPA_of_zeroDimOrSamples (by fun_prop)
      (Filter.Frequently.of_forall fun _ => ⟨Or.inr rfl, by norm_num, by norm_num⟩)⟩

-- Exponential `keySearchAdversary` exact break and statistical/unbounded refutation.
example :
    Encryption.advantage (Encryption.game
        (fun _ => DualRegev.keyGenSerialized 1 8 6)
        (fun _ => DualRegev.encryptSerialized 1 8 6 1)
        (DualRegev.keySearchAdversary (fun _ => 1) (fun _ => 8) (fun _ => 6))) 0 = 1 ∧
      ¬ Game.IndistinguishableWithin
        (fun adversary k => ProbComp.eval (Encryption.game
          (fun _ => DualRegev.keyGenSerialized 1 8 6)
          (fun _ => DualRegev.encryptSerialized 1 8 6 1) adversary false k))
        (fun adversary k => ProbComp.eval (Encryption.game
          (fun _ => DualRegev.keyGenSerialized 1 8 6)
          (fun _ => DualRegev.encryptSerialized 1 8 6 1) adversary true k))
        (fun _ (_ : Unit) _ => True)
        (fun _ _ => (1 / 2 : ℝ≥0)) :=
  ⟨DualRegev.advantage_game_keySearchAdversary_eq_one (by norm_num) (by norm_num),
    DualRegev.not_indcpaWithin_keySearch (n := fun _ => 1) (m := fun _ => 8) (w := fun _ => 6)
      (η := fun _ => 1) (security := 0) (r := ()) trivial (by norm_num) (by norm_num)
      (by norm_num)⟩

-- Noiseless `n = 1` Decision-LWE parity break (including `w = 0`, `m = 0`) and noiseless IND-CPA
-- refutation.
example :
    IsPPT encBool (LWE.lweParityOneDistinguisher (fun _ => 3) (fun _ => 4)) ∧
      Game.succProbability (distinguishingGame
        (LWE.realEnsemble (fun _ => 1) (fun _ => 3 + 1) (fun _ => 0)
          (fun _ => LWE.noiseLaw 0 0) 0)
        (LWE.lweParityOneDistinguisher (fun _ => 3) (fun _ => 0) 0)) = 1 ∧
      1 - (1 : ℝ≥0) / 2 ^ 3 ≤
        Game.advantage
          (distinguishingGame
            (LWE.realEnsemble (fun _ => 1) (fun _ => 3 + 1) (fun _ => 4)
              (fun _ => LWE.noiseLaw 4 0) 0)
            (LWE.lweParityOneDistinguisher (fun _ => 3) (fun _ => 4) 0))
          (distinguishingGame
            (LWE.uniformEnsemble (fun _ => 1) (fun _ => 3 + 1) (fun _ => 4) 0)
            (LWE.lweParityOneDistinguisher (fun _ => 3) (fun _ => 4) 0)) ∧
      ¬ Game.IndistinguishableWithin
        (fun (D : Crypto.Distinguisher) k => distinguishingGame
          (LWE.realEnsemble (fun _ => 1) (fun _ => 3 + 1) (fun _ => 4)
            (fun _ => LWE.noiseLaw 4 0) k) (D k))
        (fun (D : Crypto.Distinguisher) k => distinguishingGame
          (LWE.uniformEnsemble (fun _ => 1) (fun _ => 3 + 1) (fun _ => 4) k) (D k))
        (fun _ (_ : Unit) _ => True)
        (fun _ _ => (1 / 2 : ℝ≥0)) ∧
      ¬ DecisionLWE (fun _ => 1) (fun _ => 0 + 1) (fun k => k + 1)
          (fun k => LWE.noiseLaw (k + 1) 0) ∧
      Encryption.advantage (Encryption.game
        (fun _ => DualRegev.keyGenSerialized 1 4 4)
        (fun _ => DualRegev.encryptSerialized 1 4 4 0)
        (DualRegev.noiselessLinearCheckAdversary (fun _ => 1) (fun _ => 4) (fun _ => 4))) 0 = 1 ∧
      ¬ Game.IndistinguishableWithin
        (fun adversary k => ProbComp.eval (Encryption.game
          (fun _ => DualRegev.keyGenSerialized 1 4 4)
          (fun _ => DualRegev.encryptSerialized 1 4 4 0) adversary false k))
        (fun adversary k => ProbComp.eval (Encryption.game
          (fun _ => DualRegev.keyGenSerialized 1 4 4)
          (fun _ => DualRegev.encryptSerialized 1 4 4 0) adversary true k))
        (fun _ (_ : Unit) _ => True)
        (fun _ _ => (1 / 2 : ℝ≥0)) :=
  ⟨LWE.isPPT_lweParityOneDistinguisher (by fun_prop) (by fun_prop),
    LWE.succProbability_realEnsemble_lweParityOne (n := fun _ => 1) (m := fun _ => 3)
      (w := fun _ => 0) (η := fun _ => 0) rfl rfl,
    LWE.advantage_lweParityOne_ge (n := fun _ => 1) (m := fun _ => 3)
      (w := fun _ => 4) (η := fun _ => 0) rfl (by norm_num) rfl,
    LWE.not_decisionLWEWithin_of_noiseless (n := fun _ => 1) (m := fun _ => 3) (w := fun _ => 4)
      (η := fun _ => 0) (Within := fun _ (_ : Unit) _ => True) (ε := fun _ _ => (1 / 2 : ℝ≥0))
      (security := 0) (r := ()) trivial rfl (by norm_num) rfl
      (lt_tsub_iff_left.mpr (by norm_num)),
    not_decisionLWE_of_noiseless (Filter.Frequently.of_forall fun _ => ⟨rfl, by omega, rfl⟩),
    DualRegev.advantage_game_noiselessLinearCheckAdversary_eq_one (by norm_num) rfl,
    DualRegev.not_indcpaWithin_noiseless (n := fun _ => 1) (m := fun _ => 4) (w := fun _ => 4)
      (η := fun _ => 0) (security := 0) (r := ()) trivial (by norm_num) rfl (by norm_num)⟩

end DualRegevConcrete

section DualRegevOpened

open Cslib.Crypto.DualRegev (SerializedKeyInputs encSerializedKeyInputs SerializedEncCoins
  encSerializedEncCoins)

example : ComputableInPolyTime
    (fun inputs : SerializedKeyInputs =>
      ({ publicPart := inputs.publicPart, bits := inputs.bits } : SerializedKeyInputs))
    encSerializedKeyInputs encSerializedKeyInputs := by
  fun_prop

example : ComputableInPolyTime
    (fun coins : SerializedEncCoins =>
      ({ secret := coins.secret, error := coins.error,
         scalarError := coins.scalarError } : SerializedEncCoins))
    encSerializedEncCoins encSerializedEncCoins := by
  fun_prop

end DualRegevOpened

end CslibFrontierTests.Regev

namespace CslibFrontierTests.RegevUnopened

example : Turing.MultiTapeTM.ComputableInPolyTime
    (fun inputs : Cslib.Crypto.DualRegev.SerializedKeyInputs =>
      ({ publicPart := inputs.publicPart, bits := inputs.bits } :
        Cslib.Crypto.DualRegev.SerializedKeyInputs))
    Cslib.Crypto.DualRegev.encSerializedKeyInputs
    Cslib.Crypto.DualRegev.encSerializedKeyInputs := by
  fun_prop

example : Turing.MultiTapeTM.ComputableInPolyTime
    (fun coins : Cslib.Crypto.DualRegev.SerializedEncCoins =>
      ({ secret := coins.secret, error := coins.error,
         scalarError := coins.scalarError } : Cslib.Crypto.DualRegev.SerializedEncCoins))
    Cslib.Crypto.DualRegev.encSerializedEncCoins
    Cslib.Crypto.DualRegev.encSerializedEncCoins := by
  fun_prop

end CslibFrontierTests.RegevUnopened

/-! ### GPV '08 Dual-Regev IBE -/

namespace CslibFrontierTests.GPVIBE

open Cslib Cslib.Crypto Cslib.Crypto.DualRegev Cslib.Crypto.GPVIBE Cslib.Crypto.GPVSignature
open Cslib.Probability Cslib.Probability.PMF
open scoped ENNReal NNReal _root_.Matrix

private def concreteIBEBitVec (b : Fin 36 → Bool) : Fin 36 → ℤ :=
  fun i => ((b i).toNat : ℤ)

private theorem concreteIBEBitVec_injective : Function.Injective concreteIBEBitVec := by
  intro b₁ b₂ h
  funext i
  have hi := congrFun h i
  cases h₁ : b₁ i <;> cases h₂ : b₂ i <;> simp_all [concreteIBEBitVec]

private theorem concreteIBEBitVec_natAbs_le (b : Fin 36 → Bool) (i : Fin 36) :
    (concreteIBEBitVec b i).natAbs ≤ 1 := by
  cases h : b i <;> simp [concreteIBEBitVec, h]

private def concreteIBEGadgetMatrix : _root_.Matrix (Fin 36) (Fin 1) (ZMod (2 ^ 8)) :=
  fun i _ => if i.val < 8 then (2 ^ i.val : ZMod (2 ^ 8)) else 0

private theorem concreteIBEGadgetMatrix_syndrome (u : Fin 1 → ZMod (2 ^ 8)) :
    ∃ b : Fin 36 → Bool, gpvSyndromeOf concreteIBEGadgetMatrix (concreteIBEBitVec b) = u := by
  let b : Fin 36 → Bool := fun i => if i.val < 8 then (u 0).val.testBit i.val else false
  refine ⟨b, funext fun j => ?_⟩
  cases Subsingleton.elim j 0
  have hdec : ∀ c : Fin 256, (∑ k : Fin 8, (c.val.testBit k.val).toNat * 2 ^ k.val) = c.val := by
    decide +kernel
  have hfilt : (∑ i : Fin 36, (castVector 8 (concreteIBEBitVec b) i : ZMod (2 ^ 8)) *
      concreteIBEGadgetMatrix i 0) =
      ∑ i ∈ (Finset.univ : Finset (Fin 36)).filter (·.val < 8),
        (castVector 8 (concreteIBEBitVec b) i : ZMod (2 ^ 8)) *
          concreteIBEGadgetMatrix i 0 :=
    (Finset.sum_filter_of_ne (p := fun i : Fin 36 => i.val < 8) fun i _ hi => by
      by_contra h
      simp [concreteIBEGadgetMatrix, h] at hi).symm
  rw [gpvSyndromeOf, _root_.Matrix.vecMul, dotProduct, hfilt]
  have hbij : (∑ i ∈ (Finset.univ : Finset (Fin 36)).filter (·.val < 8),
      (castVector 8 (concreteIBEBitVec b) i : ZMod (2 ^ 8)) *
        concreteIBEGadgetMatrix i 0) =
      ∑ k : Fin 8, (((u 0).val.testBit k.val).toNat : ZMod (2 ^ 8)) *
        (2 ^ k.val : ZMod (2 ^ 8)) := by
    refine Eq.symm (Finset.sum_bij (fun (k : Fin 8) _ => Fin.castLE (by decide) k)
      (fun k _ => by simp)
      (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun i hi => ⟨⟨i.val, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      fun k _ => ?_)
    simp [castVector, concreteIBEBitVec, b, concreteIBEGadgetMatrix]
  have hval := congrArg (Nat.cast : ℕ → ZMod (2 ^ 8)) (hdec ⟨(u 0).val, ZMod.val_lt (u 0)⟩)
  push_cast at hval
  exact hbij.trans (hval.trans (ZMod.natCast_zmod_val (u 0)))

private def concreteIBEGoodMatrix (A : _root_.Matrix (Fin 36) (Fin 1) (ZMod (2 ^ 8))) : Prop :=
  ∀ u : Fin 1 → ZMod (2 ^ 8), ∃ b : Fin 36 → Bool, gpvSyndromeOf A (concreteIBEBitVec b) = u

open Classical in
private noncomputable def concreteIBERepair
    (A : _root_.Matrix (Fin 36) (Fin 1) (ZMod (2 ^ 8))) :
    _root_.Matrix (Fin 36) (Fin 1) (ZMod (2 ^ 8)) :=
  if concreteIBEGoodMatrix A then A else concreteIBEGadgetMatrix

open Classical in
private theorem concreteIBERepair_good (A : _root_.Matrix (Fin 36) (Fin 1) (ZMod (2 ^ 8))) :
    concreteIBEGoodMatrix (concreteIBERepair A) := by
  unfold concreteIBERepair
  split_ifs with h
  · exact h
  · exact concreteIBEGadgetMatrix_syndrome

open Classical in
private noncomputable def concreteIBETrapdoor :
    GPVTrapdoor 1 36 8 (_root_.Matrix (Fin 36) (Fin 1) (ZMod (2 ^ 8))) where
  trapGen := do
    let A ← LWE.sampleMatrix 36 1 8
    return (concreteIBERepair A, concreteIBERepair A)
  samplePre A u :=
    if h : Nonempty {b : Fin 36 → Bool // gpvSyndromeOf A (concreteIBEBitVec b) = u} then
      letI := h
      (concreteIBEBitVec ∘ Subtype.val) <$>
        ProbComp.uniform {b : Fin 36 → Bool // gpvSyndromeOf A (concreteIBEBitVec b) = u}
    else
      pure (fun _ => 0)

open Classical in
private theorem concreteIBETrapdoor_short :
    concreteIBETrapdoor.SamplesShortPreimages 1 := by
  intro keys hkeys u e he
  supp_cases hkeys [concreteIBETrapdoor, LWE.eval_sampleMatrix] with ⟨A, -, rfl⟩
  obtain ⟨b₀, hb₀⟩ := concreteIBERepair_good A u
  have hne : Nonempty {b : Fin 36 → Bool //
      gpvSyndromeOf (concreteIBERepair A) (concreteIBEBitVec b) = u} := ⟨⟨b₀, hb₀⟩⟩
  simp only [concreteIBETrapdoor, dite_eq_left hne, ProbComp.eval_map, ProbComp.eval_uniform,
    PMF.mem_support_map_iff, Function.comp_def] at he
  rcases he with ⟨x, _, rfl⟩
  exact ⟨x.property, fun i => concreteIBEBitVec_natAbs_le x.val i⟩

private noncomputable def concreteIBED : PMF (Fin 36 → ℤ) :=
  (PMF.uniformOfFintype (Fin 36 → Bool)).map concreteIBEBitVec

open Classical in
private theorem concreteIBE_hpre :
    ∀ keys ∈ (ProbComp.eval concreteIBETrapdoor.trapGen).support,
      ∀ u ∈ (gpvSyndromeDist concreteIBED keys.1).support,
        CloseTo (ProbComp.eval (concreteIBETrapdoor.samplePre keys.2 u))
          (gpvCondPre concreteIBED keys.1 u) 0 := by
  intro keys hkeys u hu
  supp_cases hkeys [concreteIBETrapdoor, LWE.eval_sampleMatrix] with ⟨A, -, rfl⟩
  set R := concreteIBERepair A
  have hmem : u ∈ ((PMF.uniformOfFintype (Fin 36 → Bool)).map
      fun b => gpvSyndromeOf R (concreteIBEBitVec b)).support := by
    simpa [gpvSyndromeDist, gpvJointDist, concreteIBED, PMF.map_comp, Function.comp_def] using hu
  obtain ⟨b₀, -, hb₀⟩ := (PMF.mem_support_map_iff _ _ _).mp hmem
  let fib := {b : Fin 36 → Bool // gpvSyndromeOf R (concreteIBEBitVec b) = u}
  have hne : Nonempty fib := ⟨⟨b₀, hb₀⟩⟩
  have heval : ProbComp.eval (concreteIBETrapdoor.samplePre R u) =
      ((PMF.uniformOfFintype fib).map Subtype.val).map concreteIBEBitVec := by
    simp only [concreteIBETrapdoor, fib]
    rw [dite_eq_left hne, ProbComp.eval_map, ProbComp.eval_uniform]
    exact (PMF.map_comp _ _ _).symm
  let Q : PMF ((Fin 1 → ZMod (2 ^ 8)) × (Fin 36 → Bool)) :=
    (PMF.uniformOfFintype (Fin 36 → Bool)).map fun b => (gpvSyndromeOf R (concreteIBEBitVec b), b)
  have hP : gpvJointDist concreteIBED R = Q.map (Prod.map id concreteIBEBitVec) := by
    simp [gpvJointDist, concreteIBED, Q, PMF.map_comp, Function.comp_def, Prod.map]
  have hsuppQ : u ∈ (Q.map Prod.fst).support := by
    simp only [Q, PMF.map_comp, Function.comp_def, PMF.mem_support_map_iff]
    exact ⟨b₀, PMF.mem_support_uniformOfFintype b₀, hb₀⟩
  have hPQ_fst : (gpvJointDist concreteIBED R).map Prod.fst = Q.map Prod.fst := by
    simp [hP, PMF.map_comp, Function.comp_def]
  have hcond_eq : gpvCondPre concreteIBED R u = (PMF.conditionalSnd Q u).map concreteIBEBitVec := by
    ext y
    rw [gpvCondPre, PMF.conditionalSnd_apply _ u (hPQ_fst ▸ hsuppQ), hPQ_fst]
    by_cases hy : ∃ b, concreteIBEBitVec b = y
    · rcases hy with ⟨b, rfl⟩
      have hinj : Function.Injective (Prod.map (id : (Fin 1 → ZMod (2 ^ 8)) → _)
          concreteIBEBitVec) := Function.Injective.prodMap Function.injective_id
        concreteIBEBitVec_injective
      have hq : (PMF.map (Prod.map id concreteIBEBitVec) Q) (u, concreteIBEBitVec b) = Q (u, b) :=
        PMF.map_apply_of_injective Q hinj (u, b)
      rw [hP, hq, ← PMF.conditionalSnd_apply Q u hsuppQ b,
        PMF.map_apply_of_injective _ concreteIBEBitVec_injective]
    · simp only [hP, PMF.map_apply, Prod.map, Prod.mk.injEq]
      refine Eq.trans ?_ (tsum_eq_zero_iff.mpr fun b => ?_).symm
      · refine ENNReal.div_eq_zero_iff.mpr (Or.inl (tsum_eq_zero_iff.mpr fun p => ?_))
        split_ifs with h
        · exact False.elim (hy ⟨p.2, h.2.symm⟩)
        · rfl
      · split_ifs with h
        · exact False.elim (hy ⟨b, h.symm⟩)
        · rfl
  rw [heval, hcond_eq,
    PMF.conditionalSnd_uniform_map (fun b => gpvSyndromeOf R (concreteIBEBitVec b)) u]
  convert CloseTo.refl _

private theorem concreteIBE_hsyn :
    CloseTo
      ((PMF.uniformOfFintype (_root_.Matrix (Fin 36) (Fin 1) (ZMod (2 ^ 8)))).bind fun A =>
        (PMF.uniformOfFintype (Fin 1 → ZMod (2 ^ 8))).map (A, ·))
      ((PMF.uniformOfFintype (_root_.Matrix (Fin 36) (Fin 1) (ZMod (2 ^ 8)))).bind fun A =>
        (gpvSyndromeDist concreteIBED A).map (A, ·)) ((1 / 32768 : ℝ≥0) : ℝ≥0∞) := by
  refine Game.closeTo_iff_forall_advantage_map_le.mpr fun f => ?_
  let pkPair : DualRegev.PublicKey 1 36 8 →
      _root_.Matrix (Fin 36) (Fin 1) (ZMod (2 ^ 8)) × (Fin 1 → ZMod (2 ^ 8)) :=
    fun pk => (pk.matrix, pk.syndrome)
  let ePK : (_root_.Matrix (Fin 36) (Fin 1) (ZMod (2 ^ 8)) × (Fin 1 → ZMod (2 ^ 8))) ≃
      DualRegev.PublicKey 1 36 8 :=
    ⟨fun p => ⟨p.1, p.2⟩, pkPair, fun _ => rfl, fun _ => rfl⟩
  have hL :
      (PMF.uniformOfFintype (_root_.Matrix (Fin 36) (Fin 1) (ZMod (2 ^ 8)))).bind (fun A =>
          (PMF.uniformOfFintype (Fin 1 → ZMod (2 ^ 8))).map (A, ·)) =
        (PMF.uniformOfFintype (DualRegev.PublicKey 1 36 8)).map pkPair := by
    rw [PMF.uniformOfFintype_bind_map Prod.mk, ← PMF.uniformOfFintype_map_equiv ePK.symm,
      PMF.map_comp]
    rfl
  have hR :
      (PMF.uniformOfFintype (_root_.Matrix (Fin 36) (Fin 1) (ZMod (2 ^ 8)))).bind (fun A =>
          (gpvSyndromeDist concreteIBED A).map (A, ·)) =
        ((ProbComp.eval (DualRegev.keyGen 1 36 8)).map Prod.fst).map pkPair := by
    simp only [DualRegev.keyGen, DualRegev.publicKeyOf, ProbComp.eval_bind, ProbComp.eval_pure,
      LWE.eval_sampleMatrix, ProbComp.eval_replicateFin, ProbComp.eval_uniform,
      PMF.pi_uniformOfFintype, PMF.map_bind, PMF.pure_map, pkPair, gpvSyndromeDist,
      gpvJointDist, concreteIBED, PMF.map_comp, Function.comp_def]
    rfl
  rw [hL, hR, PMF.map_comp, PMF.map_comp, Game.advantage_eq_nnDist, ← NNReal.coe_le_coe,
    coe_nnDist, dist_comm]
  have hdist : dist ((ProbComp.eval (DualRegev.keyGen 1 36 8)).map Prod.fst)
      (PMF.uniformOfFintype (DualRegev.PublicKey 1 36 8)) ≤ (1 / 32768 : ℝ) := by
    refine (DualRegev.dist_keyGen_uniform_le 1 36 8).trans_eq ?_
    have hpow : (2 : ℝ) ^ (8 * 1) / (2 : ℝ) ^ 36 = ((1 : ℝ) / 16384) ^ 2 := by norm_num
    rw [hpow, Real.sqrt_sq (by positivity)]
    norm_num
  exact (PMF.dist_map_le _ _ (f ∘ pkPair)).trans (hdist.trans_eq (by norm_num))

private theorem concreteIBE_hkey :
    CloseTo ((ProbComp.eval concreteIBETrapdoor.trapGen).map Prod.fst)
      (PMF.uniformOfFintype (_root_.Matrix (Fin 36) (Fin 1) (ZMod (2 ^ 8))))
      ((1 / 128 : ℝ≥0) : ℝ≥0∞) := by
  let μM := PMF.uniformOfFintype (_root_.Matrix (Fin 36) (Fin 1) (ZMod (2 ^ 8)))
  let μU := PMF.uniformOfFintype (Fin 1 → ZMod (2 ^ 8))
  let badSet : Set _ := {A | ¬ concreteIBEGoodMatrix A}
  let E : Set (_root_.Matrix (Fin 36) (Fin 1) (ZMod (2 ^ 8)) × (Fin 1 → ZMod (2 ^ 8))) :=
    {p | gpvSyndromeDist concreteIBED p.1 p.2 = 0}
  have hsyn0 : (μM.bind fun A => (gpvSyndromeDist concreteIBED A).map (A, ·)).toOuterMeasure E =
      0 := by
    rw [PMF.toOuterMeasure_apply]
    refine tsum_eq_zero_iff.mpr fun ⟨A, u⟩ => ?_
    by_cases hp : (A, u) ∈ E
    · simp only [Set.indicator_of_mem hp, PMF.bind_apply, PMF.map_apply, tsum_eq_zero_iff,
        mul_eq_zero, ite_eq_right_iff]
      exact fun _ => Or.inr fun _ hpu => by
        cases hpu
        exact hp
    · simp [Set.indicator_of_notMem hp]
  have hleft : μM.toOuterMeasure badSet * (256 : ℝ≥0∞)⁻¹ ≤
      (μM.bind fun A => μU.map (A, ·)).toOuterMeasure E := by
    rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_right]
    refine tsum_le_tsum fun A => ?_
    by_cases hA : A ∈ badSet
    · obtain ⟨u, hu⟩ := not_forall.mp hA
      have huE : (A, u) ∈ E := (PMF.apply_eq_zero_iff _ _).mpr fun hm => by
        simp only [gpvSyndromeDist, gpvJointDist, concreteIBED, PMF.map_comp,
          Function.comp_def, PMF.mem_support_map_iff] at hm
        obtain ⟨b, _, hb⟩ := hm
        exact hu ⟨b, hb⟩
      rw [Set.indicator_of_mem hA]
      gcongr
      exact (by
        rw [PMF.toOuterMeasure_apply_singleton]
        simp [μU, PMF.map_apply, Prod.mk.injEq, PMF.uniformOfFintype_apply] :
          (256 : ℝ≥0∞)⁻¹ = (μU.map (A, ·)).toOuterMeasure {(A, u)}).trans_le
        ((μU.map (A, ·)).toOuterMeasure.mono (Set.singleton_subset_iff.mpr huE))
    · simp [Set.indicator_of_notMem hA]
  have hmul := (hleft.trans (concreteIBE_hsyn E)).trans_eq (by rw [hsyn0, zero_add])
  have hrhs : ((1 / 32768 : ℝ≥0) : ℝ≥0∞) = (256 : ℝ≥0∞)⁻¹ * ((1 / 128 : ℝ≥0) : ℝ≥0∞) := by
    rw [show (256 : ℝ≥0∞) = ((256 : ℝ≥0) : ℝ≥0∞) by norm_cast, ← ENNReal.coe_inv (by norm_num),
      ← ENNReal.coe_mul, ENNReal.coe_inj]
    norm_num
  rw [hrhs, mul_comm (μM.toOuterMeasure badSet)] at hmul
  have hbad : μM.toOuterMeasure badSet ≤ ((1 / 128 : ℝ≥0) : ℝ≥0∞) :=
    (ENNReal.mul_le_mul_iff_right (a := (256 : ℝ≥0∞)⁻¹) (by simp) (by simp)).mp hmul
  have hfst : (ProbComp.eval concreteIBETrapdoor.trapGen).map Prod.fst =
      μM.map concreteIBERepair := by
    simp only [concreteIBETrapdoor, ProbComp.eval_bind, ProbComp.eval_pure,
      LWE.eval_sampleMatrix, PMF.map_bind, PMF.pure_map, Function.comp_def, μM]
    rfl
  have hclose : CloseTo μM (μM.map concreteIBERepair) ((1 / 128 : ℝ≥0) : ℝ≥0∞) := by
    refine (CloseTo.of_le_off_event badSet fun A hA => ?_).mono hbad
    have hrep : concreteIBERepair A = A := by
      classical
      simp [concreteIBERepair, show concreteIBEGoodMatrix A by simpa [badSet] using hA]
    exact (PMF.le_map_apply μM concreteIBERepair A).trans_eq (congrArg _ hrep)
  exact hfst ▸ hclose.symm

private theorem concreteIBE_noise_ne_uniform :
    LWE.noiseLaw 8 1 ≠ PMF.uniformOfFintype (ZMod (2 ^ 8)) := by
  intro heq
  have h2 := congrArg (fun p : PMF (ZMod (2 ^ 8)) => p (2 : ZMod (2 ^ 8))) heq
  have h0 : LWE.noiseLaw 8 1 (2 : ZMod (2 ^ 8)) = 0 := by
    simp only [LWE.noiseLaw, PMF.map_apply]
    refine tsum_eq_zero_iff.mpr fun z => ?_
    by_cases hz : z ∈ (ProbComp.eval (ProbComp.sampleCenteredBinomial 1)).support
    · have habs : z.natAbs ≤ 1 :=
        (ProbComp.mem_support_sampleCenteredBinomial_iff 1 z).mp hz
      have hne : (2 : ZMod (2 ^ 8)) ≠ (z : ZMod (2 ^ 8)) := by
        have hcases : z = -1 ∨ z = 0 ∨ z = 1 := by omega
        rcases hcases with rfl | rfl | rfl <;> decide
      simp [hne]
    · simp [(PMF.apply_eq_zero_iff _ _).mpr hz]
  rw [h0, PMF.uniformOfFintype_apply] at h2
  exact absurd h2.symm (by simp [ENNReal.inv_eq_zero])

private noncomputable def sampleConcreteIBEAdv :
    GPVIBEAdversary 1 36 8 (Fin 2) where
  choose A := do
    let u₀ ← ProbOracleComp.query (spec := GPVIBEOracleSpec 1 36 8 (Fin 2)) (Sum.inr 0)
    return ⟨1, false, true, [decide (A 0 0 = 0) != decide (u₀ 0 = 0)]⟩
  guess st ct := do
    let sk₀ ← ProbOracleComp.query (spec := GPVIBEOracleSpec 1 36 8 (Fin 2)) (Sum.inl 0)
    return DualRegev.decrypt sk₀ ct != (st.headD false && decide (ct.vector 0 = 0))

private theorem sampleConcreteIBEAdv_queryBounded :
    sampleConcreteIBEAdv.QueryBounded 1 1 := by
  refine ⟨fun _ => ?_, fun _ _ => ?_⟩
  · refine (ProbOracleComp.isCostBounded_query (fun _ => 1)
      (Sum.inr (0 : Fin 2))).bind fun _ => OracleComp.IsCostBounded.pure _ 0
  · refine (ProbOracleComp.isCostBounded_query (fun _ => 1)
      (Sum.inl (0 : Fin 2))).bind fun _ => OracleComp.IsCostBounded.pure _ 0

/-- **Simultaneously Decryptable, Non-Uniform-Noise Concrete Adaptive ROM IND-ID-CPA Witness**:
at `n = 1, m = 36, w = 8, bound = 1, η = 1`, `concreteIBETrapdoor` simultaneously satisfies
`SamplesShortPreimages 1`, `(gpvIBE concreteIBETrapdoor 1 H).Correct` (margin `148 < 256`),
non-uniform `LWE.noiseLaw 8 1`, and the idealized adaptive ROM IND-ID-CPA bound
`gpvIBE_ideal_ind_id_cpa_advantage_le` against input-reading `sampleConcreteIBEAdv` with total
additive statistical slack `261 / 16384 < 1`. -/
private theorem witness_gpvIBE_ind_id_cpa :
    concreteIBETrapdoor.SamplesShortPreimages 1 ∧
      (∀ {ID : Type} (H : ID → Fin 1 → ZMod (2 ^ 8)), (gpvIBE concreteIBETrapdoor 1 H).Correct) ∧
      LWE.noiseLaw 8 1 ≠ PMF.uniformOfFintype (ZMod (2 ^ 8)) ∧
      Game.advantage (gpvIBEGame concreteIBETrapdoor 1 sampleConcreteIBEAdv false)
          (gpvIBEGame concreteIBETrapdoor 1 sampleConcreteIBEAdv true) ≤
        (261 / 16384 : ℝ≥0) + 4 * gpvIBELWEProb 1 1 concreteIBED sampleConcreteIBEAdv ∧
      (261 / 16384 : ℝ≥0) < 1 := by
  have hcorr : ∀ {ID : Type} (H : ID → Fin 1 → ZMod (2 ^ 8)),
      (gpvIBE concreteIBETrapdoor 1 H).Correct := fun H =>
    gpvIBE_correct concreteIBETrapdoor H (by decide) concreteIBETrapdoor_short (by decide)
  have hbound :=
    gpvIBE_ideal_ind_id_cpa_advantage_le (η := 1) concreteIBETrapdoor concreteIBED
      sampleConcreteIBEAdv sampleConcreteIBEAdv_queryBounded concreteIBE_hkey concreteIBE_hpre
      concreteIBE_hsyn
  refine ⟨concreteIBETrapdoor_short, hcorr, concreteIBE_noise_ne_uniform, hbound.trans_eq ?_, by
    rw [← NNReal.coe_lt_coe]
    push_cast
    norm_num⟩
  rw [← NNReal.coe_inj]
  push_cast
  ring

/-- Ordinary-import unfolding witness confirming `@[expose]` transparency for `gpvIBELWEProb` and
`gpvIBELWEAdv` outside `Cslib.Crypto.GPVIBE`. -/
private theorem witness_gpvIBE_exposed_unfold
    (M : _root_.Matrix (Fin 37) (Fin 2) (ZMod (2 ^ 8))) :
    let zeroAdv : GPVIBEAdversary 1 36 8 (Fin 2) :=
      { choose := fun _ => pure ⟨(0 : Fin 2), false, true, []⟩
        guess := fun _ _ => pure false }
    gpvIBELWEProb 1 1 concreteIBED zeroAdv = 0 ∧
      gpvIBELWEAdv 1 concreteIBED zeroAdv M = PMF.uniformOfFintype Bool := by
  intro zeroAdv
  have hadv_fun : gpvIBELWEAdv 1 concreteIBED zeroAdv =
      fun _ => PMF.uniformOfFintype Bool := funext fun N => by
    simp only [gpvIBELWEAdv, gpvIBESimPhase, zeroAdv, ProbOracleComp.runWith_pure, PMF.pure_map,
      PMF.bind_const, ite_self, Bool.false_xor, PMF.bind_pure]
  refine ⟨?_, congrFun hadv_fun M⟩
  simp only [gpvIBELWEProb, hadv_fun, PMF.bind_const, Game.advantage_self]

section Concrete

open Probability.ControlTime Turing.MultiTapeTM

/-- Concrete `< 1` operating-regime check for `gpvIBEConcreteError`. -/
private theorem witness_gpvIBE_concrete_regime :
    gpvIBEConcreteError 1 1 (1 / 128) 0 (1 / 32768) (1 / 100) < 1 := by
  unfold gpvIBEConcreteError
  norm_num

/-- Untruncated word-adversary query-cap compilation on a non-trivial input-reading `(1, 0)`-query
`GPVWordAdversary` querying `H` on `A`, forwarding `A ++ r` in its saved state, and reading both
`st` and `ct` in `guess`. -/
private theorem witness_gpvIBE_word_adversary :
    let wordAdv : GPVWordAdversary :=
      { choose := fun A => do
          let r ← List.take 1 <$>
            ProbOracleComp.query (spec := fun _ : Bool × List Bool => List Bool) (true, A)
          return ⟨A, false, true, A ++ r⟩
        guess := fun st ct => pure (st.headD false ^^ ct.headD false) }
    ∃ t₁ t₂ : ℕ → ℕ,
      let advT := wordAdv.toTyped 1 36 8 (fun _ => []) (fun _ => [])
      let Q₁ := stepEnvelope t₁ (gpvChooseInputLen 1 36 8)
      let Q₂ := stepEnvelope t₂ (gpvGuessInputLen 36 8 Q₁)
      Game.advantage (gpvIBEGame concreteIBETrapdoor 1 advT false)
          (gpvIBEGame concreteIBETrapdoor 1 advT true) ≤
        gpvIBEConcreteError (stepEnvelope (fun _ => 1) (gpvChooseInputLen 1 36 8))
          (stepEnvelope (fun _ => 0)
            (gpvGuessInputLen 36 8 (stepEnvelope t₁ (gpvChooseInputLen 1 36 8))))
          (1 / 128) 0 (1 / 32768)
          (gpvIBELWEProb 1 (stepEnvelope (fun _ => 1) (gpvChooseInputLen 1 36 8))
            concreteIBED advT) ∧
      Game.advantage (gpvIBEGame concreteIBETrapdoor 1 advT false)
          (gpvIBEGame concreteIBETrapdoor 1 advT true) ≤
        gpvIBEConcreteError Q₁ Q₂ (1 / 128) 0 (1 / 32768)
          (gpvIBELWEProb 1 Q₁ concreteIBED advT) := by
  let wordAdv : GPVWordAdversary :=
    { choose := fun A => do
        let r ← List.take 1 <$>
          ProbOracleComp.query (spec := fun _ : Bool × List Bool => List Bool) (true, A)
        return ⟨A, false, true, A ++ r⟩
      guess := fun st ct => pure (st.headD false ^^ ct.headD false) }
  have hc_ppt : IsOraclePPTOn (Cslib.Matrix.encBinary 36 1 8) encGPVChallenge
      (fun A => wordAdv.choose (Cslib.Matrix.encBinary 36 1 8 A)) := by
    dsimp only [wordAdv]
    realize_ppt
  have hg_ppt : IsOraclePPTOn (encProd encBits encBits) encBool
      (fun p => wordAdv.guess p.1 p.2) := by
    dsimp only [wordAdv]
    realize_ppt
  obtain ⟨t₁₀, ht₁₀, hc₁₀⟩ := isOraclePPTOn_iff_exists_polyBounded_computesOracleInTimeOn.mp hc_ppt
  obtain ⟨c₁, d₁, hle₁⟩ := ht₁₀.exists_le
  obtain ⟨t₂₀, ht₂₀, hc₂₀⟩ := isOraclePPTOn_iff_exists_polyBounded_computesOracleInTimeOn.mp hg_ppt
  obtain ⟨c₂, d₂, hle₂⟩ := ht₂₀.exists_le
  have hc_q : ∀ A, (wordAdv.choose (Cslib.Matrix.encBinary 36 1 8 A)).IsQueryBounded 1 :=
    fun A => by
      simpa only [wordAdv, Nat.add_zero] using
        ((OracleComp.isCostBounded_map_iff _ _ _).mpr
          (ProbOracleComp.isCostBounded_query (fun _ => 1)
            (true, Cslib.Matrix.encBinary 36 1 8 A))).bind fun _ => .pure _ 0
  refine ⟨fun l => c₁ * (l + 1) ^ d₁, fun l => c₂ * (l + 1) ^ d₂, ?_, ?_⟩
  · exact advantage_gpvWordAdversary_le_of_computesOracleInTimeAndQueriesOn concreteIBETrapdoor
      concreteIBED (fun _ => []) (fun _ => []) wordAdv (t₁ := fun l => c₁ * (l + 1) ^ d₁)
      (q₁ := fun _ => 1) (q₂ := fun _ => 0)
      ⟨hc₁₀.mono hle₁, hc_q⟩ (fun _ _ => .pure _ 0)
      concreteIBE_hkey concreteIBE_hpre concreteIBE_hsyn
  · exact advantage_gpvWordAdversary_le_of_computesOracleInTimeOn concreteIBETrapdoor
      concreteIBED (fun _ => []) (fun _ => []) wordAdv (t₁ := fun l => c₁ * (l + 1) ^ d₁)
      (t₂ := fun l => c₂ * (l + 1) ^ d₂) (hc₁₀.mono hle₁) (hc₂₀.mono hle₂)
      concreteIBE_hkey concreteIBE_hpre concreteIBE_hsyn

/-- Concrete sharpness and refutation witnesses: `w = 0` correctness collapse, `n = 0` `0`-query
break, `(1, 2, 2)` fixed-control `3 / 4` LWE break, `kCache` self-query collapse, and `(1, 0)`-query
noiseless IBE break on a `1 × 1` full-rank trapdoor. -/
private theorem witness_gpvIBE_refutations :
    let T₀ : GPVTrapdoor 1 1 0 Unit := ⟨pure (0, ()), fun _ _ => pure 0⟩
    let Tn0 : GPVTrapdoor 0 1 1 Unit := ⟨pure (0, ()), fun _ _ => pure 0⟩
    let T1 : GPVTrapdoor 1 1 2 Unit := ⟨pure (1, ()), fun _ _ => pure 0⟩
    ¬ (gpvIBE T₀ 1 (fun (_ : Fin 2) _ => 0)).Correct ∧
      ¬ Game.SuccWithin
        (fun (A : ℕ → _root_.Matrix (Fin 1) (Fin 1) (ZMod (2 ^ 0)) → ProbComp (Fin 2 × Bool))
          k => (gpvIBE T₀ 1 (fun (_ : Fin 2) _ => 0)).decryptionErrorGame (A k))
        (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) ∧
      ¬ Game.IndistinguishableWithin
        (fun adv _ => gpvIBEGame Tn0 0 adv false)
        (fun adv _ => gpvIBEGame Tn0 0 adv true)
        (fun _ (q : ℕ × ℕ) (adv : GPVIBEAdversary 0 1 1 (Fin 2)) => adv.QueryBounded q.1 q.2)
        (fun _ _ => (1 / 2 : ℝ≥0)) ∧
      (∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
        ¬ Game.IndistinguishableWithin
          (fun (D : LWE.Distinguisher (fun _ => 1) (fun _ => 2) (fun _ => 2)) κ =>
            LWE.realGame (PMF.uniformOfFintype (Fin 1 → ZMod (2 ^ 2)))
              (PMF.pi fun _ : Fin 2 => LWE.noiseLaw 2 0) (D κ))
          (fun (D : LWE.Distinguisher (fun _ => 1) (fun _ => 2) (fun _ => 2)) κ =>
            LWE.randomGame (D κ))
          (LWE.WithinLWEControl (fun _ => 1) (fun _ => 2) (fun _ => 2))
          (fun _ _ => (1 / 2 : ℝ≥0))) ∧
      ¬ DecisionLWE (fun _ => 1) (fun _ => 2) (fun _ => 2) (fun _ => LWE.noiseLaw 2 0) ∧
      Game.advantage
        (gpvIBEGame T1 1 (gpvSelfExtractAdv 1 1 2 (0 : Fin 2)) false)
        (gpvIBEGame T1 1 (gpvSelfExtractAdv 1 1 2 (0 : Fin 2)) true) = 0 ∧
      ¬ Game.IndistinguishableWithin
        (fun adv _ => gpvIBEGame T1 0 adv false)
        (fun adv _ => gpvIBEGame T1 0 adv true)
        (fun _ (q : ℕ × ℕ) (adv : GPVIBEAdversary 1 1 2 (Fin 2)) => adv.QueryBounded q.1 q.2)
        (fun _ _ => (1 / 2 : ℝ≥0)) := by
  let T₀ : GPVTrapdoor 1 1 0 Unit := ⟨pure (0, ()), fun _ _ => pure 0⟩
  let Tn0 : GPVTrapdoor 0 1 1 Unit := ⟨pure (0, ()), fun _ _ => pure 0⟩
  let T1 : GPVTrapdoor 1 1 2 Unit := ⟨pure (1, ()), fun _ _ => pure 0⟩
  obtain ⟨B, hBpoly, hBnot⟩ :=
    LWE.exists_controlProfile_not_lwe_indistinguishableWithin_fixedZeroNoise
  refine ⟨not_gpvIBE_correct_w_zero T₀ _, ?_, ?_, ⟨B, hBpoly, ?_⟩, not_decisionLWE_fixedZeroNoise,
    advantage_gpvIBEGame_gpvSelfExtractAdv_eq_zero T1 (0 : Fin 2), ?_⟩
  · exact not_gpvIBE_decryptionError_succWithin_w_zero T₀ (fun (_ : Fin 2) _ => 0) (0 : Fin 2)
      (Within := fun _ (_ : Unit) _ => True) (ε := fun _ _ => (1 / 2 : ℝ≥0)) 0 () trivial
      (by norm_num)
  · exact not_gpvIBE_indistinguishableWithin_n_zero Tn0 (0 : Fin 2) (by decide) 0 0 0 (by norm_num)
  · exact hBnot 0 (by norm_num)
  · refine not_gpvIBE_indistinguishableWithin_noiseless T1 (0 : Fin 2) (by decide) ?_ 0 1 0
      (by decide) (by norm_num)
    intro keys hkeys s hs
    have hk : keys = (1, ()) := by simpa [T1] using hkeys
    subst hk
    simpa using hs

/-- Single-row mod-4 strict-PPT LWE distinguisher at `(n = 1, m = 37, w = 8)`: accepts when
`A 0 0 ≡ 0 (mod 4)` and `b 0 ≢ 2 (mod 4)`. Under `η = 1` (`e 0 ∈ {-1, 0, 1}`),
`A 0 0 ≡ 0 (mod 4)` forces `b 0 = A 0 0 * s 0 + e 0 ≡ e 0 ≢ 2 (mod 4)`, giving exact success
probability `1 / 4` in the real game versus `3 / 16` in the random game (advantage `1 / 16`). -/
private def lweFixedMod4Dist : LWE.Distinguisher (fun _ => 1) (fun _ => 37) (fun _ => 8) :=
  fun _ A b => pure (decide ((A 0 0).val % 4 = 0) && !decide ((b 0).val % 4 = 2))

private theorem isPPT_lweFixedMod4Dist : lweFixedMod4Dist.IsPPT := by
  have hword := LWE.computableInPolyTime_augmentedWord
    (n := fun _ => 1) (m := fun _ => 37) (w := fun _ => 8)
  have hpair : ComputableInPolyTime (fun x : LWE.Input (fun _ => 1) (fun _ => 37) (fun _ => 8) =>
      let w := Cslib.Matrix.toBinary (LWE.augmentedMatrix x.matrix x.target)
      (Cslib.Matrix.binaryEntry 2 8 w 0 1, Cslib.Matrix.binaryEntry 2 8 w 0 0))
      (LWE.encInput (fun _ => 1) (fun _ => 37) (fun _ => 8)) (encProd encNat encNat) := by fun_prop
  refine (IsPPTOn.preprocess (by realize_ppt :
      IsPPTOn (encProd encNat encNat) encBool
        (fun p : ℕ × ℕ => pure (decide (p.1 % 4 = 0) && !decide (p.2 % 4 = 2)))) hpair).congr
    fun x => ?_
  have hval (j : ℕ) (hj : j < 2) : Cslib.Matrix.binaryEntry 2 8
      (Cslib.Matrix.toBinary (LWE.augmentedMatrix x.matrix x.target)) 0 j =
      (LWE.augmentedMatrix x.matrix x.target 0 ⟨j, hj⟩).val := by
    rw [← ZMod.val_natCast_of_lt (Cslib.Matrix.binaryEntry_lt 2 8 _ 0 j)]
    exact congrArg ZMod.val (Cslib.Matrix.binaryEntry_toBinary _ 0 ⟨j, hj⟩)
  simp (disch := omega) only [lweFixedMod4Dist, hval, LWE.augmentedMatrix]
  rfl

/-- Negative witness refuting the fixed-parameter `εLWE = 1 / 100` `IndistinguishableWithin`
hypothesis at `(n = 1, m = 37, w = 8, η = 1)` via the strict-PPT single-row mod-4 distinguisher
`lweFixedMod4Dist` (`Pr_real = 1 / 4`, `Pr_rand = 3 / 16`, `advantage = 1 / 16 > 1 / 100`). -/
private example :
    ¬ Game.IndistinguishableWithin
        (fun (DLWE : LWE.Distinguisher (fun _ => 1) (fun _ => 37) (fun _ => 8)) κ =>
          LWE.realGame (PMF.uniformOfFintype (Fin 1 → ZMod (2 ^ 8)))
            (PMF.pi fun _ : Fin 37 => LWE.noiseLaw 8 1) (DLWE κ))
        (fun (DLWE : LWE.Distinguisher (fun _ => 1) (fun _ => 37) (fun _ => 8)) κ =>
          LWE.randomGame (DLWE κ))
        (LWE.WithinLWEControl (fun _ => 1) (fun _ => 37) (fun _ => 8))
        (fun _ _ => (1 / 100 : ℝ≥0)) := by
  obtain ⟨B, -, hB⟩ := exists_withinControlProfile_of_isPPTOn isPPT_lweFixedMod4Dist
  let φ : ZMod (2 ^ 8) →+* ZMod 4 := ZMod.castHom (by decide) (ZMod 4)
  have hφ (z : ZMod (2 ^ 8)) {r : ℕ} (hr : r < 4) : z.val % 4 = r ↔ φ z = (r : ZMod 4) := by
    conv_rhs => rw [← ZMod.natCast_zmod_val z, map_natCast]
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hr]
  have hprojA : (PMF.uniformOfFintype (_root_.Matrix (Fin 37) (Fin 1) (ZMod (2 ^ 8)))).map
      (fun A => φ (A 0 0)) = PMF.uniformOfFintype (ZMod 4) :=
    Probability.PMF.uniformOfFintype_map_addHom
      (⟨⟨fun A => φ (A 0 0), by simp⟩, fun _ _ => by simp⟩ : _root_.Matrix _ _ _ →+ _)
      fun y => ⟨fun i _ => if i = 0 then (y.val : ZMod (2 ^ 8)) else 0, by simp⟩
  have hprojB : (PMF.uniformOfFintype (Fin 37 → ZMod (2 ^ 8))).map (fun b => φ (b 0)) =
      PMF.uniformOfFintype (ZMod 4) :=
    Probability.PMF.uniformOfFintype_map_addHom
      (⟨⟨fun b => φ (b 0), by simp⟩, fun _ _ => by simp⟩ : (Fin 37 → ZMod (2 ^ 8)) →+ _)
      fun y => ⟨fun i => if i = 0 then (y.val : ZMod (2 ^ 8)) else 0, by simp⟩
  have hreal_eq : LWE.realGame (PMF.uniformOfFintype (Fin 1 → ZMod (2 ^ 8)))
      (PMF.pi fun _ : Fin 37 => LWE.noiseLaw 8 1) (lweFixedMod4Dist 0) true = (4 : ℝ≥0∞)⁻¹ := by
    rw [show LWE.realGame (PMF.uniformOfFintype (Fin 1 → ZMod (2 ^ 8)))
        (PMF.pi fun _ : Fin 37 => LWE.noiseLaw 8 1) (lweFixedMod4Dist 0) =
        (PMF.uniformOfFintype (ZMod 4)).map (fun a => decide (a = 0)) by
      simp only [LWE.realGame, LWE.eval_realExperiment, lweFixedMod4Dist, pmf_norm]
      refine (PMF.bind_congr_on_support _ _ _ fun s _ =>
        (PMF.bind_congr_on_support _ _ _ fun e he => ?_).trans (PMF.bind_const _ _)).trans
          (PMF.bind_const _ _)
      obtain ⟨k, hk, hke⟩ := (PMF.mem_support_map_iff _ _ _).mp
        ((PMF.mem_support_pi_iff _ _).mp he 0)
      have hkab := (ProbComp.mem_support_sampleCenteredBinomial_iff 1 k).mp hk
      rw [← hprojA, PMF.map_comp, PMF.map]
      refine PMF.bind_congr_on_support _ _ _ fun A _ => congrArg PMF.pure ?_
      simp only [Function.comp_apply, hφ _ (by decide : 0 < 4), hφ _ (by decide : 2 < 4),
        Nat.cast_zero, Nat.cast_ofNat]
      by_cases h0 : φ (A 0 0) = 0
      · have hne : φ ((A *ᵥ s + e) 0) ≠ 2 := by
          simp only [Pi.add_apply, _root_.Matrix.mulVec, dotProduct, Fin.sum_univ_one, ← hke,
            map_add, map_mul, h0, zero_mul, zero_add, map_intCast]
          rcases (by omega : k = 0 ∨ k = 1 ∨ k = -1) with rfl | rfl | rfl <;> decide
        simp only [h0, decide_true, Bool.true_and, decide_eq_false hne, Bool.not_false]
      · simp [h0], PMF.map_apply, tsum_eq_single (0 : ZMod 4) (fun b hb => by simp [hb])]
    simp [PMF.uniformOfFintype_apply]
  have hrand_eq : LWE.randomGame (lweFixedMod4Dist 0) true =
      (4 : ℝ≥0∞)⁻¹ * (3 * (4 : ℝ≥0∞)⁻¹) := by
    rw [show LWE.randomGame (lweFixedMod4Dist 0) = (PMF.uniformOfFintype (ZMod 4)).bind fun a =>
        (PMF.uniformOfFintype (ZMod 4)).map fun b => decide (a = 0) && !decide (b = 2) by
      simp only [LWE.randomGame, LWE.eval_randomExperiment, lweFixedMod4Dist, ProbComp.eval_pure,
        pmf_norm, hφ _ (by decide : 0 < 4), hφ _ (by decide : 2 < 4), Nat.cast_zero, Nat.cast_ofNat]
      nth_rw 1 [← hprojA]
      rw [PMF.bind_map]
      exact PMF.bind_congr_on_support _ _ _ fun A _ => by
        rw [Function.comp_apply, ← hprojB, PMF.map_comp]
        rfl, PMF.bind_apply, tsum_eq_single (0 : ZMod 4) (fun a ha => by simp [ha]),
      PMF.uniformOfFintype_apply, PMF.map_apply, tsum_fintype]
    simp only [PMF.uniformOfFintype_apply, ZMod.card, Nat.cast_ofNat, decide_true, Bool.true_and,
      Bool.true_eq, Bool.not_eq_true', decide_eq_false_iff_not, ← Finset.sum_filter,
      Finset.sum_const, nsmul_eq_mul,
      show (Finset.univ.filter fun b : ZMod 4 => b ≠ 2).card = 3 by decide]
  refine Game.IndistinguishableWithin.not_of_lt 0 B lweFixedMod4Dist (hB 0) ?_
  rw [← NNReal.coe_lt_coe, Game.coe_advantage, Game.succProbability, Game.succProbability,
    ENNReal.coe_toNNReal_eq_toReal, ENNReal.coe_toNNReal_eq_toReal, hreal_eq, hrand_eq]
  simp [ENNReal.toReal_mul]
  norm_num

/-- Concrete `0`-free-parameter witness for `#13801` item 1: input-reading
`GPVWordAdversaryFamily.IsPPT`, computable `(gpvWordLWEDistinguisher ...).IsPPT`, dyadic LWE
advantage identity/bound against `concreteIBED` via a PPT `BitString.sampleList 36` sampler
(`δ_D = 0`), paired with the negative witness refuting constant `εLWE = 1 / 100` at fixed
`(1, 37, 8, 1)`. -/
private theorem witness_gpvIBE_wordPPT :
    let advFam : GPVWordAdversaryFamily :=
      { choose := fun _ A => do
          let r ← List.take 1 <$>
            ProbOracleComp.query (spec := fun _ : Bool × List Bool => List Bool) (true, A)
          return ⟨A, false, true, A ++ r⟩
        guess := fun _ st ct => pure (st.headD false ^^ ct.headD false) }
    let D_prog : ℕ → ProbComp (List ℤ) := fun _ =>
      (fun bs : List Bool => bs.map fun b => if b then (1 : ℤ) else 0) <$> BitString.sampleList 36
    let q₁ : ℕ → ℕ := fun _ => 1
    let advT0 := (advFam.atParam 0).toTyped 1 36 8 (gpvEncodePre 36) (gpvEncodeSyndrome 1 8)
    advFam.IsPPT ∧
      (gpvWordLWEDistinguisher (fun _ => 1) (fun _ => 36) (fun _ => 8) D_prog q₁ advFam).IsPPT ∧
      (ProbComp.eval (D_prog 0)).map (gpvVecOfList 36) = concreteIBED ∧
      ((q₁ 0 + 1 : ℝ≥0) / Probability.dyadicSize (q₁ 0 + 1)) *
          gpvIBELWEProb 1 1 concreteIBED advT0 =
        LWE.advantage (PMF.uniformOfFintype (Fin 1 → ZMod (2 ^ 8)))
          (PMF.pi fun _ : Fin 37 => LWE.noiseLaw 8 1)
          (gpvWordLWEDistinguisher (fun _ => 1) (fun _ => 36) (fun _ => 8) D_prog q₁ advFam 0) ∧
      ((q₁ 0 + 1 : ℕ) : ℝ≥0) * gpvIBELWEProb 1 1 concreteIBED advT0 ≤
        2 * ((q₁ 0 + 2 : ℕ) : ℝ≥0) * LWE.advantage (PMF.uniformOfFintype (Fin 1 → ZMod (2 ^ 8)))
          (PMF.pi fun _ : Fin 37 => LWE.noiseLaw 8 1)
          (gpvWordLWEDistinguisher (fun _ => 1) (fun _ => 36) (fun _ => 8) D_prog q₁ advFam 0) := by
  let advFam : GPVWordAdversaryFamily :=
    { choose := fun _ A => do
        let r ← List.take 1 <$>
          ProbOracleComp.query (spec := fun _ : Bool × List Bool => List Bool) (true, A)
        return ⟨A, false, true, A ++ r⟩
      guess := fun _ st ct => pure (st.headD false ^^ ct.headD false) }
  let D_prog : ℕ → ProbComp (List ℤ) := fun _ =>
    (fun bs : List Bool => bs.map fun b => if b then (1 : ℤ) else 0) <$> BitString.sampleList 36
  have hadv_ppt : advFam.IsPPT := by
    refine ⟨?_, ?_⟩ <;> dsimp only [advFam] <;> realize_ppt
  have hD_ppt : IsPPTOn encUnary (encList encIntBin) D_prog := by
    dsimp only [D_prog]; realize_ppt
  have hconst_poly (k : ℕ) : ComputableInPolyTime (fun _ : ℕ => k) encUnary encUnary := by
    fun_prop
  have hLWE_ppt := isPPT_gpvWordLWEDistinguisher
    (hconst_poly 1) (hconst_poly 36) (hconst_poly 8) (hconst_poly 1) hD_ppt hadv_ppt
  have hD_eq : (ProbComp.eval (D_prog 0)).map (gpvVecOfList 36) = concreteIBED := by
    simp only [D_prog, ProbComp.eval_map, BitString.eval_sampleList, BitString.uniformList,
      PMF.map_comp, Function.comp_def, concreteIBED]
    refine congrArg (PMF.map · (PMF.uniformOfFintype (Fin 36 → Bool)))
      (funext fun b => funext fun i => ?_)
    have hi : i.val < (List.ofFn b).length := by simp
    simp only [gpvVecOfList, concreteIBEBitVec, List.getD_eq_getElem?_getD,
      List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem_ofFn, Option.map_some,
      Option.getD_some]
    cases b i <;> rfl
  exact ⟨hadv_ppt, hLWE_ppt, hD_eq,
    hD_eq ▸ gpvIBELWEProb_eq_dyadic_mul_advantage (fun _ => 1) (fun _ => 36) (fun _ => 8)
      (fun _ => 1) (fun _ => 1) D_prog advFam 0,
    hD_eq ▸ mul_gpvIBELWEProb_le_advantage (fun _ => 1) (fun _ => 36) (fun _ => 8)
      (fun _ => 1) (fun _ => 1) D_prog advFam 0⟩

private def regevSchedN (κ : ℕ) : ℕ := κ + 1
private def regevSchedW (κ : ℕ) : ℕ := 16 + 8 * Nat.log 2 (κ + 2)
private def regevSchedM (κ : ℕ) : ℕ := 2 * regevSchedN κ * regevSchedW κ + 2 * κ

/-- Positive witness exercising `exists_controlProfile_gpvIBE_advantage_le_of_lweControlWithin` on a
growing polynomial-modulus schedule (`n κ = κ + 1`, `w κ = 16 + 8 * Nat.log 2 (κ + 2)`,
`m κ = 2 * n κ * w κ + 2 * κ`, `η κ = κ + 1`), hoisting `∃ B` (with certified `WithinLWEControl`)
ahead of a profile-dependent `εLWE : ℕ → ControlProfile → ℝ≥0` (concrete trapdoor discharge lives
in `GPVSamplePre.lean`). -/
private example
    {Trapdoor : ℕ → Type}
    (T : ∀ κ, GPVTrapdoor (regevSchedN κ) (regevSchedM κ) (regevSchedW κ) (Trapdoor κ))
    {ε_keyGen ε_pre ε_syn : ℕ → ℝ≥0} :
    let advFam : GPVWordAdversaryFamily :=
      { choose := fun _ A => do
          let r ← List.take 1 <$>
            ProbOracleComp.query (spec := fun _ : Bool × List Bool => List Bool) (true, A)
          return ⟨A, false, true, A ++ r⟩
        guess := fun _ st ct => pure (st.headD false ^^ ct.headD false) }
    let D_prog : ℕ → ProbComp (List ℤ) := fun κ =>
      (fun bs : List Bool => bs.map fun b => if b then (1 : ℤ) else 0) <$>
        BitString.sampleList (regevSchedM κ)
    let D : ∀ κ, PMF (Fin (regevSchedM κ) → ℤ) :=
      fun κ => (ProbComp.eval (D_prog κ)).map (gpvVecOfList (regevSchedM κ))
    (∀ κ, CloseTo ((ProbComp.eval (T κ).trapGen).map Prod.fst)
      (PMF.uniformOfFintype
        (_root_.Matrix (Fin (regevSchedM κ)) (Fin (regevSchedN κ)) (ZMod (2 ^ regevSchedW κ))))
      (ε_keyGen κ)) →
    (∀ κ, ∀ keys ∈ (ProbComp.eval (T κ).trapGen).support,
      ∀ u ∈ (gpvSyndromeDist (w := regevSchedW κ) (D κ) keys.1).support,
        CloseTo (ProbComp.eval ((T κ).samplePre keys.2 u))
          (gpvCondPre (w := regevSchedW κ) (D κ) keys.1 u) (ε_pre κ)) →
    (∀ κ, CloseTo
      ((PMF.uniformOfFintype (_root_.Matrix (Fin (regevSchedM κ)) (Fin (regevSchedN κ))
          (ZMod (2 ^ regevSchedW κ)))).bind
        fun A => (PMF.uniformOfFintype (Fin (regevSchedN κ) → ZMod (2 ^ regevSchedW κ))).map
          (A, ·))
      ((PMF.uniformOfFintype (_root_.Matrix (Fin (regevSchedM κ)) (Fin (regevSchedN κ))
          (ZMod (2 ^ regevSchedW κ)))).bind
        fun A => (gpvSyndromeDist (w := regevSchedW κ) (D κ) A).map (A, ·)) (ε_syn κ)) →
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      (∀ κ, LWE.WithinLWEControl regevSchedN (fun κ => regevSchedM κ + 1) regevSchedW κ B
        (gpvWordLWEDistinguisher regevSchedN regevSchedM regevSchedW D_prog (fun _ => 1) advFam)) ∧
      ∀ {εLWE : ℕ → ControlProfile → ℝ≥0},
        Game.IndistinguishableWithin
          (fun (DLWE : LWE.Distinguisher regevSchedN (fun κ => regevSchedM κ + 1) regevSchedW) κ =>
            LWE.realGame (PMF.uniformOfFintype (Fin (regevSchedN κ) → ZMod (2 ^ regevSchedW κ)))
              (PMF.pi fun _ : Fin (regevSchedM κ + 1) => LWE.noiseLaw (regevSchedW κ) (κ + 1))
              (DLWE κ))
          (fun (DLWE : LWE.Distinguisher regevSchedN (fun κ => regevSchedM κ + 1) regevSchedW) κ =>
            LWE.randomGame (DLWE κ))
          (LWE.WithinLWEControl regevSchedN (fun κ => regevSchedM κ + 1) regevSchedW) εLWE →
        ∀ κ,
          Game.advantage
              (gpvIBEGame (T κ) (κ + 1) ((advFam.atParam κ).toTyped (regevSchedN κ) (regevSchedM κ)
                (regevSchedW κ) (gpvEncodePre (regevSchedM κ))
                (gpvEncodeSyndrome (regevSchedN κ) (regevSchedW κ))) false)
              (gpvIBEGame (T κ) (κ + 1) ((advFam.atParam κ).toTyped (regevSchedN κ) (regevSchedM κ)
                (regevSchedW κ) (gpvEncodePre (regevSchedM κ))
                (gpvEncodeSyndrome (regevSchedN κ) (regevSchedW κ))) true) ≤
            2 * ε_keyGen κ + 2 * ((1 + 0 : ℕ) : ℝ≥0) * ε_pre κ +
              2 * ((2 * 1 + 0 + 2 : ℕ) : ℝ≥0) * ε_syn κ +
              4 * ((1 + 1 : ℕ) : ℝ≥0) * ((1 + 0 : ℕ) : ℝ≥0) * 0 +
              4 * ((1 + 2 : ℕ) : ℝ≥0) * εLWE κ B := by
  intro advFam D_prog D hkey hpre hsyn
  have hn : ComputableInPolyTime regevSchedN encUnary encUnary := by unfold regevSchedN; fun_prop
  have hw : ComputableInPolyTime regevSchedW encUnary encUnary := by unfold regevSchedW; fun_prop
  have hm : ComputableInPolyTime regevSchedM encUnary encUnary := by unfold regevSchedM; fun_prop
  have hadv_ppt : advFam.IsPPT := by
    refine ⟨?_, ?_⟩ <;> dsimp only [advFam] <;> realize_ppt
  have hD_ppt : IsPPTOn encUnary (encList encIntBin) D_prog := by
    dsimp only [D_prog]; realize_ppt
  have hqb : ∀ κ : ℕ, ((advFam.atParam κ).toTyped (regevSchedN κ) (regevSchedM κ) (regevSchedW κ)
      (gpvEncodePre (regevSchedM κ))
      (gpvEncodeSyndrome (regevSchedN κ) (regevSchedW κ))).QueryBounded 1 0 := fun κ =>
    ⟨fun A => ProbOracleComp.IsQueryBounded.simulate (fun ⟨isH, _⟩ => by
        cases isH <;> exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
          (ProbOracleComp.IsQueryBounded.query _)) (by
      simpa only [advFam, GPVWordAdversaryFamily.atParam, Nat.add_zero] using
        ((OracleComp.isCostBounded_map_iff _ _ _).mpr
          (ProbOracleComp.isCostBounded_query (fun _ => 1)
            (true, Cslib.Matrix.toBinary A))).bind fun _ => .pure _ 0),
     fun _ _ => ProbOracleComp.IsQueryBounded.simulate (fun ⟨isH, _⟩ => by
        cases isH <;> exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
          (ProbOracleComp.IsQueryBounded.query _)) (.pure _ 0)⟩
  exact exists_controlProfile_gpvIBE_advantage_le_of_lweControlWithin (η := fun κ => κ + 1)
    T D D_prog advFam hn hm hw (by fun_prop) hD_ppt hadv_ppt hqb hkey hpre hsyn
    (fun _ => CloseTo.refl _)

/-- Hypothesis-threaded typecheck regression witness exercising
`gpvIBE_negligible_of_decisionLWE` on a `κ`-dependent
`Trapdoor κ := GPVMPTrapdoorData (κ + 1) (κ + 1) 8` family via `gpvMPTrapdoorIdeal`; the six
statistical-distance and negligibility premises (`hkey`, `hpre`, `hsyn`, `Negligible ε_keyGen`,
`Negligible ε_pre`, `Negligible ε_syn`) are threaded as hypotheses here (see
`CslibFrontier.Crypto.Computational.GPVIBE.MP12Concrete` for concrete MP12 discharge). -/
private theorem witness_gpvIBE_decisionLWE_trapdoor_family
    {η : ℕ → ℕ} {ε_keyGen ε_pre ε_syn : ℕ → ℝ≥0} :
    let T : ∀ κ, GPVTrapdoor (κ + 1) (κ + 1 + (κ + 1) * 8) 8
        (LWE.Trapdoor.GPVMPTrapdoorData (κ + 1) (κ + 1) 8) :=
      fun κ => LWE.Trapdoor.gpvMPTrapdoorIdeal (κ + 1) (κ + 1) 8 1
        (max 1 ((κ + 1) * 8)) 1 Nat.one_pos 1 Real.zero_lt_one
    let D_prog : ℕ → ProbComp (List ℤ) := fun κ =>
      (fun bs : List Bool => bs.map fun b => if b then (1 : ℤ) else 0) <$>
        BitString.sampleList (κ + 1 + (κ + 1) * 8)
    (∀ κ, CloseTo ((ProbComp.eval (T κ).trapGen).map Prod.fst)
      (PMF.uniformOfFintype
        (_root_.Matrix (Fin (κ + 1 + (κ + 1) * 8)) (Fin (κ + 1)) (ZMod (2 ^ 8))))
      (ε_keyGen κ)) →
    (∀ κ, ∀ keys ∈ (ProbComp.eval (T κ).trapGen).support,
      ∀ u ∈ (gpvSyndromeDist
        ((ProbComp.eval (D_prog κ)).map (gpvVecOfList (κ + 1 + (κ + 1) * 8))) keys.1).support,
        CloseTo (ProbComp.eval ((T κ).samplePre keys.2 u))
          (gpvCondPre ((ProbComp.eval (D_prog κ)).map (gpvVecOfList (κ + 1 + (κ + 1) * 8)))
            keys.1 u) (ε_pre κ)) →
    (∀ κ, CloseTo
      ((PMF.uniformOfFintype
          (_root_.Matrix (Fin (κ + 1 + (κ + 1) * 8)) (Fin (κ + 1)) (ZMod (2 ^ 8)))).bind
        fun A => (PMF.uniformOfFintype (Fin (κ + 1) → ZMod (2 ^ 8))).map (A, ·))
      ((PMF.uniformOfFintype
          (_root_.Matrix (Fin (κ + 1 + (κ + 1) * 8)) (Fin (κ + 1)) (ZMod (2 ^ 8)))).bind
        fun A => (gpvSyndromeDist
          ((ProbComp.eval (D_prog κ)).map (gpvVecOfList (κ + 1 + (κ + 1) * 8))) A).map (A, ·))
      (ε_syn κ)) →
    Negligible ε_keyGen → Negligible ε_pre → Negligible ε_syn →
    DecisionLWE (fun κ => κ + 1) (fun κ => κ + 1 + (κ + 1) * 8 + 1) (fun _ => 8)
      (fun κ => LWE.noiseLaw 8 (η κ)) →
    ∀ adv : GPVWordAdversaryFamily, adv.IsPPT →
      Negligible fun κ =>
        Game.advantage
          (gpvIBEGame (T κ) (η κ) ((adv.atParam κ).toTyped (κ + 1) (κ + 1 + (κ + 1) * 8) 8
            (gpvEncodePre (κ + 1 + (κ + 1) * 8)) (gpvEncodeSyndrome (κ + 1) 8)) false)
          (gpvIBEGame (T κ) (η κ) ((adv.atParam κ).toTyped (κ + 1) (κ + 1 + (κ + 1) * 8) 8
            (gpvEncodePre (κ + 1 + (κ + 1) * 8)) (gpvEncodeSyndrome (κ + 1) 8)) true) := by
  intro T D_prog hkey hpre hsyn hkey_neg hpre_neg hsyn_neg hLWE
  exact gpvIBE_negligible_of_decisionLWE T
    (fun κ => (ProbComp.eval (D_prog κ)).map (gpvVecOfList (κ + 1 + (κ + 1) * 8))) D_prog
    (by fun_prop) (by fun_prop) (by fun_prop) (by dsimp only [D_prog]; realize_ppt)
    hkey hpre hsyn (fun _ => CloseTo.refl _) hkey_neg hpre_neg hsyn_neg negligible_zero hLWE

end Concrete

end CslibFrontierTests.GPVIBE
