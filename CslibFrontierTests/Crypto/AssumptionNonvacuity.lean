/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Crypto.Computational.Commitment.Basic
import CslibFrontier.Crypto.Computational.CompositeResiduosity
import CslibFrontier.Crypto.Computational.CompositeResiduosity.Nonuniform
import CslibFrontier.Crypto.Computational.DiffieHellman
import CslibFrontier.Crypto.Computational.DiffieHellman.Decodable
import CslibFrontier.Crypto.Computational.DiffieHellman.GapCDH.Assumption
import CslibFrontier.Crypto.Computational.DiffieHellman.MultiDDH
import CslibFrontier.Crypto.Computational.Encryption.CCA
import CslibFrontier.Crypto.Computational.OneWay.Weak
import CslibFrontier.Crypto.Computational.PseudorandomFunction
import CslibFrontier.Crypto.Computational.PseudorandomFunction.CircuitLowerBound
import CslibFrontier.Crypto.Computational.PseudorandomFunction.PrefixFree
import CslibFrontier.Crypto.Computational.PseudorandomPermutation
import CslibFrontier.Crypto.Computational.QuadraticResiduosity.Nonuniform
import CslibFrontier.Crypto.Computational.RabinFactoring
import CslibFrontier.Crypto.Computational.RSAAttacks
import CslibFrontier.Crypto.Computational.RSAUnitInversion
import CslibFrontier.Crypto.Computational.StrongRSA
import CslibFrontier.Crypto.Computational.WeakPRF
import CslibFrontier.Crypto.Primitives.PRG.Game
import CslibFrontier.Crypto.Protocols.OT.BaseOT.Sampled
import CslibFrontier.Crypto.Protocols.OT.BaseOTFromKEM.Uniform
import CslibFrontier.Crypto.Protocols.VOLE.GilboaBaseVOLE.UniformForward
import CslibFrontier.Crypto.Protocols.VOLE.GilboaBaseVOLE.UniformReverse
import CslibFrontier.Crypto.Protocols.VOLE.SPVOLE.Uniform
import CslibFrontier.Crypto.Protocols.VOLE.SilentVOLE.UniformBase
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.Product
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.RealizePPT
import CslibFrontierTests.Crypto.PrimeOrderGroupFixture

/-!
# The group, encryption and pseudorandom-function assumptions are not vacuous

Each security definition below fails for an obviously insecure instance, so none of them holds
for every candidate. The negative instances for one-way functions, symmetric IND-CPA,
pseudorandom generators, hard-core predicates and zero-knowledge assumptions are elsewhere.

* **Discrete logarithm, CDH, Gap-CDH, DDH and Multi-DDH.** For every prime-order group family `F`
  and every fixed description `d`, the constant setup `fun _ => PMF.pure d` satisfies none of
  `F.DiscreteLog`, `F.CDH`, `F.WordCDH`, `F.DDH`, `F.SingleSecretMultiDDH _ (fun _ => 1)` and
  `F.MultiDDH _ (fun _ => 1) (fun _ => 1)` (nor `F.GapCDH` when `F` is a
  `DecodablePrimeOrderGroupFamily`). Guessing the exponent `0` solves the discrete logarithm with
  probability `1 / q`. Testing whether the first and third elements are both the identity has
  advantage `1 / q - 1 / q²` against DDH; testing whether the single-pair Multi-DDH tuple is all
  identity has advantage `1 / q² - 1 / q³`. These are constant because the group does not grow with
  the security parameter.
* **IND-CPA and IND-CCA2.** Sending the plaintext bit as the ciphertext is neither `INDCPA` nor
  `INDCCA2`: copying the ciphertext guesses the challenge bit with advantage `1`.
* **Pseudorandom functions, weak PRFs, Boolean PRFs and block ciphers (PRP / strong PRP).** The
  family answering every query with zeros of the declared width is not a
  `PseudorandomFunctionOver` on `n`-bit inputs, for any output length that is positive at positive
  parameters: asking for the first answer bit at the zero word has advantage `1 / 2` at every
  positive parameter. At equal input and output lengths it is neither a `PseudorandomFunction` nor
  a `WeakPseudorandomFunction`, and the constant-false ensemble is not a `BooleanPRF`. The identity
  block cipher `idBlockCipher` is neither a `BlockCipher.PRP` nor a `BlockCipher.StrongPRP`.
* **Weak one-way functions and commitment hiding.** The identity function fails `WeakOneWayAt`
  for every eventually positive failure threshold `α`, and committing to a message in the clear
  fails both `CommitmentScheme.ComputationalHiding` and `CommitmentScheme.StatisticalHiding`.
* **Factoring, Rabin, quadratic residuosity, composite residuosity, and RSA.** For every fixed
  composite modulus `N = p * q` (`1 < p`, `1 < q`), outputting `(p, q)` solves
  `modulusFactoringGame` with probability `1`, so `ModulusFactoringHard` fails for
  `fun _ => PMF.pure (p * q)`. By the factoring-hierarchy reductions, `FactoringHard`,
  `RabinOneWay`, `QuadraticResiduosityHard`, `DCR`, `TotientHard`, `RSAKeyRecoveryHard`, and
  `RSAOneWay` all fail for a fixed modulus or key descriptor `fun _ => PMF.pure d`.
  `RSAUnitOneWay` fails for a fixed key descriptor too: decrypting with its private exponent
  always wins.
* **Strong RSA.** For a fixed modulus `N` and a fixed unit base `g`, `StrongRSA` fails for
  `fun _ => PMF.pure ⟨N, g⟩`: Euler's theorem gives the order multiple `φ(N)`, and the adversary
  of `not_strongRSA_of_orderMultiple` wins with probability `1`.
* **Oblivious-KEM Base-OT and sampled-input Base-OT assumptions.** A family whose honest public
  key is `[true]` while its oblivious public key is `[false]` fails
  `ObliviousKEMFamily.ObliviousPkInd` with advantage `1`, and well-formed `(n + 1)`-bit families
  whose encapsulated key equals either the oblivious seed or the ciphertext fail
  `ObliviousKEMFamily.ObliviousEncapsInd` with advantage `1 / 2`. Leaky `BaseOTFamily` instances
  exposing choice bit `0` in `senderTranscript` or the unchosen message `m 0 true` in
  `receiverTranscript` fail `BaseOTFamily.SampledOTSenderInd` and `BaseOTFamily.SampledOTRecvInd`
  with advantage `1 / 2`.
* **Reverse-Gilboa randomized-block Base-OT assumptions.** A 1-instance `ZMod 2` scheme leaking
  the choice bit in `senderTranscript` and the unchosen message in `receiverTranscript` fails
  `RevGilboaVOLEFamily.BlockOTSenderInd` and `RevGilboaVOLEFamily.BlockOTRecvInd` with advantage
  `≥ 1 / 4` for `n ≥ 1`.
* **Randomized-input Base-OT and Forward-Gilboa PRG assumptions.** A 1-instance `ZMod 2` scheme
  leaking the choice bit in `senderTranscript` and the unchosen message in `receiverTranscript`
  fails `BaseOTFamily.RandSeedOTSenderInd` and `BaseOTFamily.RandSeedOTRecvInd` with advantage
  `1 / 2`. A constant-zero `GilboaVOLEFamily` on `bitVecRingFamily` with `t n = 1` fails
  `GilboaVOLEFamily.WordPRGSecure` with advantage `1 - 2^{-(n + 1)} ≥ 1 / 2` against a uniform
  strict-PPT word distinguisher testing equality with `List.replicate (n + 1) false`.
* **SPVOLE randomized-root level-sum Base-OT assumptions.** A 1-instance `BitString n` scheme
  leaking the choice bit in `senderTranscript` and bit `0` of the unchosen message in
  `receiverTranscript` fails `SPVOLEFamily.LevelSumOTSenderInd` and
  `SPVOLEFamily.LevelSumOTRecvInd` with advantage `1 / 2`.
* **Ring dual-LPN assumption.** An all-zero 1-block `RegularRingCode` on `bitVecRingFamilyOf id`
  fails `RegularRingCode.RingDualLPN` with advantage `1 / 2` at every positive security parameter.
-/

namespace CslibFrontierTests.Crypto.AssumptionNonvacuity

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.PrimeOrderGroupFamily
  CslibFrontierTests.Crypto.PrimeOrderGroupFixture Turing.MultiTapeTM
open scoped NNReal ENNReal

variable (F : PrimeOrderGroupFamily) (d : F.Desc)

/-! ### Discrete logarithm and CDH -/

/-- **The discrete-logarithm assumption fails for a fixed group.** -/
theorem not_discreteLog_const : ¬ F.DiscreteLog fun _ => PMF.pure d := by
  intro h
  have hneg := h (guessZero F) (guessZero_isPPT F)
  simp only [succProbability_discreteLogGame_guessZero] at hneg
  exact not_negligible_const (inv_ne_zero (Nat.cast_ne_zero.mpr (F.prime_order d).ne_zero)) hneg

/-- **CDH fails for a fixed group**, since it implies the discrete-logarithm assumption. -/
theorem not_cdh_const : ¬ F.CDH fun _ => PMF.pure d :=
  fun h => not_discreteLog_const F d h.discreteLog

/-- **Word-level CDH fails for a fixed group**, since it implies CDH. -/
theorem not_wordCDH_const : ¬ F.WordCDH fun _ => PMF.pure d :=
  fun h => not_cdh_const F d h.cdh

/-- **Gap-CDH fails for a fixed decodable group**, since it implies word-level CDH. -/
theorem not_gapCDH_const (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) :
    ¬ F.GapCDH fun _ => PMF.pure d :=
  fun h => not_wordCDH_const F.toPrimeOrderGroupFamily d h.wordCDH

/-! ### DDH -/

-- `identityTest`, its experiment/game acceptance probabilities (`1 / q` and `1 / q²`), and
-- `not_ddh_const` are exported by `CslibFrontierTests.Crypto.PrimeOrderGroupFixture`.
example (n : ℕ) :
    Game.succProbability (ProbComp.eval
      (ddhRealExperiment (F.order d) (F.generator d) (identityTest F n d))) =
      (F.order d : ℝ≥0)⁻¹ ∧
    Game.succProbability (ProbComp.eval
      (ddhRandomExperiment (F.order d) (F.generator d) (identityTest F n d))) =
      (F.order d : ℝ≥0)⁻¹ ^ 2 ∧
    ¬ F.DDH (fun _ => PMF.pure d) :=
  ⟨succProbability_ddhRealExperiment_identityTest F d n,
   succProbability_ddhRandomExperiment_identityTest F d n,
   not_ddh_const F d⟩

/-! ### IND-CPA and IND-CCA2 -/

/-- The empty key pair. -/
noncomputable def emptyKeys : ℕ → ProbComp (List Bool × List Bool) := fun _ => pure ([], [])

/-- Send the plaintext bit as the ciphertext. -/
noncomputable def plaintext : ℕ → List Bool → Bool → ProbComp (List Bool) := fun _ _ b => pure [b]

/-- Challenge with `false` and `true`, and output the ciphertext's bit. -/
noncomputable def copyCiphertext : Encryption.Adversary where
  choose _ _ := pure { msg₀ := false, msg₁ := true, state := [] }
  guess _ _ c := pure (c.headD false)

theorem copyCiphertext_isPPT : copyCiphertext.IsPPT where
  choose := (ComputableInPolyTime.const _).isPPTOn
  guess := by
    unfold copyCiphertext
    ppt

/-- Copying the ciphertext recovers the challenge bit. -/
theorem eval_game_copyCiphertext (bit : Bool) (n : ℕ) :
    ProbComp.eval (Encryption.game emptyKeys plaintext copyCiphertext bit n) = PMF.pure bit := by
  cases bit <;>
    simp [Encryption.game, Encryption.gameOn, emptyKeys, plaintext, copyCiphertext]

/-- **Sending the plaintext is not IND-CPA.** -/
theorem not_indcpa_plaintext : ¬ Encryption.INDCPA emptyKeys plaintext := by
  intro h
  have hneg := h copyCiphertext copyCiphertext_isPPT
  simp only [eval_game_copyCiphertext] at hneg
  refine not_negligible_const ?_ hneg
  simp [Game.advantage, Game.succProbability]

/-- **Sending the plaintext is not IND-CCA2**, for any decryption, since IND-CCA2 implies
IND-CPA. -/
theorem not_indcca2_plaintext (decrypt : ℕ → List Bool → List Bool → Option Bool) :
    ¬ Encryption.INDCCA2 emptyKeys plaintext decrypt :=
  fun h => not_indcpa_plaintext h.indcpa

/-! ### Pseudorandom functions -/

/-- The all-zero family with `outLen m`-bit answers: every `m`-bit query gets the zero word of
`outLen m` bits. -/
def zeroFamily (outLen : ℕ → ℕ) : List Bool → List Bool → List Bool :=
  fun _ query => List.replicate (outLen query.length) false

/-- Query the zero word and accept when the first answer bit is `false`. -/
noncomputable def firstBitZero : OracleDistinguisher := fun n _ => do
  let reply ← List.take n <$> ProbOracleComp.query ((), List.replicate n false)
  return !(reply.headD true)

theorem firstBitZero_isOraclePPT : IsOraclePPT encBool firstBitZero := by
  have hq : ComputableInPolyTime (fun p : ℕ × List Bool => List.replicate p.1 false)
      (encProd encUnary encBits) encBits := by
    polytime
  have hlim : ComputableInPolyTime (fun p : ℕ × List Bool => p.1)
      (encProd encUnary encBits) encUnary := by
    fun_prop
  have hout : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => !(p.2.headD true))
      (encProd (encProd encUnary encBits) encBits) encBool := by
    polytime
  unfold firstBitZero
  exact ((IsOraclePPTOn.query_take () hq hlim).bind_with hout.isOraclePPTOn).isOraclePPT

theorem eval_prfRealGame_firstBitZero {outLen : ℕ → ℕ} (hout : ∀ n, 0 < outLen (n + 1))
    (n : ℕ) :
    ProbComp.eval (prfRealGame id (zeroFamily outLen) firstBitZero (n + 1)) =
      PMF.pure true := by
  obtain ⟨m, hm⟩ : ∃ m, outLen (n + 1) = m + 1 := ⟨outLen (n + 1) - 1, by have := hout n; omega⟩
  simp only [prfRealGame, id_eq, ProbOracleComp.run, firstBitZero, zeroFamily, prfOracle,
    List.length_cons, List.length_replicate, ↓reduceIte, hm, List.replicate_succ,
    List.headD_eq_head?_getD,
    bind_pure_comp, Functor.map_map, OracleComp.interpret_map, ProbOracleComp.interpret_query,
    map_pure, List.take_succ_cons, List.head?_cons, Option.getD_some, ProbComp.eval_map,
    BitString.eval_sampleList]
  exact PMF.map_const _ _

theorem eval_prfIdealGame_firstBitZero {outLen : ℕ → ℕ} (hout : ∀ n, 0 < outLen (n + 1))
    (n : ℕ) :
    ProbComp.eval (prfIdealGame id outLen firstBitZero (n + 1)) =
      PMF.uniformOfFintype Bool := by
  have hhead (word : BitString (outLen (n + 1))) :
      (List.take (n + 1) (List.ofFn word)).headD true = word ⟨0, hout n⟩ := by
    rw [List.headD_eq_head?_getD, List.head?_take, List.head?_eq_getElem?, List.getElem?_ofFn]
    simp [hout n]
  simp only [prfIdealGame, id_eq, ProbOracleComp.run, firstBitZero, randomFunctionOracle,
    bind_pure_comp, Functor.map_map, OracleComp.interpret_map, ProbOracleComp.interpret_query,
    List.length_replicate, ↓reduceIte, map_pure, hhead, ProbComp.eval_map,
    ProbComp.eval_uniform]
  have h1 : (PMF.uniformOfFintype (BitString (n + 1) → BitString (outLen (n + 1)))).map
      (fun table => table (BitString.ofList (n + 1) (List.replicate (n + 1) false))) =
        PMF.uniformOfFintype (BitString (outLen (n + 1))) := by
    rw [← Cslib.Probability.PMF.pi_uniformOfFintype, Cslib.Probability.PMF.pi_map_eval]
  have h2 : (PMF.uniformOfFintype (BitString (outLen (n + 1)))).map
      (fun word => word ⟨0, hout n⟩) = PMF.uniformOfFintype Bool := by
    rw [← Cslib.Probability.PMF.pi_uniformOfFintype, Cslib.Probability.PMF.pi_map_eval]
  rw [← Cslib.Probability.PMF.uniformOfFintype_map_equiv Bool.involutive_not.toPerm, ← h2, ← h1,
    PMF.map_comp, PMF.map_comp]
  rfl

private theorem not_negligible_advantage_firstBitZero {outLen : ℕ → ℕ}
    (hout : ∀ n, 0 < outLen (n + 1)) :
    ¬ Negligible (fun n => Game.advantage
      (ProbComp.eval (prfRealGame id (zeroFamily outLen) firstBitZero n))
      (ProbComp.eval (prfIdealGame id outLen firstBitZero n))) := by
  intro hneg
  have hshift : Negligible fun n => Game.advantage
      (ProbComp.eval (prfRealGame id (zeroFamily outLen) firstBitZero (n + 1)))
      (ProbComp.eval (prfIdealGame id outLen firstBitZero (n + 1))) :=
    hneg.shift 1
  simp only [eval_prfRealGame_firstBitZero hout, eval_prfIdealGame_firstBitZero hout]
    at hshift
  refine not_negligible_const ?_ hshift
  norm_num [Game.advantage, Game.succProbability, PMF.uniformOfFintype_apply,
    ENNReal.toNNReal_ofNat]

/-- **The all-zero family is not a pseudorandom function over `n`-bit inputs**, for any output
length that is positive at positive parameters: at every positive parameter the real experiment
always accepts and the ideal one accepts with probability `1 / 2`. -/
theorem not_pseudorandomFunctionOver_zeroFamily {outLen : ℕ → ℕ}
    (hout : ∀ n, 0 < outLen (n + 1)) :
    ¬ PseudorandomFunctionOver id outLen (zeroFamily outLen) :=
  fun h => not_negligible_advantage_firstBitZero hout
    (h.secure firstBitZero firstBitZero_isOraclePPT)

/-- **The all-zero family is not a pseudorandom function.** `PseudorandomFunction` is the case
`inLen = outLen = id` of `PseudorandomFunctionOver`, where the attack above applies. -/
theorem not_pseudorandomFunction_zeroFamily : ¬ PseudorandomFunction (zeroFamily id) :=
  not_pseudorandomFunctionOver_zeroFamily Nat.succ_pos

/-- The same one-query test refutes prefix-free PRF security on the domain of `n`-bit words.
Its query is nonempty at every positive parameter, where its advantage is `1 / 2`. -/
theorem not_prefixFreePseudorandomFunctionOn_zeroFamily :
    ¬ PrefixFreePseudorandomFunctionOn (fun n word => word.length == id n) id (zeroFamily id) := by
  intro h
  have hpf : IsPrefixFreeOraclePPT (fun n word => word.length == id n) id firstBitZero := by
    refine ⟨firstBitZero_isOraclePPT, fun n => isPrefixFreeOn_of_fixedLength ?_ _⟩
    intro u v hu hv
    exact (beq_iff_eq.mp hu).trans (beq_iff_eq.mp hv).symm
  apply not_negligible_advantage_firstBitZero (outLen := id) Nat.succ_pos
  simpa only [eval_prfRealGameOn_length_eq, eval_prfIdealGameOn_length_eq] using
    h.secure firstBitZero hpf

/-! ### Factoring, Rabin, quadratic residuosity, composite residuosity, and RSA -/

/-- A generator returning a prime has no valid factoring challenge. -/
theorem not_compositeFactoringHard_const_prime :
    ¬ CompositeFactoringHard (fun _ => PMF.pure 2) := by
  intro h
  obtain ⟨a, b, ha, hb, hab⟩ := h.1 0 2 (by simp)
  have hfour := Nat.mul_le_mul (show 2 ≤ a from ha) (show 2 ≤ b from hb)
  omega

/-- Always return the fixed factor pair `(p, q)`. -/
def constFactors (p q : ℕ) : ℕ → ℕ → ProbComp (ℕ × ℕ) :=
  fun _ _ => pure (p, q)

theorem constFactors_isPPT (p q : ℕ) :
    IsPPTOn (encProd encUnary encNat) (encProd encNat encNat)
      (fun input => constFactors p q input.1 input.2) :=
  (ComputableInPolyTime.const (p, q)).isPPTOn

theorem eval_modulusFactoringGame_constFactors {p q : ℕ} (hp : 1 < p) (hq : 1 < q) (n : ℕ) :
    modulusFactoringGame (fun _ => PMF.pure (p * q)) (constFactors p q) n = PMF.pure true := by
  simp [modulusFactoringGame, constFactors, hp, hq]

/-- **Integer factoring fails for a fixed composite modulus `p * q`.** -/
theorem not_modulusFactoringHard_const {p q : ℕ} (hp : 1 < p) (hq : 1 < q) :
    ¬ ModulusFactoringHard (fun _ => PMF.pure (p * q)) := by
  intro h
  have hneg := h (constFactors p q) (constFactors_isPPT p q)
  simp only [eval_modulusFactoringGame_constFactors hp hq] at hneg
  exact not_negligible_const (by simp [Game.succProbability]) hneg

/-- **`FactoringHard` fails for a fixed Blum modulus**, since the factors do not grow with `n`. -/
theorem not_factoringHard_const (desc : BlumDesc) : ¬ FactoringHard (fun _ => PMF.pure desc) := by
  intro h
  have hmod := (factoringHard_iff_modulusFactoringHard (fun _ => PMF.pure desc)).mp h
  simp only [PMF.pure_map] at hmod
  exact not_modulusFactoringHard_const desc.hp.one_lt desc.hq.one_lt hmod

/-- **`RabinOneWay` fails for a fixed Blum modulus**, since it implies `FactoringHard`. -/
theorem not_rabinOneWay_const (desc : BlumDesc) : ¬ RabinOneWay (fun _ => PMF.pure desc) :=
  fun h => not_factoringHard_const desc (factoringHard_of_rabinOneWay h)

/-- **`QuadraticResiduosityHard` fails for a fixed modulus**, since it implies factoring hardness.
-/
theorem not_quadraticResiduosityHard_const (d : ModulusDesc) :
    ¬ QuadraticResiduosityHard (fun _ => PMF.pure d) := by
  intro h
  have hmod := h.modulusFactoringHard
  simp only [PMF.pure_map] at hmod
  exact not_modulusFactoringHard_const d.prime_p.one_lt d.prime_q.one_lt hmod

/-- `NonuniformQuadraticResiduosityHard` fails for a fixed modulus, since it implies
`QuadraticResiduosityHard`. -/
theorem not_nonuniformQuadraticResiduosityHard_const (d : ModulusDesc) :
    ¬ NonuniformQuadraticResiduosityHard (fun _ => PMF.pure d) :=
  fun h => not_quadraticResiduosityHard_const d h.toQuadraticResiduosityHard

/-- **`DCR` fails for a fixed balanced modulus**, since it implies factoring hardness. -/
theorem not_dcr_const (d : BalancedModulus.Desc) : ¬ DCR (fun _ => PMF.pure d) := by
  intro h
  have hmod := h.modulusFactoringHard
  simp only [PMF.pure_map] at hmod
  exact not_modulusFactoringHard_const d.property.prime_fst.one_lt d.property.prime_snd.one_lt hmod

/-- `NonuniformDCR` fails for a fixed balanced modulus, since it implies `DCR`. -/
theorem not_nonuniformDCR_const (d : BalancedModulus.Desc) :
    ¬ NonuniformDCR (fun _ => PMF.pure d) :=
  fun h => not_dcr_const d h.toDCR

/-- **`TotientHard` fails for a fixed RSA descriptor**, since it implies factoring hardness. -/
theorem not_totientHard_const (desc : RSADesc) : ¬ TotientHard (fun _ => PMF.pure desc) := by
  intro h
  have hmod := h.modulusFactoringHard
  simp only [PMF.pure_map] at hmod
  exact not_modulusFactoringHard_const desc.hp.one_lt desc.hq.one_lt hmod

/-- **`RSAKeyRecoveryHard` fails for a fixed RSA descriptor**, since it implies `TotientHard`. -/
theorem not_rsaKeyRecoveryHard_const (desc : RSADesc) :
    ¬ RSAKeyRecoveryHard (fun _ => PMF.pure desc) :=
  fun h => not_totientHard_const desc h.totientHard

/-- **`RSAOneWay` fails for a fixed RSA descriptor**, since it implies `RSAKeyRecoveryHard`. -/
theorem not_rsaOneWay_const (desc : RSADesc) : ¬ RSAOneWay (fun _ => PMF.pure desc) :=
  fun h => not_rsaKeyRecoveryHard_const desc h.rsaKeyRecoveryHard

/-- **`RSAUnitOneWay` fails for a fixed RSA descriptor**: decrypting every challenge with the fixed
private exponent `desc.d` recovers the unit with probability `1`. -/
theorem not_rsaUnitOneWay_const (desc : RSADesc) : ¬ RSAUnitOneWay (fun _ => PMF.pure desc) := by
  intro h
  have hneg := h (keyRecoveryToRSA fun _ _ => pure desc.d)
    (isPPT_keyRecoveryToRSA (ComputableInPolyTime.const desc.d).isPPTOn)
  have hwin (x : (ZMod desc.modulus)ˣ) :
      (⟨rsaInvert desc.modulus desc.d (rsaEval desc.modulus desc.e (desc.unitResidue x)),
        Nat.mod_lt _ desc.modulus_pos⟩ : Fin desc.modulus) = desc.unitResidue x :=
    Fin.ext (rsaInvert_rsaEval desc (desc.unitResidue x).isLt)
  have hone (n : ℕ) : Game.succProbability (rsaUnitInversionGame (fun _ => PMF.pure desc)
      (keyRecoveryToRSA fun _ _ => pure desc.d) n) = 1 := by
    rw [rsaUnitInversionGame_eq]
    simp [keyRecoveryToRSA, hwin, Game.succProbability]
  simp only [hone] at hneg
  exact not_negligible_const one_ne_zero hneg

/-- **`StrongRSA` fails for a fixed modulus and a fixed unit base**: by Euler's theorem
`g ^ φ(N) ≡ 1 [MOD N]`, so the order-multiple adversary with `u = max 1 φ(N)` wins with
probability `1`. For `N = 0` the only unit is `g = 1`. The unit condition is needed
(`strongRSA_const_four_two` in `CslibFrontierTests/Crypto/StrongRSA.lean`). -/
theorem not_strongRSA_const {N g : ℕ} (hg : Nat.Coprime g N) :
    ¬ StrongRSA fun _ => PMF.pure ⟨N, g⟩ := by
  refine not_strongRSA_of_orderMultiple (u := fun _ _ => max 1 N.totient)
    (ComputableInPolyTime.const _) fun n p hp => ?_
  obtain rfl : p = ⟨N, g⟩ := by simpa using hp
  refine ⟨by simp, ?_⟩
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · obtain rfl : g = 1 := Nat.coprime_zero_right _ |>.mp hg
    simp [Nat.ModEq.refl]
  · rw [max_eq_right (Nat.totient_pos.mpr hN)]
    exact Nat.ModEq.pow_totient hg

/-! ### Multi-DDH -/

/-- Accept when `u = 0` and the single-secret pair list equals `[(0, 0)]`. -/
noncomputable def singleSecretAllZeroTest : F.SingleSecretMultiDDHDistinguisher :=
  fun _ _ u pairs => pure (decide (u = 0) && decide (pairs = [(0, 0)]))

theorem singleSecretAllZeroTest_isPPT : (singleSecretAllZeroTest F).IsPPT := by
  have henc : ComputableInPolyTime
      (fun x : F.SingleSecretMultiDDHInput =>
        decide (F.encode x.groupParameters x.leftPublic = F.encode x.groupParameters 0) &&
        decide (encList (F.encCarrierPair x.groupParameters) x.pairs =
          encList (encProd encBits encBits)
            [(F.encode x.groupParameters 0, F.encode x.groupParameters 0)]))
      F.encSingleSecretMultiDDHInput encBool := by
    fun_prop
  refine henc.isPPTOn.congr fun x => ?_
  have hzero :
      encList (encProd encBits encBits)
          [(F.encode x.groupParameters 0, F.encode x.groupParameters 0)] =
        encList (F.encCarrierPair x.groupParameters) [(0, 0)] := by
    rw [F.encList_encCarrierPair]
    rfl
  simp only [singleSecretAllZeroTest, hzero, (F.encode_injective _).eq_iff,
    (encList (F.encCarrierPair x.groupParameters)).injective.eq_iff]

/-- Accept when the Multi-DDH block list equals `[(0, [(0, 0)])]`. -/
noncomputable def multiDDHAllZeroTest : F.MultiDDHDistinguisher :=
  fun _ _ blocks => pure (decide (blocks = [(0, [(0, 0)])]))

theorem multiDDHAllZeroTest_isPPT : (multiDDHAllZeroTest F).IsPPT := by
  have hz : ComputableInPolyTime (fun x : F.MultiDDHInput => F.encode x.groupParameters 0)
      F.encMultiDDHInput encBits := by
    fun_prop
  have hjoin : ComputableInPolyTime (fun p : List Bool × List Bool => delimit p.1 ++ p.2)
      (encProd encBits encBits) encBits :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hfmt : ComputableInPolyTime
      (fun z : List Bool => delimit (delimit z ++ delimit (delimit z ++ z))) encBits encBits :=
    ComputableInPolyTime.delimit.comp
      (hjoin.comp (ComputableInPolyTime.id'.prod
        (ComputableInPolyTime.delimit.comp
          (hjoin.comp (ComputableInPolyTime.id'.prod ComputableInPolyTime.id')))))
  have hzeroEnc : ComputableInPolyTime
      (fun x : F.MultiDDHInput =>
        let z := F.encode x.groupParameters 0
        delimit (delimit z ++ delimit (delimit z ++ z)))
      F.encMultiDDHInput encBits :=
    hfmt.comp hz
  have hblocks : ComputableInPolyTime
      (fun x : F.MultiDDHInput => encList (F.encMultiDDHBlock x.groupParameters) x.blocks)
      F.encMultiDDHInput encBits :=
    F.encMultiDDHInput_blocks_polyTime .id'
  have heq : ComputableInPolyTime (fun p : List Bool × List Bool => decide (p.1 = p.2))
      (encProd encBits encBits) encBool := by
    fun_prop
  have henc : ComputableInPolyTime
      (fun x : F.MultiDDHInput =>
        let z := F.encode x.groupParameters 0
        decide (encList (F.encMultiDDHBlock x.groupParameters) x.blocks =
          delimit (delimit z ++ delimit (delimit z ++ z))))
      F.encMultiDDHInput encBool :=
    heq.comp (hblocks.prod hzeroEnc)
  refine henc.isPPTOn.congr fun x => ?_
  have hzero :
      let z := F.encode x.groupParameters 0
      delimit (delimit z ++ delimit (delimit z ++ z)) =
        encList (F.encMultiDDHBlock x.groupParameters) [(0, [(0, 0)])] := by
    rw [F.encList_encMultiDDHBlock]
    simp
  simp only [multiDDHAllZeroTest, hzero,
    (encList (F.encMultiDDHBlock x.groupParameters)).injective.eq_iff]

private theorem succProbability_singleSecretReal_allZero (n : ℕ) :
    Game.succProbability
      (F.singleSecretMultiDDHRealGame (fun _ => PMF.pure d) (fun _ => 1)
        (singleSecretAllZeroTest F) n) =
      (F.order d : ℝ≥0)⁻¹ ^ 2 := by
  have hcond (α : ZMod (F.order d)) (B : Fin 1 → ZMod (F.order d)) :
      (decide (α • F.generator d = 0) &&
        decide (List.ofFn (fun i : Fin 1 =>
          (B i • F.generator d, (α * B i) • F.generator d)) = [(0, 0)])) =
        decide (α = 0 ∧ B = 0) := by
    simp only [List.ofFn_succ, List.ofFn_zero, List.cons.injEq, and_true, Prod.mk.injEq,
      smul_eq_zero, F.generator_ne_zero, or_false, funext_iff, Fin.forall_fin_one, Pi.zero_apply]
    by_cases hα : α = 0 <;> by_cases hB : B 0 = 0 <;> simp [hα, hB]
  simp only [singleSecretMultiDDHRealGame, multiDDHRealTupleLaw, singleSecretAllZeroTest,
    PMF.monad_bind_eq_bind, PMF.pure_bind, PMF.bind_map, ProbComp.eval_pure, Function.comp_def,
    hcond]
  rw [Game.succProbability, ← ENNReal.toNNReal_natCast, ← ENNReal.toNNReal_inv,
    ← ENNReal.toNNReal_pow]
  congr 1
  have hcard : Fintype.card (Fin 1 → ZMod (F.order d)) = F.order d := by
    simp [ZMod.card]
  simp [PMF.bind_apply, tsum_fintype, PMF.uniformOfFintype_apply, PMF.pure_apply, ite_and,
    ZMod.card, hcard, Finset.sum_ite_eq', sq]

private theorem succProbability_singleSecretRandom_allZero (n : ℕ) :
    Game.succProbability
      (F.singleSecretMultiDDHRandomGame (fun _ => PMF.pure d) (fun _ => 1)
        (singleSecretAllZeroTest F) n) =
      (F.order d : ℝ≥0)⁻¹ ^ 3 := by
  have hcond (α : ZMod (F.order d)) (B : Fin 1 → ZMod (F.order d) × ZMod (F.order d)) :
      (decide (α • F.generator d = 0) &&
        decide (List.ofFn (fun i : Fin 1 =>
          ((B i).1 • F.generator d, (B i).2 • F.generator d)) = [(0, 0)])) =
        decide (α = 0 ∧ B = fun _ => (0, 0)) := by
    simp only [List.ofFn_succ, List.ofFn_zero, List.cons.injEq, and_true,
      smul_eq_zero, F.generator_ne_zero, or_false, funext_iff, Fin.forall_fin_one, Prod.ext_iff]
    by_cases hα : α = 0 <;> by_cases h1 : (B 0).1 = 0 <;> by_cases h2 : (B 0).2 = 0 <;>
      simp [hα, h1, h2]
  simp only [singleSecretMultiDDHRandomGame, multiDDHRandomTupleLaw, singleSecretAllZeroTest,
    PMF.monad_bind_eq_bind, PMF.pure_bind, PMF.bind_map, ProbComp.eval_pure, Function.comp_def,
    hcond]
  rw [Game.succProbability, ← ENNReal.toNNReal_natCast, ← ENNReal.toNNReal_inv,
    ← ENNReal.toNNReal_pow]
  congr 1
  have hcard : Fintype.card (Fin 1 → ZMod (F.order d) × ZMod (F.order d)) = F.order d ^ 2 := by
    simp [ZMod.card, sq]
  simp [PMF.bind_apply, tsum_fintype, PMF.uniformOfFintype_apply, PMF.pure_apply, ite_and,
    ZMod.card, hcard, Finset.sum_ite_eq', ENNReal.inv_pow]
  ring

private theorem inv_sq_ne_inv_cube :
    (F.order d : ℝ≥0)⁻¹ ^ 2 ≠ (F.order d : ℝ≥0)⁻¹ ^ 3 := by
  have hgt : (1 : ℝ≥0) < (F.order d : ℝ≥0) := by
    exact_mod_cast (F.prime_order d).one_lt
  have hpos : (0 : ℝ≥0) < (F.order d : ℝ≥0) := zero_lt_one.trans hgt
  have hlt : (F.order d : ℝ≥0)⁻¹ ^ 3 < (F.order d : ℝ≥0)⁻¹ ^ 2 := by
    have hinv_lt : (F.order d : ℝ≥0)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hgt
    have hinv_sq_pos : (0 : ℝ≥0) < (F.order d : ℝ≥0)⁻¹ ^ 2 := pow_pos (inv_pos.mpr hpos) 2
    calc (F.order d : ℝ≥0)⁻¹ ^ 3
        = (F.order d : ℝ≥0)⁻¹ ^ 2 * (F.order d : ℝ≥0)⁻¹ := by ring
      _ < (F.order d : ℝ≥0)⁻¹ ^ 2 * 1 := mul_lt_mul_of_pos_left hinv_lt hinv_sq_pos
      _ = (F.order d : ℝ≥0)⁻¹ ^ 2 := mul_one _
  exact ne_of_gt hlt

/-- **`SingleSecretMultiDDH` fails for a fixed group**: testing whether the single pair is all
identity has constant advantage `1 / q² - 1 / q³ > 0`. -/
theorem not_singleSecretMultiDDH_const :
    ¬ F.SingleSecretMultiDDH (fun _ => PMF.pure d) (fun _ => 1) := by
  intro h
  have hneg := h (singleSecretAllZeroTest F) (singleSecretAllZeroTest_isPPT F)
  simp only [Game.advantage, succProbability_singleSecretReal_allZero,
    succProbability_singleSecretRandom_allZero] at hneg
  exact not_negligible_const (mt nnDist_eq_zero.mp (inv_sq_ne_inv_cube F d)) hneg

/-- **`MultiDDH` fails for a fixed group**: with one secret and one pair, testing whether the
sole block is `(0, [(0, 0)])` has the same constant advantage `1 / q² - 1 / q³ > 0`. -/
theorem not_multiDDH_const :
    ¬ F.MultiDDH (fun _ => PMF.pure d) (fun _ => 1) (fun _ => 1) := by
  intro h
  have hneg := h (multiDDHAllZeroTest F) (multiDDHAllZeroTest_isPPT F)
  have hreal (n : ℕ) :
      F.multiDDHRealGame (fun _ => PMF.pure d) (fun _ => 1) (fun _ => 1)
        (multiDDHAllZeroTest F) n =
      F.singleSecretMultiDDHRealGame (fun _ => PMF.pure d) (fun _ => 1)
        (singleSecretAllZeroTest F) n := by
    simp only [multiDDHRealGame, singleSecretMultiDDHRealGame, multiDDHRealBlockLaw,
      multiDDHAllZeroTest, singleSecretAllZeroTest, PMF.iid, PMF.monad_bind_eq_bind,
      PMF.monad_pure_eq_pure, PMF.pure_bind, PMF.bind_bind, PMF.pure_map,
      ProbComp.eval_pure, List.ofFn_succ, List.ofFn_zero, Fin.cons_zero, List.cons.injEq,
      and_true, Prod.mk.injEq, Bool.decide_and]
  have hrand (n : ℕ) :
      F.multiDDHRandomGame (fun _ => PMF.pure d) (fun _ => 1) (fun _ => 1)
        (multiDDHAllZeroTest F) n =
      F.singleSecretMultiDDHRandomGame (fun _ => PMF.pure d) (fun _ => 1)
        (singleSecretAllZeroTest F) n := by
    simp only [multiDDHRandomGame, singleSecretMultiDDHRandomGame, multiDDHRandomBlockLaw,
      multiDDHAllZeroTest, singleSecretAllZeroTest, PMF.iid, PMF.monad_bind_eq_bind,
      PMF.monad_pure_eq_pure, PMF.pure_bind, PMF.bind_bind, PMF.pure_map,
      ProbComp.eval_pure, List.ofFn_succ, List.ofFn_zero, Fin.cons_zero, List.cons.injEq,
      and_true, Prod.mk.injEq, Bool.decide_and]
  simp only [hreal, hrand, Game.advantage, succProbability_singleSecretReal_allZero,
    succProbability_singleSecretRandom_allZero] at hneg
  exact not_negligible_const (mt nnDist_eq_zero.mp (inv_sq_ne_inv_cube F d)) hneg

/-! ### Boolean PRFs, weak PRFs, and block ciphers (`PRP` / `StrongPRP`) -/

/-- The constant-false Boolean function ensemble on `n` bits. -/
noncomputable def constFalseBooleanEnsemble : ∀ n, PMF (BooleanFunction n) :=
  fun _ => PMF.pure (fun _ => false)

/-- **`BooleanPRF` fails for the constant-false ensemble**: querying the zero word and checking
that the reply bit is `false` succeeds with probability `1` in the real game and `1 / 2` in the
ideal game at every positive parameter. -/
theorem not_booleanPRF_constFalse : ¬ BooleanPRF constFalseBooleanEnsemble := by
  intro h
  have hshift := (h firstBitZero firstBitZero_isOraclePPT).shift 1
  have heval (n : ℕ) (f : BooleanFunction (n + 1)) :
      evalBooleanOracle firstBitZero (n + 1) f =
        PMF.pure !(f (BitString.ofList (n + 1) (List.replicate (n + 1) false))) := by
    simp only [evalBooleanOracle, booleanOracle, ProbOracleComp.run, firstBitZero,
      List.length_replicate, ↓reduceIte, bind_pure_comp, Functor.map_map,
      OracleComp.interpret_map, ProbOracleComp.interpret_query, map_pure, List.take_succ_cons,
      List.headD_eq_head?_getD, List.head?_cons, Option.getD_some, ProbComp.eval_pure]
  have hreal (n : ℕ) :
      booleanPRFRealGame constFalseBooleanEnsemble firstBitZero (n + 1) = PMF.pure true := by
    simp only [booleanPRFRealGame, constFalseBooleanEnsemble, PMF.pure_bind, heval]
    rfl
  have hideal (n : ℕ) :
      booleanPRFIdealGame firstBitZero (n + 1) = PMF.uniformOfFintype Bool := by
    rw [booleanPRFIdealGame,
      show evalBooleanOracle firstBitZero (n + 1) =
          fun f => PMF.pure !(f (BitString.ofList (n + 1) (List.replicate (n + 1) false)))
        from funext (heval n)]
    have h1 : (PMF.uniformOfFintype (BooleanFunction (n + 1))).map
        (fun f => f (BitString.ofList (n + 1) (List.replicate (n + 1) false))) =
          PMF.uniformOfFintype Bool := by
      rw [← Cslib.Probability.PMF.pi_uniformOfFintype, Cslib.Probability.PMF.pi_map_eval]
    change (PMF.uniformOfFintype (BooleanFunction (n + 1))).map
        (fun f => !(f (BitString.ofList (n + 1) (List.replicate (n + 1) false)))) = _
    rw [← Cslib.Probability.PMF.uniformOfFintype_map_equiv Bool.involutive_not.toPerm, ← h1,
      PMF.map_comp]
    rfl
  simp only [hreal, hideal] at hshift
  refine not_negligible_const ?_ hshift
  norm_num [Game.advantage, Game.succProbability, PMF.uniformOfFintype_apply,
    ENNReal.toNNReal_ofNat]

/-- Request one weak-PRF sample `(point, answer)` and accept when the first bit of `answer`
(index `n` of the `2n`-bit sample) is `false`. -/
noncomputable def weakAnswerFirstBitZero : OracleDistinguisher := fun n _ => do
  let reply ← List.take (2 * n) <$> ProbOracleComp.query ((), [])
  return !(reply.getD n true)

theorem weakAnswerFirstBitZero_isOraclePPT : IsOraclePPT encBool weakAnswerFirstBitZero := by
  have hq : ComputableInPolyTime (fun _ : ℕ × List Bool => ([] : List Bool))
      (encProd encUnary encBits) encBits := ComputableInPolyTime.const []
  have hlim : ComputableInPolyTime (fun p : ℕ × List Bool => 2 * p.1)
      (encProd encUnary encBits) encUnary := by
    fun_prop
  have hout : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => !(p.2.getD p.1.1 true))
      (encProd (encProd encUnary encBits) encBits) encBool := by
    polytime
  unfold weakAnswerFirstBitZero
  exact ((IsOraclePPTOn.query_take () hq hlim).bind_with hout.isOraclePPTOn).isOraclePPT

/-- **`WeakPseudorandomFunction` fails for the all-zero family**: reading the first answer bit of
one weak sample accepts with probability `1` in the real game and `1 / 2` in the ideal game at
every positive parameter. -/
theorem not_weakPseudorandomFunction_zeroFamily :
    ¬ WeakPseudorandomFunction (zeroFamily id) := by
  intro h
  have hshift := (h.secure weakAnswerFirstBitZero weakAnswerFirstBitZero_isOraclePPT).shift 1
  have hreal (n : ℕ) :
      ProbComp.eval (weakPrfRealGame (zeroFamily id) weakAnswerFirstBitZero (n + 1)) =
        PMF.pure true := by
    have hbit (point : List Bool) (hp : point.length = n + 1) :
        ((point ++ List.replicate (n + 1) false).take (2 * (n + 1))).getD (n + 1) true = false := by
      have hlen : (point ++ List.replicate (n + 1) false).length = 2 * (n + 1) := by
        simp [hp]; omega
      rw [List.take_of_length_le hlen.le, List.getD_eq_getElem?_getD, List.getElem?_append_right
        (by omega)]
      simp [hp]
    simp only [weakPrfRealGame, weakSample, ProbOracleComp.run, weakAnswerFirstBitZero,
      bind_pure_comp, Functor.map_map, OracleComp.interpret_map, ProbOracleComp.interpret_query,
      ProbComp.eval_bind, BitString.eval_sampleList, ProbComp.eval_map]
    refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun key _ => ?_).trans
      (PMF.bind_const _ _)
    refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun point hp => ?_).trans
      (PMF.bind_const _ _)
    have hplen : point.length = n + 1 := BitString.length_of_mem_support_uniformList hp
    simp only [Function.comp_apply, prfOracle, zeroFamily, id_eq, hplen, ↓reduceIte,
      hbit point hplen, Bool.not_false]
  have hideal (n : ℕ) :
      ProbComp.eval (weakPrfIdealGame weakAnswerFirstBitZero (n + 1)) =
        PMF.uniformOfFintype Bool := by
    have hbit (point : List Bool) (hp : point.length = n + 1) (word : BitString (n + 1)) :
        ((point ++ List.ofFn word).take (2 * (n + 1))).getD (n + 1) true =
          word ⟨0, Nat.succ_pos n⟩ := by
      have hlen : (point ++ List.ofFn word).length = 2 * (n + 1) := by
        simp [hp]; omega
      rw [List.take_of_length_le hlen.le, List.getD_eq_getElem?_getD, List.getElem?_append_right
        (by omega)]
      simp [hp]
    simp only [weakPrfIdealGame, weakSample, ProbOracleComp.run, weakAnswerFirstBitZero,
      bind_pure_comp, Functor.map_map, OracleComp.interpret_map, ProbOracleComp.interpret_query,
      ProbComp.eval_bind, ProbComp.eval_uniform, BitString.eval_sampleList, ProbComp.eval_map,
      PMF.map]
    rw [PMF.bind_comm]
    refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.uniformOfFintype Bool)
      fun point hp => ?_).trans (PMF.bind_const _ _)
    have hplen : point.length = n + 1 := BitString.length_of_mem_support_uniformList hp
    have h1 : (PMF.uniformOfFintype (BitString (n + 1) → BitString (n + 1))).map
        (fun table => table (BitString.ofList (n + 1) point)) =
          PMF.uniformOfFintype (BitString (n + 1)) := by
      rw [← Cslib.Probability.PMF.pi_uniformOfFintype, Cslib.Probability.PMF.pi_map_eval]
    have h2 : (PMF.uniformOfFintype (BitString (n + 1))).map
        (fun word => word ⟨0, Nat.succ_pos n⟩) = PMF.uniformOfFintype Bool := by
      rw [← Cslib.Probability.PMF.pi_uniformOfFintype, Cslib.Probability.PMF.pi_map_eval]
    simp only [Function.comp_apply, randomFunctionOracle, hplen, ↓reduceIte, hbit point hplen]
    change (PMF.uniformOfFintype (BitString (n + 1) → BitString (n + 1))).map
      (fun table => !(table (BitString.ofList (n + 1) point) ⟨0, Nat.succ_pos n⟩)) = _
    rw [← Cslib.Probability.PMF.uniformOfFintype_map_equiv Bool.involutive_not.toPerm, ← h2, ← h1,
      PMF.map_comp, PMF.map_comp]
    rfl
  simp only [hreal, hideal] at hshift
  refine not_negligible_const ?_ hshift
  norm_num [Game.advantage, Game.succProbability, PMF.uniformOfFintype_apply,
    ENNReal.toNNReal_ofNat]

/-- The identity block cipher with `keyLen = blockLen = id`: `encrypt _ _ x = x`. -/
def idBlockCipher : BlockCipher where
  keyLen := id
  blockLen := id
  keyLen_polyTime := ComputableInPolyTime.id'
  blockLen_polyTime := ComputableInPolyTime.id'
  encrypt _ _ x := x
  decrypt _ _ y := y
  encrypt_polyTime := by polytime
  decrypt_polyTime := by polytime
  length_encrypt _ _ _ _ hx := hx
  length_decrypt _ _ _ _ hy := hy
  decrypt_encrypt _ _ _ _ _ := rfl
  encrypt_decrypt _ _ _ _ _ := rfl

/-- **`BlockCipher.PRP` fails for the identity block cipher**: by the PRP/PRF switching lemma,
`idBlockCipher.PRP` would make `fun _ x => x` a PRF, refuted by `firstBitZero` on `0^{n+1}`. -/
theorem not_prp_idBlockCipher : ¬ idBlockCipher.PRP := by
  intro hprp
  have hprf : PseudorandomFunctionOver id id (fun _ query => query) :=
    (BlockCipher.prp_iff_pseudorandomFunctionOver_of_keyLen_eq_id (E := idBlockCipher)
      rfl negligible_inv_two_pow).mp hprp
  have hshift := (hprf.secure firstBitZero firstBitZero_isOraclePPT).shift 1
  have hreal (n : ℕ) :
      ProbComp.eval (prfRealGame id (fun _ query => query) firstBitZero (n + 1)) =
        PMF.pure true := by
    simp only [prfRealGame, id_eq, ProbOracleComp.run, firstBitZero, prfOracle,
      List.length_cons, List.length_replicate, ↓reduceIte, List.replicate_succ,
      List.headD_eq_head?_getD, bind_pure_comp, Functor.map_map, OracleComp.interpret_map,
      ProbOracleComp.interpret_query, map_pure, List.take_succ_cons, List.head?_cons,
      Option.getD_some, ProbComp.eval_map, BitString.eval_sampleList]
    exact PMF.map_const _ _
  simp only [hreal, eval_prfIdealGame_firstBitZero (outLen := id) Nat.succ_pos] at hshift
  refine not_negligible_const ?_ hshift
  norm_num [Game.advantage, Game.succProbability, PMF.uniformOfFintype_apply,
    ENNReal.toNNReal_ofNat]

/-- **`BlockCipher.StrongPRP` fails for the identity block cipher**, since strong PRP security
implies PRP security. -/
theorem not_strongPRP_idBlockCipher : ¬ idBlockCipher.StrongPRP :=
  fun h => not_prp_idBlockCipher h.prp

/-! ### Weak one-way functions and commitment hiding -/

/-- **`WeakOneWayAt` fails for the identity function** at every eventually positive failure
threshold `α`. -/
theorem not_weakOneWayAt_id {α : ℕ → ℝ} (hα : ∀ᶠ n in Filter.atTop, 0 < α n) :
    ¬ WeakOneWayAt id α :=
  not_weakOneWayAt_of_inverse hα (fun _ y => y)
    (ComputableInPolyTime.id' (encIn := encBits)).isPPT (fun _ => rfl)

/-- Trivial commitment scheme that reveals the message verbatim as the commitment string. -/
noncomputable def plaintextCommitment : CommitmentScheme Unit where
  encodeKey := ⟨fun _ => [], fun _ _ _ => rfl⟩
  ValidMessage _ _ := True
  commitDist _ _ m := PMF.pure (m, [])
  verify _ m c _ := decide (c = m)
  validMessage_of_verify _ _ _ _ _ := trivial
  verify_of_mem_support _ _ m co _ hco := by
    simp only [PMF.support_pure, Set.mem_singleton_iff] at hco
    simp [hco]
  nontrivial_validMessage _ := ⟨[false], [true], by decide, trivial, trivial⟩

/-- Challenge `plaintextCommitment` with `([false], [true])` and output the first commitment bit.
-/
noncomputable def copyCommitmentBit : Encryption.WordAdversary where
  choose _ _ := pure { msg₀ := [false], msg₁ := [true], state := [] }
  guess _ _ c := pure (c.headD false)

theorem copyCommitmentBit_isPPT : copyCommitmentBit.IsPPT :=
  ⟨(ComputableInPolyTime.const _).isPPTOn, by unfold copyCommitmentBit; ppt⟩

/-- **`CommitmentScheme.ComputationalHiding` fails for `plaintextCommitment`.** -/
theorem not_computationalHiding_plaintextCommitment :
    ¬ plaintextCommitment.ComputationalHiding (fun _ => PMF.pure ()) := by
  intro h
  have hneg := h copyCommitmentBit copyCommitmentBit_isPPT
  have heval (bit : Bool) (n : ℕ) :
      plaintextCommitment.hidingGame (fun _ => PMF.pure ()) copyCommitmentBit bit n =
        PMF.pure bit := by
    cases bit <;> simp [CommitmentScheme.hidingGame, CommitmentScheme.hidingForKey,
      plaintextCommitment, copyCommitmentBit]
  simp only [heval] at hneg
  refine not_negligible_const ?_ hneg
  simp [Game.advantage, Game.succProbability]

/-- **`CommitmentScheme.StatisticalHiding` fails for `plaintextCommitment`**, since statistical
hiding implies computational hiding. -/
theorem not_statisticalHiding_plaintextCommitment :
    ¬ plaintextCommitment.StatisticalHiding (fun _ => PMF.pure ()) :=
  fun h => not_computationalHiding_plaintextCommitment h.computationalHiding

section ObliviousKEMNonvacuity

open Cslib.Crypto.Protocols.OT

/-- An `ObliviousKEMFamily` whose real public keys are `[true]` while oblivious public keys are
`[false]`, with exact decapsulation (`failProb = 0`). -/
noncomputable def constPkObliviousKEM : ObliviousKEMFamily where
  seedLen n := n + 1
  msgLen n := n + 1
  keyGen _ := pure ([true], [])
  encaps n _ := do
    let k ← BitString.sampleList (n + 1)
    return (k, k)
  decaps _ _ ct := some ct
  obliviousPk _ _ := [false]
  failProb _ := 0
  decapsCorrect n := by
    simp only [ENNReal.coe_zero, nonpos_iff_eq_zero, PMF.toOuterMeasure_apply_eq_zero_iff,
      Set.disjoint_left, Set.mem_ofPred_eq, not_not]
    intro p hp
    simp only [pmf_norm, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hp
    obtain ⟨_, _, rfl⟩ := hp
    rfl

/-- **`ObliviousKEMFamily.ObliviousPkInd` fails for `constPkObliviousKEM`**: reading the first
public-key bit achieves advantage `1` at every security parameter. -/
theorem not_obliviousPkInd_constPk : ¬ constPkObliviousKEM.ObliviousPkInd := by
  intro hpk
  let D : ℕ → List Bool → ProbComp Bool := fun _ pk => pure (pk.getD 0 false)
  have hD : IsPPT encBool D := by
    dsimp only [D]
    realize_ppt
  refine not_negligible_const one_ne_zero (negligible_of_le (hpk D hD) fun n => ?_)
  have hAdv : Game.advantage (constPkObliviousKEM.obliviousPkRealGame D n)
      (constPkObliviousKEM.obliviousPkRandGame D n) = 1 := by
    simp [ObliviousKEMFamily.obliviousPkRealGame, ObliviousKEMFamily.obliviousPkRandGame,
      constPkObliviousKEM, D, pmf_norm, PMF.map, Function.comp_def, PMF.bind_const,
      Game.succProbability]
  exact hAdv.ge

private theorem eval_sampleList_succ_eq_bit (n : ℕ) (b : Bool) :
    ProbComp.eval (BitString.sampleList (n + 1) >>= fun u => pure (b == u.getD 0 false)) =
      PMF.uniformOfFintype Bool := by
  have hmap :
      ProbComp.eval (BitString.sampleList (n + 1) >>= fun u => pure (b == u.getD 0 false)) =
        (PMF.uniformOfFintype Bool).map (fun bit => b == bit) := by
    simp [BitString.sampleList, pmf_norm, PMF.map, Function.comp_def, PMF.bind_const]
  rw [hmap]
  ext x
  cases b <;> cases x <;> simp [PMF.map_apply, tsum_fintype, PMF.uniformOfFintype_apply]

private theorem advantage_pure_true_uniformBool_ne_zero :
    Game.advantage (PMF.pure true) (PMF.uniformOfFintype Bool) ≠ 0 := by
  have h1 : Game.succProbability (PMF.pure true) = 1 := by simp [Game.succProbability]
  have h2 : Game.succProbability (PMF.uniformOfFintype Bool) = 2⁻¹ := by
    simp [Game.succProbability, PMF.uniformOfFintype_apply, ENNReal.toNNReal_ofNat]
  rw [Game.advantage, h1, h2]
  norm_num

/-- A well-formed `(n + 1)`-bit `ObliviousKEMFamily` whose honest keys and oblivious keys have
identical uniform distributions (`obliviousPk n s = s`) and whose encapsulation outputs an empty
ciphertext `[]` alongside the `msgLen n`-bit key `pk` (`failProb = 0`), leaking the key via the
oblivious sampling seed `s`. -/
noncomputable def seedLeakingObliviousKEM : ObliviousKEMFamily where
  seedLen n := n + 1
  msgLen n := n + 1
  keyGen n := do
    let s ← BitString.sampleList (n + 1)
    return (s, s)
  encaps _ pk := pure ([], pk)
  decaps _ sk _ := some sk
  obliviousPk _ s := s
  failProb _ := 0
  decapsCorrect n := by
    simp only [ENNReal.coe_zero, nonpos_iff_eq_zero, PMF.toOuterMeasure_apply_eq_zero_iff,
      Set.disjoint_left, Set.mem_ofPred_eq, not_not]
    intro p hp
    simp only [pmf_norm, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hp
    obtain ⟨_, _, rfl⟩ := hp
    rfl

/-- **`ObliviousKEMFamily.ObliviousEncapsInd` fails for `seedLeakingObliviousKEM`**: every
encapsulated key has exact length `msgLen n = n + 1` and `ct = []`, yet comparing bit `0` of
`c.seed` and `c.key` achieves advantage `1 / 2` at every security parameter. -/
theorem not_obliviousEncapsInd_seedLeaking : ¬ seedLeakingObliviousKEM.ObliviousEncapsInd := by
  intro henc
  let A : ℕ → ObliviousEncapsChallenge (List Bool) (List Bool) (List Bool) → ProbComp Bool :=
    fun _ c => pure (c.seed.getD 0 false == c.key.getD 0 false)
  have hA : IsPPTOn encWordObliviousEncapsInput encBool (fun p => A p.1 p.2) := by
    dsimp only [A]
    realize_ppt
  refine not_negligible_const advantage_pure_true_uniformBool_ne_zero
    (negligible_of_le (henc A hA) fun n => ?_)
  have hReal : seedLeakingObliviousKEM.obliviousEncapsRealGame A n = PMF.pure true := by
    simp [ObliviousKEMFamily.obliviousEncapsRealGame, seedLeakingObliviousKEM, A, pmf_norm,
      PMF.map, Function.comp_def, PMF.bind_const]
  have hRand :
      seedLeakingObliviousKEM.obliviousEncapsRandGame A n = PMF.uniformOfFintype Bool := by
    have hstep : seedLeakingObliviousKEM.obliviousEncapsRandGame A n =
        (BitString.sampleList (n + 1)).eval.bind fun s =>
          ProbComp.eval (BitString.sampleList (n + 1) >>= fun u =>
            pure (s.getD 0 false == u.getD 0 false)) := by
      simp [ObliviousKEMFamily.obliviousEncapsRandGame, seedLeakingObliviousKEM, A, pmf_norm]
    rw [hstep]
    simp_rw [eval_sampleList_succ_eq_bit]
    exact PMF.bind_const _ _
  rw [hReal, hRand]

/-- A well-formed `(n + 1)`-bit `ObliviousKEMFamily` whose encapsulation outputs `(k, k)` for a
fresh uniform `msgLen n`-bit key `k` (`failProb = 0`), leaking the key via the ciphertext `ct`. -/
noncomputable def ctLeakingObliviousKEM : ObliviousKEMFamily where
  seedLen n := n + 1
  msgLen n := n + 1
  keyGen _ := pure ([], [])
  encaps n _ := do
    let k ← BitString.sampleList (n + 1)
    return (k, k)
  decaps _ _ ct := some ct
  obliviousPk _ _ := []
  failProb _ := 0
  decapsCorrect n := by
    simp only [ENNReal.coe_zero, nonpos_iff_eq_zero, PMF.toOuterMeasure_apply_eq_zero_iff,
      Set.disjoint_left, Set.mem_ofPred_eq, not_not]
    intro p hp
    simp only [pmf_norm, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hp
    obtain ⟨_, _, rfl⟩ := hp
    rfl

/-- **`ObliviousKEMFamily.ObliviousEncapsInd` fails for `ctLeakingObliviousKEM`**: every
encapsulated key has exact length `msgLen n = n + 1`, yet comparing bit `0` of `c.ct` and `c.key`
achieves advantage `1 / 2` at every security parameter. -/
theorem not_obliviousEncapsInd_ctLeaking : ¬ ctLeakingObliviousKEM.ObliviousEncapsInd := by
  intro henc
  let A : ℕ → ObliviousEncapsChallenge (List Bool) (List Bool) (List Bool) → ProbComp Bool :=
    fun _ c => pure (c.ct.getD 0 false == c.key.getD 0 false)
  have hA : IsPPTOn encWordObliviousEncapsInput encBool (fun p => A p.1 p.2) := by
    dsimp only [A]
    realize_ppt
  refine not_negligible_const advantage_pure_true_uniformBool_ne_zero
    (negligible_of_le (henc A hA) fun n => ?_)
  have hReal : ctLeakingObliviousKEM.obliviousEncapsRealGame A n = PMF.pure true := by
    simp [ObliviousKEMFamily.obliviousEncapsRealGame, ctLeakingObliviousKEM, A, pmf_norm,
      PMF.map, Function.comp_def, PMF.bind_const]
  have hRand :
      ctLeakingObliviousKEM.obliviousEncapsRandGame A n = PMF.uniformOfFintype Bool := by
    have hstep : ctLeakingObliviousKEM.obliviousEncapsRandGame A n =
        (BitString.sampleList (n + 1)).eval.bind fun k =>
          ProbComp.eval (BitString.sampleList (n + 1) >>= fun u =>
            pure (k.getD 0 false == u.getD 0 false)) := by
      simp [ObliviousKEMFamily.obliviousEncapsRandGame, ctLeakingObliviousKEM, A, pmf_norm,
        PMF.bind_const]
    rw [hstep]
    simp_rw [eval_sampleList_succ_eq_bit]
    exact PMF.bind_const _ _
  rw [hReal, hRand]

/-- A `BaseOTFamily` whose `senderTranscript` exposes choice bit `0` (`[γ 0]`) while `simOTS`
outputs `[false]`. -/
noncomputable def leakySenderBaseOT :
    BaseOTFamily (fun _ => BitString 1) (fun _ => 1) (fun _ => Equiv.refl _) where
  d _ := 1
  ot _ :=
    { exec := fun m γ => pure ⟨[γ ⟨0, by decide⟩], fun i => m i (γ i), []⟩
      failProb := 0
      correct := fun _ _ => by
        simp only [ProbComp.eval_pure, PMF.pure_map, ENNReal.coe_zero]
        exact CloseTo.refl _ }
  simOTS _ _ := pure [false]
  simOTR _ _ _ := pure []
  wordSimOTS _ _ := pure [false]
  wordSimOTR _ _ _ := pure []
  eval_wordSimOTS_eq _ _ := rfl
  eval_wordSimOTR_eq _ _ _ := rfl

/-- **`BaseOTFamily.SampledOTSenderInd` fails for `leakySenderBaseOT`**: sampling a uniform choice
bit and comparing `c.trS.getD 0 false` against `c.choices.getD 0 false` achieves advantage `1 / 2`
at every security parameter. -/
theorem not_sampledOTSenderInd_leaky : ¬ leakySenderBaseOT.SampledOTSenderInd := by
  intro hsec
  let sample : ℕ → ProbComp WordSampledOTInput := fun _ => do
    let bs ← BitString.sampleList 1
    return ⟨[], [⟨[false], [true]⟩], bs⟩
  let D : ℕ → WordSampledOTSenderChal → ProbComp Bool :=
    fun _ c => pure (c.trS.getD 0 false == c.choices.getD 0 false)
  have hsample : IsPPTOn encUnary encWordSampledOTInput sample := by
    dsimp only [sample]
    realize_ppt
  have hD : IsPPTOn encSampledOTSenderChalInput encBool (fun p => D p.1 p.2) := by
    dsimp only [D]
    realize_ppt
  refine not_negligible_const advantage_pure_true_uniformBool_ne_zero
    (negligible_of_le (hsec sample hsample D hD) fun n => ?_)
  have hReal : leakySenderBaseOT.sampledOTSenderRealGame sample D n = PMF.pure true := by
    simp [BaseOTFamily.sampledOTSenderRealGame, BitString.ofList, leakySenderBaseOT,
      sample, D, pmf_norm, PMF.map, Function.comp_def, PMF.bind_const]
  have hIdeal :
      leakySenderBaseOT.sampledOTSenderIdealGame sample D n = PMF.uniformOfFintype Bool := by
    simpa [BaseOTFamily.sampledOTSenderIdealGame, BitString.ofList, leakySenderBaseOT,
      sample, D, pmf_norm] using eval_sampleList_succ_eq_bit 0 false
  rw [hReal, hIdeal]

/-- A `BaseOTFamily` whose `receiverTranscript` exposes `m 0 true` (`[m 0 true 0]`) while `simOTR`
outputs `[]`. -/
noncomputable def leakyRecvBaseOT :
    BaseOTFamily (fun _ => BitString 1) (fun _ => 1) (fun _ => Equiv.refl _) where
  d _ := 1
  ot _ :=
    { exec := fun m γ => pure ⟨[], fun i => m i (γ i), [m ⟨0, by decide⟩ true ⟨0, by decide⟩]⟩
      failProb := 0
      correct := fun _ _ => by
        simp only [ProbComp.eval_pure, PMF.pure_map, ENNReal.coe_zero]
        exact CloseTo.refl _ }
  simOTS _ _ := pure []
  simOTR _ _ _ := pure []
  wordSimOTS _ _ := pure []
  wordSimOTR _ _ _ := pure []
  eval_wordSimOTS_eq _ _ := rfl
  eval_wordSimOTR_eq _ _ _ := rfl

/-- **`BaseOTFamily.SampledOTRecvInd` fails for `leakyRecvBaseOT`**: sampling a uniform unchosen
message `m1` with `choices := [false]` and comparing `c.trR.getD 0 false` against bit `0` of
`(c.m.getD 0 ⟨[], []⟩).m1` achieves advantage `1 / 2` at every security parameter. -/
theorem not_sampledOTRecvInd_leaky : ¬ leakyRecvBaseOT.SampledOTRecvInd := by
  intro hsec
  let sample : ℕ → ProbComp WordSampledOTInput := fun _ => do
    let m1 ← BitString.sampleList 1
    return ⟨[], [⟨[false], m1⟩], [false]⟩
  let D : ℕ → WordSampledOTRecvChal → ProbComp Bool :=
    fun _ c => pure (c.trR.getD 0 false == (c.m.getD 0 ⟨[], []⟩).m1.getD 0 false)
  have hsample : IsPPTOn encUnary encWordSampledOTInput sample := by
    dsimp only [sample]
    realize_ppt
  have hD : IsPPTOn encSampledOTRecvChalInput encBool (fun p => D p.1 p.2) := by
    dsimp only [D]
    realize_ppt
  refine not_negligible_const advantage_pure_true_uniformBool_ne_zero
    (negligible_of_le (hsec sample hsample D hD) fun n => ?_)
  have hReal : leakyRecvBaseOT.sampledOTRecvRealGame sample D n = PMF.pure true := by
    simp [BaseOTFamily.sampledOTRecvRealGame, BaseOTFamily.decodePairs, BaseOTFamily.encodePairs,
      leakyRecvBaseOT, sample, D, BitString.ofList, pmf_norm, PMF.map, Function.comp_def,
      PMF.bind_const]
  have hIdeal :
      leakyRecvBaseOT.sampledOTRecvIdealGame sample D n = PMF.uniformOfFintype Bool := by
    simpa [BaseOTFamily.sampledOTRecvIdealGame, BaseOTFamily.decodePairs, BaseOTFamily.encodePairs,
      leakyRecvBaseOT, sample, D, BitString.ofList, pmf_norm] using
      eval_sampleList_succ_eq_bit 0 false
  rw [hReal, hIdeal]

end ObliviousKEMNonvacuity

section RevGilboaOTNonvacuity

open Cslib.Crypto.Protocols.OT Cslib.Crypto.Protocols.VOLE

private def bitRingNV : BitRingFamily where
  Carrier _ := ZMod 2
  bitLen _ := 1
  equiv _ :=
    { toFun := fun x _ => BitString.bitEquiv x
      invFun := fun b => BitString.bitEquiv.symm (b 0)
      left_inv := fun x => by simp
      right_inv := fun b => funext fun i => by fin_cases i; simp }
  wordZero _ := [false]
  wordAdd _ a b := [a.getD 0 false ^^ b.getD 0 false]
  wordNeg _ a := [a.getD 0 false]
  wordMul _ a b := [a.getD 0 false && b.getD 0 false]
  wordAdd_length _ _ _ := le_rfl
  wordNeg_length _ _ := le_rfl
  wordMul_length _ _ _ := le_rfl
  wordZero_eq _ := rfl
  wordAdd_eq _ x y := by fin_cases x <;> fin_cases y <;> decide
  wordNeg_eq _ x := by fin_cases x <;> decide
  wordMul_eq _ x y := by fin_cases x <;> fin_cases y <;> decide

/-- A 1-instance `ZMod 2` Base-OT scheme that is perfectly correct (`failProb = 0`) yet leaks the
receiver's choice bit `γ 0` in `senderTranscript` and the sender's unchosen message `m 0 (!γ 0)` in
`receiverTranscript`. -/
private def secretLeakingOT : BaseOTScheme 1 (ZMod 2) (List Bool) (List Bool) where
  exec m γ := pure ⟨[γ 0], fun i => m i (γ i), [BitString.bitEquiv (m 0 (!γ 0))]⟩
  failProb := 0
  correct _ _ := by
    simp only [ProbComp.eval_pure, PMF.pure_map, ENNReal.coe_zero]
    exact CloseTo.refl _

private noncomputable def secretLeakingOTFam :
    BaseOTFamily bitRingNV.Carrier bitRingNV.bitLen bitRingNV.equiv where
  d _ := 1
  ot _ := secretLeakingOT
  simOTS _ _ := do
    let b ← ProbComp.uniform Bool
    return [b]
  simOTR _ _ _ := do
    let b ← ProbComp.uniform Bool
    return [b]
  wordSimOTS _ _ := do
    let b ← ProbComp.uniform Bool
    return [b]
  wordSimOTR _ _ _ := do
    let b ← ProbComp.uniform Bool
    return [b]
  eval_wordSimOTS_eq _ _ := rfl
  eval_wordSimOTR_eq _ _ _ := rfl

private noncomputable def secretLeakingRevFam : RevGilboaVOLEFamily where
  R := bitRingNV
  otFam :=
    { toBaseOTFamily := secretLeakingOTFam
      wordExec := fun _ m γ =>
        let p := m.getD 0 ⟨[], []⟩
        let g := γ.getD 0 false
        pure ⟨[g], [if g then p.m1 else p.m0],
          [if g then p.m0.getD 0 false else p.m1.getD 0 false]⟩
      eval_wordExec_eq := fun n m γ => by
        have hd : secretLeakingOTFam.d n = 1 := rfl
        have hExec : (secretLeakingOTFam.ot n).exec m γ =
            pure ⟨[γ ⟨0, by omega⟩], fun i => m i (γ i),
              [BitString.bitEquiv (m ⟨0, by omega⟩ (!γ ⟨0, by omega⟩))]⟩ := rfl
        rw [hExec]
        simp only [ProbComp.eval_pure, PMF.pure_map, List.getD_eq_getElem?_getD]
        change PMF.pure (WordBaseOTExecResult.mk [γ ⟨0, by omega⟩]
            [if γ ⟨0, by omega⟩ then [BitString.bitEquiv (m ⟨0, by omega⟩ true)]
              else [BitString.bitEquiv (m ⟨0, by omega⟩ false)]]
            [if γ ⟨0, by omega⟩ then BitString.bitEquiv (m ⟨0, by omega⟩ false)
              else BitString.bitEquiv (m ⟨0, by omega⟩ true)]) =
          PMF.pure (WordBaseOTExecResult.mk [γ ⟨0, by omega⟩]
            [[BitString.bitEquiv (m ⟨0, by omega⟩ (γ ⟨0, by omega⟩))]]
            [BitString.bitEquiv (m ⟨0, by omega⟩ (!γ ⟨0, by omega⟩))])
        cases γ ⟨0, by omega⟩ <;> simp }
  dNeZero _ := ⟨by simp [secretLeakingOTFam]⟩
  t _ := 1
  pow2 _ _ := 1
  wordPow2 _ := [[true]]
  wordPow2_eq _ := by
    simp [BitRingFamily.encodeVec, BitRingFamily.encodeElem, bitRingNV, BitString.bitEquiv]
    rfl

private theorem uniformBool_bind_pure_beq (b0 : Bool) :
    (PMF.uniformOfFintype Bool).bind (fun b => PMF.pure (b == b0)) =
      PMF.uniformOfFintype Bool := by
  ext y
  simp only [PMF.bind_apply, PMF.uniformOfFintype_apply, PMF.pure_apply, tsum_fintype,
    Fintype.sum_bool]
  cases b0 <;> cases y <;> simp

private theorem not_negligible_sampleUniformInterval_half {gReal gIdeal : ℕ → Game}
    (hReal : ∀ n, gReal n = (ProbComp.eval (ProbComp.sampleUniformInterval 1 n)).bind fun j? =>
      match j? with
      | none => PMF.pure false
      | some j => if j < 1 then PMF.pure true else PMF.pure false)
    (hIdeal : ∀ n, gIdeal n = (ProbComp.eval (ProbComp.sampleUniformInterval 1 n)).bind fun j? =>
      match j? with
      | none => PMF.pure false
      | some j => if j < 1 then PMF.uniformOfFintype Bool else PMF.pure false) :
    ¬ Negligible fun n => Game.advantage (gReal n) (gIdeal n) := by
  intro hneg
  refine not_negligible_const (show (1 / 4 : ℝ≥0) ≠ 0 by norm_num)
    (negligible_of_le (hneg.shift 1) fun n => ?_)
  let μ := ProbComp.eval (ProbComp.sampleUniformInterval 1 (n + 1))
  have hzero : ∀ j ≠ 0, μ (some j) = 0 := fun j hj => by
    by_contra hne
    have hlt := ProbComp.lt_of_mem_support_sampleUniformInterval ((PMF.mem_support_iff _ _).mpr hne)
    omega
  have hsum : μ none + μ (some 0) = 1 := by
    have h1 := μ.tsum_coe
    rw [tsum_eq_sum (s := ({none, some 0} : Finset (Option ℕ))) fun x hx => by
      rcases x with _ | j
      · exact absurd (by simp) hx
      · by_cases hj : j = 0
        · subst hj
          exact absurd (by simp) hx
        · exact hzero j hj] at h1
    simpa using h1
  have hReal_eq : gReal (n + 1) true = μ (some 0) := by
    rw [hReal (n + 1), PMF.bind_apply, tsum_eq_single (some 0) fun x hx => by
      rcases x with _ | j
      · simp
      · have hj : j ≠ 0 := by simpa using hx
        simp [Nat.not_lt.mpr (Nat.pos_of_ne_zero hj)]]
    simp [μ]
  have hIdeal_eq : gIdeal (n + 1) true = (2 : ℝ≥0∞)⁻¹ * μ (some 0) := by
    rw [hIdeal (n + 1), PMF.bind_apply, tsum_eq_single (some 0) fun x hx => by
      rcases x with _ | j
      · simp
      · have hj : j ≠ 0 := by simpa using hx
        simp [Nat.not_lt.mpr (Nat.pos_of_ne_zero hj)]]
    simp [μ, PMF.uniformOfFintype_apply, mul_comm]
  have hge : (1 / 2 : ℝ≥0) ≤ (μ (some 0)).toNNReal := by
    have h1 := congrArg ENNReal.toNNReal hsum
    rw [ENNReal.toNNReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
      ENNReal.toNNReal_one] at h1
    have hle : (μ none).toNNReal ≤ 1 / 2 := by
      refine (ENNReal.toNNReal_mono (ENNReal.pow_ne_top (by simp))
        (ProbComp.eval_sampleUniformInterval_none_le (bound := 1) Nat.one_pos (n + 1))).trans ?_
      have hpow : (2 : ℝ≥0) ≤ (2 : ℝ≥0) ^ (n + 1) := by
        simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ≥0) ≤ 2) (Nat.succ_pos n)
      simpa [one_div, ENNReal.toNNReal_inv, ENNReal.toNNReal_pow, ENNReal.toNNReal_ofNat] using
        inv_anti₀ (by norm_num) hpow
    refine le_of_add_le_add_left (a := (μ none).toNNReal) ?_
    calc (μ none).toNNReal + 1 / 2 ≤ 1 / 2 + 1 / 2 := add_le_add hle le_rfl
      _ = (μ none).toNNReal + (μ (some 0)).toNNReal := by rw [h1]; norm_num
  rw [Game.advantage, NNReal.nnDist_eq, Game.succProbability, Game.succProbability,
    hReal_eq, hIdeal_eq, ENNReal.toNNReal_mul, ENNReal.toNNReal_inv, ENNReal.toNNReal_ofNat]
  refine le_trans ?_ (le_max_left _ _)
  refine le_tsub_of_add_le_right ?_
  calc (1 / 4 : ℝ≥0) + 2⁻¹ * (μ (some 0)).toNNReal
      = 2⁻¹ * (1 / 2 : ℝ≥0) + 2⁻¹ * (μ (some 0)).toNNReal := by norm_num
    _ ≤ 2⁻¹ * (μ (some 0)).toNNReal + 2⁻¹ * (μ (some 0)).toNNReal :=
        add_le_add (mul_le_mul_right hge _) le_rfl
    _ = (μ (some 0)).toNNReal := by
        rw [← add_mul, show (2⁻¹ + 2⁻¹ : ℝ≥0) = 1 by norm_num, one_mul]

/-- `RevGilboaVOLEFamily.BlockOTSenderInd` fails for `secretLeakingRevFam` at
`(delta := [false], γ := [[true]])`: `senderTranscript` leaks the receiver's choice bit
`γ 0 0 = true` while `simOTS` outputs a uniform bit, achieving advantage `≥ 1 / 4` for `n ≥ 1`. -/
theorem not_blockOTSenderInd_secretLeaking :
    ¬ secretLeakingRevFam.BlockOTSenderInd (fun _ => [false]) (fun _ => [[true]]) := by
  intro h
  let A : ℕ → WordBlockOTSenderChal → ProbComp Bool := fun _ c => pure (c.trS.getD 0 false)
  have hA : IsPPTOn encBlockOTSenderChalInput encBool (fun p => A p.1 p.2) := by
    dsimp only [A]
    realize_ppt
  refine not_negligible_sampleUniformInterval_half (fun n => ?_) (fun n => ?_) (h A hA)
  · have ht : secretLeakingRevFam.t n = 1 := rfl
    simp only [RevGilboaVOLEFamily.blockOTSenderRealGame, ht, A, ProbComp.eval_bind]
    refine congrArg (PMF.bind _) (funext fun j? => ?_)
    cases j? with
    | none => simp
    | some j =>
      by_cases hj : j < 1
      · have hd : secretLeakingRevFam.otFam.d n = 1 := rfl
        have hExec : (secretLeakingRevFam.otFam.ot n).exec =
            fun m γ => pure ⟨[γ ⟨0, by omega⟩], fun i => m i (γ i),
              [BitString.bitEquiv (m ⟨0, by omega⟩ (!γ ⟨0, by omega⟩))]⟩ := rfl
        have hG : secretLeakingRevFam.typedGamma (fun _ => [[true]]) n ⟨j, hj⟩ ⟨0, by omega⟩ =
            true := by
          obtain rfl : j = 0 := by omega
          rfl
        simp only [hj, ↓reduceDIte, ↓reduceIte, hExec, hG, ProbComp.eval_bind, ProbComp.eval_pure,
          PMF.pure_bind, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some,
          PMF.bind_const]
      · simp [hj]
  · have ht : secretLeakingRevFam.t n = 1 := rfl
    simp only [RevGilboaVOLEFamily.blockOTSenderIdealGame, ht, A, ProbComp.eval_bind]
    refine congrArg (PMF.bind _) (funext fun j? => ?_)
    cases j? with
    | none => simp
    | some j =>
      by_cases hj : j < 1
      · have hSim : secretLeakingRevFam.otFam.simOTS n =
            fun _ => ProbComp.uniform Bool >>= fun b => pure [b] := rfl
        simp only [hj, ↓reduceDIte, ↓reduceIte, hSim, ProbComp.eval_bind, ProbComp.eval_pure,
          ProbComp.eval_uniform, PMF.bind_bind, PMF.pure_bind, List.getD_eq_getElem?_getD,
          List.getElem?_cons_zero, Option.getD_some, PMF.bind_pure, PMF.bind_const]
      · simp [hj]

/-- `RevGilboaVOLEFamily.BlockOTRecvInd` fails for `secretLeakingRevFam` at
`(delta := [false], γ := [[true]])`: `receiverTranscript` leaks the unchosen message `m 0 false`
while `simOTR` outputs a uniform bit; comparing `c.trR[0]` against `(c.m[0]).m0[0]` achieves
advantage `≥ 1 / 4` for `n ≥ 1`. -/
theorem not_blockOTRecvInd_secretLeaking :
    ¬ secretLeakingRevFam.BlockOTRecvInd (fun _ => [false]) (fun _ => [[true]]) := by
  intro h
  let A : ℕ → WordBlockOTRecvChal → ProbComp Bool :=
    fun _ c => pure (c.trR.getD 0 false == (c.m.getD 0 ⟨[], []⟩).m0.getD 0 false)
  have hA : IsPPTOn encBlockOTRecvChalInput encBool (fun p => A p.1 p.2) := by
    dsimp only [A]
    realize_ppt
  refine not_negligible_sampleUniformInterval_half (fun n => ?_) (fun n => ?_) (h A hA)
  · have ht : secretLeakingRevFam.t n = 1 := rfl
    simp only [RevGilboaVOLEFamily.blockOTRecvRealGame, ht, A, ProbComp.eval_bind]
    refine congrArg (PMF.bind _) (funext fun j? => ?_)
    cases j? with
    | none => simp
    | some j =>
      by_cases hj : j < 1
      · have hd : secretLeakingRevFam.otFam.d n = 1 := rfl
        have hbl : secretLeakingRevFam.R.bitLen n = 1 := rfl
        have hExec : (secretLeakingRevFam.otFam.ot n).exec =
            fun m γ => pure ⟨[γ ⟨0, by omega⟩], fun i => m i (γ i),
              [secretLeakingRevFam.R.equiv n (m ⟨0, by omega⟩ (!γ ⟨0, by omega⟩))
                ⟨0, by omega⟩]⟩ := rfl
        have hG : secretLeakingRevFam.typedGamma (fun _ => [[true]]) n ⟨j, hj⟩ ⟨0, by omega⟩ =
            true := by
          obtain rfl : j = 0 := by omega
          rfl
        have hM0 : ∀ m : Fin (secretLeakingRevFam.otFam.d n) → Bool →
              secretLeakingRevFam.R.Carrier n,
            ((secretLeakingRevFam.otFam.encodePairs n m).getD 0 ⟨[], []⟩).m0.getD 0 false =
              secretLeakingRevFam.R.equiv n (m ⟨0, by omega⟩ false) ⟨0, by omega⟩ := fun m => rfl
        simp only [hj, ↓reduceDIte, ↓reduceIte, hExec, hG, Bool.not_true, ProbComp.eval_bind,
          ProbComp.eval_pure, PMF.pure_bind]
        simp_rw [hM0]
        simp [List.getD_eq_getElem?_getD, PMF.bind_const]
      · simp [hj]
  · have ht : secretLeakingRevFam.t n = 1 := rfl
    simp only [RevGilboaVOLEFamily.blockOTRecvIdealGame, ht, A, ProbComp.eval_bind]
    refine congrArg (PMF.bind _) (funext fun j? => ?_)
    cases j? with
    | none => simp
    | some j =>
      by_cases hj : j < 1
      · have hSim : secretLeakingRevFam.otFam.simOTR n =
            fun _ _ => ProbComp.uniform Bool >>= fun b => pure [b] := rfl
        simp only [hj, ↓reduceDIte, ↓reduceIte, hSim, ProbComp.eval_bind, ProbComp.eval_pure,
          ProbComp.eval_uniform, PMF.bind_bind, PMF.pure_bind, List.getD_eq_getElem?_getD,
          List.getElem?_cons_zero, Option.getD_some, uniformBool_bind_pure_beq, PMF.bind_const]
      · simp [hj]

end RevGilboaOTNonvacuity

section GilboaOTNonvacuity

open Cslib.Crypto.Protocols.OT Cslib.Crypto.Protocols.VOLE

/-- `BaseOTFamily.RandSeedOTSenderInd` fails for `secretLeakingOTFam` at `δ _ := [true]`:
`senderTranscript` leaks the receiver's choice bit `γ 0 = true` while `simOTS` outputs a uniform
bit, giving advantage `1 / 2` at every security parameter `n`. -/
theorem not_randSeedOTSenderInd_secretLeaking :
    ¬ secretLeakingOTFam.RandSeedOTSenderInd (fun _ => [true]) := by
  intro h
  let A : ℕ → WordOTSenderChal → ProbComp Bool := fun _ c => pure (c.trS.getD 0 false)
  have hA : IsPPTOn encOTSenderChalInput encBool (fun p => A p.1 p.2) := by
    dsimp only [A]; realize_ppt
  refine not_negligible_const advantage_pure_true_uniformBool_ne_zero
    (negligible_of_le (h A hA) fun n => ?_)
  have hReal : secretLeakingOTFam.otSenderRealGame (fun _ => [true]) A n = PMF.pure true := by
    have hd : secretLeakingOTFam.d n = 1 := rfl
    have hExec : (secretLeakingOTFam.ot n).exec =
        fun m γ => pure ⟨[γ ⟨0, by omega⟩], fun i => m i (γ i),
          [BitString.bitEquiv (m ⟨0, by omega⟩ (!γ ⟨0, by omega⟩))]⟩ := rfl
    have hCh : BitString.ofList (secretLeakingOTFam.d n) [true] ⟨0, by omega⟩ = true := rfl
    simp only [BaseOTFamily.otSenderRealGame, hExec, hCh, A, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.pure_bind, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
      Option.getD_some, PMF.bind_const]
  have hIdeal : secretLeakingOTFam.otSenderIdealGame (fun _ => [true]) A n =
      PMF.uniformOfFintype Bool := by
    have hSim : secretLeakingOTFam.simOTS n =
        fun _ => ProbComp.uniform Bool >>= fun b => pure [b] := rfl
    simp only [BaseOTFamily.otSenderIdealGame, hSim, A, ProbComp.eval_bind, ProbComp.eval_pure,
      ProbComp.eval_uniform, PMF.bind_bind, PMF.pure_bind, List.getD_eq_getElem?_getD,
      List.getElem?_cons_zero, Option.getD_some, PMF.bind_pure, PMF.bind_const]
  dsimp only
  rw [hReal, hIdeal]

/-- `BaseOTFamily.RandSeedOTRecvInd` fails for `secretLeakingOTFam` at `δ _ := [true]`:
`receiverTranscript` leaks the unchosen message `m 0 false` while `simOTR` outputs a uniform bit;
comparing `c.trR[0]` against `(c.m[0]).m0[0]` achieves advantage `1 / 2` at every `n`. -/
theorem not_randSeedOTRecvInd_secretLeaking :
    ¬ secretLeakingOTFam.RandSeedOTRecvInd (fun _ => [true]) := by
  intro h
  let A : ℕ → WordOTRecvChal → ProbComp Bool :=
    fun _ c => pure (c.trR.getD 0 false == (c.m.getD 0 ⟨[], []⟩).m0.getD 0 false)
  have hA : IsPPTOn encOTRecvChalInput encBool (fun p => A p.1 p.2) := by
    dsimp only [A]; realize_ppt
  refine not_negligible_const advantage_pure_true_uniformBool_ne_zero
    (negligible_of_le (h A hA) fun n => ?_)
  have hReal : secretLeakingOTFam.otRecvRealGame (fun _ => [true]) A n = PMF.pure true := by
    have hd : secretLeakingOTFam.d n = 1 := rfl
    have hExec : (secretLeakingOTFam.ot n).exec =
        fun m γ => pure ⟨[γ ⟨0, by omega⟩], fun i => m i (γ i),
          [BitString.bitEquiv (m ⟨0, by omega⟩ (!γ ⟨0, by omega⟩))]⟩ := rfl
    have hCh : BitString.ofList (secretLeakingOTFam.d n) [true] ⟨0, by omega⟩ = true := rfl
    have hM0 : ∀ k : Fin (secretLeakingOTFam.d n) → Bool → bitRingNV.Carrier n,
        ((secretLeakingOTFam.encodePairs n k).getD 0 ⟨[], []⟩).m0.getD 0 false =
          BitString.bitEquiv (k ⟨0, by omega⟩ false) := fun k => rfl
    simp only [BaseOTFamily.otRecvRealGame, hExec, hCh, Bool.not_true, A, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.pure_bind]
    simp_rw [hM0]
    simp [List.getD_eq_getElem?_getD, PMF.bind_const]
  have hIdeal : secretLeakingOTFam.otRecvIdealGame (fun _ => [true]) A n =
      PMF.uniformOfFintype Bool := by
    have hSim : secretLeakingOTFam.simOTR n =
        fun _ _ => ProbComp.uniform Bool >>= fun b => pure [b] := rfl
    simp only [BaseOTFamily.otRecvIdealGame, hSim, A, ProbComp.eval_bind, ProbComp.eval_pure,
      ProbComp.eval_uniform, PMF.bind_bind, PMF.pure_bind, List.getD_eq_getElem?_getD,
      List.getElem?_cons_zero, Option.getD_some, uniformBool_bind_pure_beq, PMF.bind_const]
  dsimp only
  rw [hReal, hIdeal]

private noncomputable def constZeroFwdFam : GilboaVOLEFamily where
  R := bitVecRingFamily
  charTwo := bitVecRingFamily_charTwo
  Seed n := bitVecRingFamily.Carrier n
  seedLen n := n + 1
  seedEquiv := bitVecRingFamily.equiv
  otFam :=
    { d := fun n => n + 1
      ot := fun n => idealBaseOTScheme (n + 1) ([] : List Bool) ([] : List Bool)
      simOTS := fun _ _ => pure []
      simOTR := fun _ _ _ => pure []
      wordSimOTS := fun _ _ => pure []
      wordSimOTR := fun _ _ _ => pure []
      eval_wordSimOTS_eq := fun _ _ => rfl
      eval_wordSimOTR_eq := fun _ _ _ => rfl }
  t _ := 1
  pow2 n i := Pi.single i (1 : ZMod 2)
  wordPow2 n := BitString.listSingles (n + 1)
  wordPow2_eq n := (bitVecRingFamily_encodeVec_single n).symm
  G _ := ⟨fun _ _ => 0⟩
  wordG n _ := [bitVecRingFamily.wordZero n]
  wordG_eq n _ := by
    simp [BitRingFamily.encodeVec, bitVecRingFamily.wordZero_eq n]
    rfl

/-- `GilboaVOLEFamily.WordPRGSecure` fails for `constZeroFwdFam` (constant-zero generator on
`bitVecRingFamily` with `t n = 1`): the uniform strict-PPT word distinguisher testing whether
entry `0` equals `List.replicate (n + 1) false` accepts every real output with probability `1`
and a uniform output with probability `2^{-(n + 1)}`, achieving advantage `1 - 2^{-(n + 1)} ≥ 1 / 2`
at every security parameter `n`. -/
theorem not_wordPRGSecure_constZero : ¬ constZeroFwdFam.WordPRGSecure := by
  intro h
  let W : ℕ → List (List Bool) → ProbComp Bool :=
    fun n ws => pure (ws.getD 0 [] == List.replicate (n + 1) false)
  have hW : IsPPTOn encWordVecInput encBool (fun p => W p.1 p.2) := by
    dsimp only [W]; realize_ppt
  let A : ∀ n, PRG.Adversary (Fin (constZeroFwdFam.t n) → constZeroFwdFam.R.Carrier n) :=
    fun n v => ProbComp.eval (W n (constZeroFwdFam.R.vecEncoding n (constZeroFwdFam.t n) v))
  have hneg := (PRG.Family.secure_iff_indistinguishable _ _).mp h A ⟨W, hW, fun _ _ => rfl⟩
  refine not_negligible_const (show (1 / 2 : ℝ≥0) ≠ 0 by norm_num)
    (negligible_of_le hneg fun n => ?_)
  have h0 : bitVecRingFamily.encodeElem n (0 : bitVecRingFamily.Carrier n) =
      List.replicate (n + 1) false := (bitVecRingFamily.wordZero_eq n).symm
  have hA0 : A n 0 = PMF.pure true := by
    change PMF.pure ((bitVecRingFamily.encodeVec n (0 : Fin 1 → bitVecRingFamily.Carrier n)).getD 0
      [] == List.replicate (n + 1) false) = PMF.pure true
    simp [BitRingFamily.encodeVec, h0]
  have hReal : ((constZeroFwdFam.G n).realExperiment (A n) true).toNNReal = 1 := by
    change (((PMF.uniformOfFintype (bitVecRingFamily.Carrier n)).map (fun _ => 0)).bind
      (A n) true).toNNReal = 1
    simp [PMF.bind_map, hA0]
  have hIdeal : (PRG.Generator.idealExperiment (A n) true).toNNReal ≤ 1 / 2 := by
    have hprob : PRG.Generator.idealExperiment (A n) true =
        (Fintype.card (Fin (constZeroFwdFam.t n) → constZeroFwdFam.R.Carrier n) : ℝ≥0∞)⁻¹ := by
      simp only [PRG.Generator.idealExperiment, PMF.bind_apply, PMF.uniformOfFintype_apply]
      rw [tsum_eq_single (0 : Fin (constZeroFwdFam.t n) → constZeroFwdFam.R.Carrier n)]
      · simp [hA0]
      · intro v hv
        have hne : bitVecRingFamily.encodeElem n (v ⟨0, Nat.one_pos⟩) ≠
            List.replicate (n + 1) false := by
          rw [← h0]; intro hc
          refine hv (funext fun ⟨i, hi⟩ => ?_)
          have hi0 : i = 0 := by change i < 1 at hi; omega
          subst hi0
          rw [← bitVecRingFamily.decodeElem_encodeElem n (v ⟨0, Nat.one_pos⟩), hc,
            BitRingFamily.decodeElem_encodeElem]
          rfl
        have ht : 0 < constZeroFwdFam.t n := Nat.one_pos
        have hAv : A n v = PMF.pure false := by
          refine congrArg PMF.pure ?_
          change ((bitVecRingFamily.encodeVec n v).getD 0 [] ==
            List.replicate (n + 1) false) = false
          simp only [BitRingFamily.encodeVec, List.getD_eq_getElem?_getD, List.getElem?_ofFn, ht,
            ↓reduceDIte, Option.getD_some]
          exact beq_eq_false_iff_ne.mpr hne
        simp [hAv]
    have hcard : 2 ≤ Fintype.card (Fin (constZeroFwdFam.t n) → constZeroFwdFam.R.Carrier n) := by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_congr (constZeroFwdFam.R.equiv n),
        Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      change 2 ≤ (2 ^ (n + 1)) ^ 1
      simpa using Nat.le_self_pow (Nat.succ_ne_zero n) 2
    rw [hprob, ENNReal.toNNReal_inv, ENNReal.toNNReal_natCast, one_div]
    exact inv_anti₀ (by norm_num) (by exact_mod_cast hcard)
  rw [Game.advantage, NNReal.nnDist_eq, Game.succProbability, Game.succProbability, hReal]
  refine le_trans (le_tsub_of_add_le_right ?_) (le_max_left _ _)
  exact (add_le_add le_rfl hIdeal).trans (by norm_num)

end GilboaOTNonvacuity

section SPVOLEOTNonvacuity

open Cslib.Crypto.Protocols.OT Cslib.Crypto.Protocols.VOLE

/-- A 1-instance `BitString n` Base-OT scheme (`failProb = 0`) leaking the receiver's choice bit
`γ 0` in `senderTranscript` and bit `0` of the sender's unchosen message `m 0 (!γ 0)` in
`receiverTranscript`. -/
private def secretLeakingSPVOLEOT (n : ℕ) :
    BaseOTScheme 1 (BitString n) (List Bool) (List Bool) where
  exec m γ := pure ⟨[γ 0], fun i => m i (γ i), [(List.ofFn (m 0 (!(γ 0)))).getD 0 false]⟩
  failProb := 0
  correct _ _ := by
    simp only [ProbComp.eval_pure, PMF.pure_map, ENNReal.coe_zero]
    exact CloseTo.refl _

private noncomputable def secretLeakingSPVOLEFam : SPVOLEFamily where
  R := bitVecRingFamilyOf id
  hbitLen _ := rfl
  generator s := s ++ s
  genLen n := 2 * n
  hgenLen s := by simp; omega
  hdouble _ := le_rfl
  otFam :=
    { d := fun _ => 1
      ot := secretLeakingSPVOLEOT
      simOTS := fun _ _ => do
        let b ← ProbComp.uniform Bool
        return [b]
      simOTR := fun _ _ _ => do
        let b ← ProbComp.uniform Bool
        return [b]
      wordSimOTS := fun _ _ => do
        let b ← ProbComp.uniform Bool
        return [b]
      wordSimOTR := fun _ _ _ => do
        let b ← ProbComp.uniform Bool
        return [b]
      eval_wordSimOTS_eq := fun _ _ => rfl
      eval_wordSimOTR_eq := fun _ _ _ => rfl }

/-- `SPVOLEFamily.LevelSumOTSenderInd` fails for `secretLeakingSPVOLEFam` at `α _ := [false]`:
`senderTranscript` leaks the OT choice bit `!(α 0) = true` while `simOTS` outputs a uniform bit,
giving advantage `1 / 2` at every security parameter `n`. -/
theorem not_levelSumOTSenderInd_secretLeaking :
    ¬ secretLeakingSPVOLEFam.LevelSumOTSenderInd (fun _ => [false]) := by
  intro h
  let A : ℕ → WordLevelSumOTSenderChal → ProbComp Bool := fun _ c => pure (c.trS.getD 0 false)
  have hA : IsPPTOn encLevelSumOTSenderChalInput encBool (fun p => A p.1 p.2) := by
    dsimp only [A]; realize_ppt
  refine not_negligible_const advantage_pure_true_uniformBool_ne_zero
    (negligible_of_le (h A hA) fun n => ?_)
  have hReal : secretLeakingSPVOLEFam.levelSumOTSenderRealGame (fun _ => [false]) A n =
      PMF.pure true := by
    simp only [SPVOLEFamily.levelSumOTSenderRealGame, secretLeakingSPVOLEFam,
      secretLeakingSPVOLEOT, SPVOLEFamily.typedAlpha, BitString.ofList, A, pmf_norm,
      ProbComp.eval_uniform, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some]
    exact PMF.map_const _ _
  have hIdeal : secretLeakingSPVOLEFam.levelSumOTSenderIdealGame (fun _ => [false]) A n =
      PMF.uniformOfFintype Bool := by
    simp [SPVOLEFamily.levelSumOTSenderIdealGame, secretLeakingSPVOLEFam, A,
      pmf_norm, ProbComp.eval_uniform, PMF.bind_const]
  rw [hReal, hIdeal]

/-- `SPVOLEFamily.LevelSumOTRecvInd` fails for `secretLeakingSPVOLEFam` at `α _ := [false]`:
`receiverTranscript` leaks bit `0` of the unchosen message `m 0 false` while `simOTR` outputs a
uniform bit; comparing `c.trR[0]` against `(c.m[0]).m0[0]` achieves advantage `1 / 2` at every
security parameter `n`. -/
theorem not_levelSumOTRecvInd_secretLeaking :
    ¬ secretLeakingSPVOLEFam.LevelSumOTRecvInd (fun _ => [false]) := by
  intro h
  let A : ℕ → WordLevelSumOTRecvChal → ProbComp Bool :=
    fun _ c => pure (c.trR.getD 0 false == (c.m.getD 0 ⟨[], []⟩).m0.getD 0 false)
  have hA : IsPPTOn encLevelSumOTRecvChalInput encBool (fun p => A p.1 p.2) := by
    dsimp only [A]; realize_ppt
  refine not_negligible_const advantage_pure_true_uniformBool_ne_zero
    (negligible_of_le (h A hA) fun n => ?_)
  have hReal : secretLeakingSPVOLEFam.levelSumOTRecvRealGame (fun _ => [false]) A n =
      PMF.pure true := by
    have hExec : ∀ (m : Fin (secretLeakingSPVOLEFam.d n) → Bool → BitString n)
        (γ : Fin (secretLeakingSPVOLEFam.d n) → Bool),
        (secretLeakingSPVOLEFam.otFam.ot n).exec m γ =
          pure ⟨[γ ⟨0, Nat.zero_lt_one⟩], fun i => m i (γ i),
            [(List.ofFn (m ⟨0, Nat.zero_lt_one⟩ (!(γ ⟨0, Nat.zero_lt_one⟩)))).getD 0 false]⟩ :=
      fun _ _ => rfl
    have hCh : secretLeakingSPVOLEFam.typedAlpha (fun _ => [false]) n ⟨0, Nat.zero_lt_one⟩ =
        false := rfl
    have hM0 : ∀ m : Fin (secretLeakingSPVOLEFam.d n) → Bool → BitString n,
        ((secretLeakingSPVOLEFam.otFam.encodePairs n m).getD 0 ⟨[], []⟩).m0 =
          List.ofFn (m ⟨0, Nat.zero_lt_one⟩ false) := fun _ => rfl
    simp only [SPVOLEFamily.levelSumOTRecvRealGame, hExec, hCh, Bool.not_false, Bool.not_true,
      A, pmf_norm, ProbComp.eval_uniform]
    simp_rw [hM0]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some,
      beq_self_eq_true]
    exact PMF.map_const _ _
  have hIdeal : secretLeakingSPVOLEFam.levelSumOTRecvIdealGame (fun _ => [false]) A n =
      PMF.uniformOfFintype Bool := by
    have hSim : ∀ γ ch, secretLeakingSPVOLEFam.otFam.simOTR n γ ch =
        (ProbComp.uniform Bool >>= fun b => pure [b]) := fun _ _ => rfl
    simp only [SPVOLEFamily.levelSumOTRecvIdealGame, hSim, A, ProbComp.eval_bind,
      ProbComp.eval_pure, ProbComp.eval_uniform, PMF.bind_bind, PMF.pure_bind,
      List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some,
      uniformBool_bind_pure_beq, PMF.bind_const]
  rw [hReal, hIdeal]

end SPVOLEOTNonvacuity

section RingDualLPNNonvacuity

open Cslib.Crypto.Protocols.VOLE

/-- All-zero 1-block, length-1 `RegularRingCode` over `bitVecRingFamilyOf id`. -/
private def zeroRingCode : RegularRingCode (bitVecRingFamilyOf id) where
  blocks _ := 1
  blockDepth _ := 1
  length _ := 1
  column n _ _ := [(bitVecRingFamilyOf id).wordZero n]

/-- `RegularRingCode.RingDualLPN` fails for `zeroRingCode` on `bitVecRingFamilyOf id`: checking
whether bit `0` of syndrome coordinate `0` is `false` accepts every real syndrome at `n + 1` with
probability `1` and a uniform output with probability `1 / 2`, achieving advantage `1 / 2` at every
positive security parameter. -/
theorem not_ringDualLPN_zeroCode : ¬ zeroRingCode.RingDualLPN := by
  intro h
  let D : ℕ → List (List Bool) → ProbComp Bool := fun _ ws => pure !((ws.getD 0 []).getD 0 true)
  have hD : IsPPTOn encWordVecInput encBool fun p => D p.1 p.2 := by dsimp only [D]; realize_ppt
  refine not_negligible_const advantage_pure_true_uniformBool_ne_zero
    (negligible_of_le ((h D hD).shift 1) fun n => ?_)
  have hReal : zeroRingCode.ringDualLPNRealGame D (n + 1) = PMF.pure true := by
    have hH : zeroRingCode.parityCheckMatrixAt (n + 1) 1 = 0 := by
      ext i j
      simp only [RegularRingCode.parityCheckMatrixAt, zeroRingCode, Matrix.zero_apply,
        List.getD_eq_getElem?_getD, Fin.eq_zero i, Fin.val_zero, List.getElem?_cons_zero,
        Option.getD_some, (bitVecRingFamilyOf id).wordZero_eq]
      exact (bitVecRingFamilyOf id).decodeElem_encodeElem (n + 1) 0
    have hsyn (offs ws : List (List Bool)) :
        zeroRingCode.syndrome (n + 1) offs ws = [List.replicate (n + 1) false] := by
      rw [zeroRingCode.syndrome_of_raw_eq (n + 1) 1 rfl offs ws, hH, Matrix.zero_mulVec]
      change List.ofFn (fun _ : Fin 1 =>
        (bitVecRingFamilyOf id).encodeElem (n + 1) 0) = [List.replicate (n + 1) false]
      rw [List.ofFn_succ, List.ofFn_zero, BitRingFamily.encodeElem,
        ← (bitVecRingFamilyOf id).wordZero_eq]
      rfl
    simp only [RegularRingCode.ringDualLPNRealGame, RegularRingCode.syndromeSample,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, hsyn, D, List.getD_eq_getElem?_getD,
      List.getElem?_cons_zero, Option.getD_some, List.replicate_succ, Bool.not_false,
      PMF.bind_const]
  have hIdeal : zeroRingCode.ringDualLPNIdealGame D (n + 1) = PMF.uniformOfFintype Bool := by
    have hbit : (PMF.uniformOfFintype (BitString (n + 1))).map (fun u => u 0) =
        PMF.uniformOfFintype Bool := by
      rw [← PMF.pi_uniformOfFintype, PMF.pi_map_eval]
    have hnot : (PMF.uniformOfFintype Bool).map Bool.not = PMF.uniformOfFintype Bool := by
      ext b; cases b <;> simp [PMF.map_apply, tsum_fintype, PMF.uniformOfFintype_apply]
    simp only [RegularRingCode.ringDualLPNIdealGame, RegularRingCode.uniformSample, zeroRingCode,
      bitVecRingFamilyOf, List.range_one, List.mapM_cons, List.mapM_nil, BitString.eval_sampleList,
      BitString.uniformList, pmf_norm, Function.comp_def, D, List.getD_eq_getElem?_getD,
      List.getElem?_cons_zero, Option.getD_some, List.ofFn_succ, id_eq]
    change (PMF.uniformOfFintype (BitString (n + 1))).bind
      (PMF.pure ∘ (Bool.not ∘ fun u => u 0)) = _
    rw [PMF.bind_pure_comp, ← PMF.map_comp, hbit, hnot]
  rw [hReal, hIdeal]

end RingDualLPNNonvacuity

end CslibFrontierTests.Crypto.AssumptionNonvacuity
