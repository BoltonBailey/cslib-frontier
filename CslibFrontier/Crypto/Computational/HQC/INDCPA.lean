/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.TwoStage
public import CslibFrontier.Crypto.Game.HiddenBit
public import CslibFrontier.Crypto.Primitives.HQC.PKE
import CslibFrontier.Probability.PMF.Pointwise
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.UniformRelabel

/-!
# Ideal-core finite IND-CPA algebraic step for HQC-PKE

Intermediate uncertified algebraic step toward #4987 (#5281, #5290, #5293), not [HQC2026],
Theorem 6.3, Equation (10): this module proves the finite two-hop game identities and triangle
inequality after [HQC2026], Theorem 6.3, printed pp. 61--64, for the idealized expanded-value
HQC-PKE core without PPT or native-QPPT efficiency certificates on `twoDQCSDDistinguisher` or
`threeDQCSDDistinguisher` and without connecting to `Cslib.Crypto.HQC.NativeQuantumTwoDQCSDP`
or `Cslib.Crypto.HQC.NativeQuantumThreeDQCSDPT`. The adversary is a `Cslib.Crypto.TwoStage`:
after receiving the public key it chooses both challenge messages and a saved state, then guesses
from that state and the challenge ciphertext. Thus the messages may depend on the key, unlike the
fixed-message `ExplicitCoinPKE.indCpaGame` experiment.

The source defines the public parity `b₁` from the sampled public word. Accordingly the DQCSD
laws below mix both fixed-parity branches rather than silently fixing one. The first reduction
replaces the public syndrome using 2-DQCSD-P. The second reads the public key and masked
ciphertext as one 3-DQCSD-PT sample; this hop assumes `ωᵣ = ωₑ`, as in the source parameter
sets. A uniform comparison sample masks the selected encoded message, so the final game wins
with probability exactly one half.

The bound `indCpaAdvantage_idealCore_le` is only an uncertified exact finite probability triangle
inequality. [HQC2026] gives no gate, query, or runtime loss formula for the two reductions, so
this module does not invent one or claim a classical-PPT or native-QPPT security theorem.
Connecting these finite game hops to the canonical assumptions in
`Cslib.Crypto.HQC.NativeQuantumTwoDQCSDP` and `Cslib.Crypto.HQC.NativeQuantumThreeDQCSDPT` still
requires machine/circuit resource certificates and an explicit treatment of the fair parity
mixtures (#4987, #5281, #5290, #5293). As in [HQC2026], Definition 2.4.1 (printed p. 13), the
IND-CPA advantage is the absolute bias `|Pr[win] - 1/2|`, written via `Game.guessingAdvantage`.

The displayed Game3 pseudocode on printed p. 63 repeats the fixed-weight Game2 sampling and
formula. This conflicts with the adjacent transition text, the definition of 3-DQCSD-PT and the
proof paragraph, which identify Game3 with the uniform comparison law and use that law to conclude
independence from the hidden bit. `threeUniformGame` follows that stated comparison-law transition,
not the inconsistent displayed body. Seed/XOF expansion, the biased production sampler, QROM,
Fujisaki--Okamoto, IND-CCA2, and HQC-KEM remain separate obligations (#4987).

## Main definitions

* `Cslib.Crypto.HQC.indCpaGame`: the ideal-core hidden-bit two-stage IND-CPA experiment.
* `Cslib.Crypto.HQC.twoDQCSDDistinguisher`: uncertified PMF 2-DQCSD-P distinguisher on the ideal
  core (efficiency certificates tracked in #5281, #5290).
* `Cslib.Crypto.HQC.threeDQCSDDistinguisher`: uncertified PMF 3-DQCSD-PT distinguisher on the
  ideal core (efficiency certificates tracked in #5281, #5290).
* `Cslib.Crypto.HQC.twoRealGame`, `Cslib.Crypto.HQC.twoUniformGame`,
  `Cslib.Crypto.HQC.threeRealGame`, `Cslib.Crypto.HQC.threeUniformGame`: the exact finite
  ideal-core 2-DQCSD-P and 3-DQCSD-PT games.

## Main results

* `Cslib.Crypto.HQC.eval_indCpaGame_eq_twoRealGame`: ideal-core Game1 equals the real 2-DQCSD-P
  reduction game.
* `Cslib.Crypto.HQC.twoUniformGame_eq_threeRealGame`: ideal-core Game2 equals the real 3-DQCSD-PT
  reduction game.
* `Cslib.Crypto.HQC.threeUniformGame_eq_uniform`: ideal-core Game3 is a fair hidden-bit game.
* `Cslib.Crypto.HQC.indCpaAdvantage_idealCore_le`: uncertified finite algebraic triangle
  inequality on the idealized expanded-value core (an algebraic step after [HQC2026], Theorem 6.3,
  Equation (10); tracked in #4987, #5281, #5290, #5293).

## References

* Algebraic step after [HQC specification, version 5.1][HQC2026], Theorem 6.3, pp. 61--64 (finite
  ideal-core game identities and triangle inequality; efficiency certificates, hardness transfer,
  seed/XOF expansion, and production sampling remain open under #4987, #5281, #5290, and #5293).
-/

@[expose] public section

namespace Cslib.Crypto.HQC

open Matrix BitString Probability

variable (P : PKEParams) [NeZero P.n]

/-! ### Exact parity-mixtures of the source DQCSD laws -/

private theorem bind_uniformParity_eq_uniform (n : ℕ) [NeZero n] :
    (PMF.uniformOfFintype Bool).bind (uniformParity n) =
      PMF.uniformOfFintype (BitString n) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  ext x
  cases h : parity (j + 1) x <;>
  · simp only [PMF.uniformOfFintype_bool_bind_apply, PMF.uniformOfFintype_apply,
      uniformParity_apply, h, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
      Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fintype.card_bool,
      pow_succ, Nat.succ_sub_one, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_zero, add_zero,
      zero_add]
    rw [ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by finiteness)), mul_comm]

/-- The real 2-DQCSD-P public-key law, mixing the parity `b₁` read from the sampled public word. -/
noncomputable def mixedTwoRealLaw : PMF (SyndromeSample P.n) :=
  (PMF.uniformOfFintype Bool).bind fun b₁ =>
    realSyndromeLaw P.n P.omega P.omega_le_n b₁

/-- The comparison 2-DQCSD-P public-key law, with the same mixed public parity. -/
noncomputable def mixedTwoUniformLaw : PMF (SyndromeSample P.n) :=
  (PMF.uniformOfFintype Bool).bind fun b₁ =>
    uniformSyndromeLaw P.n P.omega b₁

/-- The real 3-DQCSD-PT law for the encryption hop. Its second public parity is the parity of the
comparison public syndrome from the first hop. -/
noncomputable def mixedThreeRealLaw : PMF (TruncatedSyndromeSample P.n P.codeLen) :=
  (PMF.uniformOfFintype Bool).bind fun b₁ =>
    realTruncatedSyndromeLaw P.n P.codeLen P.omegaR (Nat.sub_le _ _) P.omegaR_le_n
      b₁ (syndromeParity P.omega b₁)

/-- The comparison 3-DQCSD-PT law for the encryption hop. -/
noncomputable def mixedThreeUniformLaw : PMF (TruncatedSyndromeSample P.n P.codeLen) :=
  (PMF.uniformOfFintype Bool).bind fun b₁ =>
    uniformTruncatedSyndromeLaw P.n P.codeLen P.omegaR
      b₁ (syndromeParity P.omega b₁)

/-! ### Source games and reductions -/

/-- Read a two-block syndrome sample as an expanded HQC public key. -/
def SyndromeSample.toPKEPublicKey (sample : SyndromeSample P.n) : PKEPublicKey P :=
  ⟨sample.publicBlock, sample.value⟩

/-- Read the two public blocks of a truncated three-block sample as an expanded HQC public key. -/
def TruncatedSyndromeSample.toPKEPublicKey
    (sample : TruncatedSyndromeSample P.n P.codeLen) : PKEPublicKey P :=
  ⟨sample.firstBlock, sample.secondBlock⟩

/-- Read the two output blocks of a truncated three-block sample as an HQC ciphertext, adding the
selected encoded message to the retained component as in the source reduction. -/
def TruncatedSyndromeSample.toPKECiphertext (encode : PKEMessage P → Codeword P)
    (message : PKEMessage P) (sample : TruncatedSyndromeSample P.n P.codeLen) :
    PKECiphertext P :=
  ⟨sample.firstValue, encode message + sample.secondValue⟩

/-- Ideal expanded-key two-stage IND-CPA experiment (modeled after [HQC2026], Game1): samples the
hidden bit after the key-dependent message pair and wins when the second-stage guess equals that
bit. -/
noncomputable def indCpaGame {State : Type}
    (encode : PKEMessage P → Codeword P)
    (adversary : TwoStage (PKEPublicKey P) (MessagePair (PKEMessage P))
      (PKECiphertext P) Bool State) : Experiment := do
  let (pk, _) ← pkeKeyGen P
  let (messages, state) ← adversary.choose pk
  let bit ← ProbComp.uniform Bool
  let coins ← pkeSampleCoins P
  let guess ← adversary.guess state (pkeEncrypt P encode pk (messages.select bit) coins)
  return guess == bit

/-- Uncertified PMF 2-DQCSD-P distinguisher `B₁` on the ideal core (efficiency certificates remain
open under #5281, #5290): read the challenge as the public key, run the key-dependent message
stage, encrypt the selected message honestly, and report whether the guess was right. -/
noncomputable def twoDQCSDDistinguisher {State : Type}
    (encode : PKEMessage P → Codeword P)
    (adversary : TwoStage (PKEPublicKey P) (MessagePair (PKEMessage P))
      (PKECiphertext P) Bool State) (sample : SyndromeSample P.n) : Game := do
  let pk := sample.toPKEPublicKey P
  let (messages, state) ← ProbComp.eval (adversary.choose pk)
  let bit ← PMF.uniformOfFintype Bool
  let coins ← ProbComp.eval (pkeSampleCoins P)
  let guess ← ProbComp.eval
    (adversary.guess state (pkeEncrypt P encode pk (messages.select bit) coins))
  return guess == bit

/-- Game1 as the real 2-DQCSD-P game for `twoDQCSDDistinguisher`. -/
noncomputable def twoRealGame {State : Type}
    (encode : PKEMessage P → Codeword P)
    (adversary : TwoStage (PKEPublicKey P) (MessagePair (PKEMessage P))
      (PKECiphertext P) Bool State) : Game :=
  (mixedTwoRealLaw P).bind (twoDQCSDDistinguisher P encode adversary)

/-- Game2 as the comparison 2-DQCSD-P game for `twoDQCSDDistinguisher`. -/
noncomputable def twoUniformGame {State : Type}
    (encode : PKEMessage P → Codeword P)
    (adversary : TwoStage (PKEPublicKey P) (MessagePair (PKEMessage P))
      (PKECiphertext P) Bool State) : Game :=
  (mixedTwoUniformLaw P).bind (twoDQCSDDistinguisher P encode adversary)

/-- Uncertified PMF 3-DQCSD-PT distinguisher `B₂` on the ideal core (efficiency certificates remain
open under #5281, #5290): read the first two blocks as the public key and the last two as the
ciphertext mask, then add the selected encoded message before the guessing stage. -/
noncomputable def threeDQCSDDistinguisher {State : Type}
    (encode : PKEMessage P → Codeword P)
    (adversary : TwoStage (PKEPublicKey P) (MessagePair (PKEMessage P))
      (PKECiphertext P) Bool State) (sample : TruncatedSyndromeSample P.n P.codeLen) : Game := do
  let pk := sample.toPKEPublicKey P
  let (messages, state) ← ProbComp.eval (adversary.choose pk)
  let bit ← PMF.uniformOfFintype Bool
  let ciphertext := sample.toPKECiphertext P encode (messages.select bit)
  let guess ← ProbComp.eval (adversary.guess state ciphertext)
  return guess == bit

/-- Game2 as the real 3-DQCSD-PT game for `threeDQCSDDistinguisher`. -/
noncomputable def threeRealGame {State : Type}
    (encode : PKEMessage P → Codeword P)
    (adversary : TwoStage (PKEPublicKey P) (MessagePair (PKEMessage P))
      (PKECiphertext P) Bool State) : Game :=
  (mixedThreeRealLaw P).bind (threeDQCSDDistinguisher P encode adversary)

/-- Game3 as the comparison 3-DQCSD-PT game for `threeDQCSDDistinguisher`. -/
noncomputable def threeUniformGame {State : Type}
    (encode : PKEMessage P → Codeword P)
    (adversary : TwoStage (PKEPublicKey P) (MessagePair (PKEMessage P))
      (PKECiphertext P) Bool State) : Game :=
  (mixedThreeUniformLaw P).bind (threeDQCSDDistinguisher P encode adversary)

/-! ### Exact game identities -/

omit [NeZero P.n] in
private theorem eval_pkeKeyGen_bind {Output : Type} (kernel :
    PKEPublicKey P × PKESecretKey P → PMF Output) :
    (ProbComp.eval (pkeKeyGen P)).bind kernel =
      (PMF.uniformOfFinset (weightLayer P.n P.omega)
        (weightLayer_nonempty P.omega_le_n)).bind fun y =>
      (PMF.uniformOfFinset (weightLayer P.n P.omega)
        (weightLayer_nonempty P.omega_le_n)).bind fun x =>
      (PMF.uniformOfFintype (RingWord P)).bind fun h =>
        kernel (expandedPublicKey P h x y, y) := by
  ext output
  simp only [PMF.bind_apply]
  change ProbComp.expect (pkeKeyGen P) (fun keys => kernel keys output) = _
  rw [pkeKeyGen_expect]
  simp only [ProbComp.expect, eval_sampleFixedWeight P P.omega_le_n, ProbComp.eval_uniform]

omit [NeZero P.n] in
private theorem eval_pkeSampleCoins_bind {Output : Type} (kernel : PKECoins P → PMF Output) :
    (ProbComp.eval (pkeSampleCoins P)).bind kernel =
      (PMF.uniformOfFinset (weightLayer P.n P.omegaR)
        (weightLayer_nonempty P.omegaR_le_n)).bind fun r2 =>
      (PMF.uniformOfFinset (weightLayer P.n P.omegaE)
        (weightLayer_nonempty P.omegaE_le_n)).bind fun e =>
      (PMF.uniformOfFinset (weightLayer P.n P.omegaR)
        (weightLayer_nonempty P.omegaR_le_n)).bind fun r1 => kernel ⟨r2, e, r1⟩ := by
  ext output
  simp only [PMF.bind_apply]
  change ProbComp.expect (pkeSampleCoins P) (fun coins => kernel coins output) = _
  rw [pkeSampleCoins_expect]
  simp only [ProbComp.expect, eval_sampleFixedWeight P P.omegaR_le_n,
    eval_sampleFixedWeight P P.omegaE_le_n]

private def truncateEncryptionSample (sample : SyndromeSample P.n) (coins : PKECoins P) :
    TruncatedSyndromeSample P.n P.codeLen :=
  ⟨sample.publicBlock, sample.value, syndrome sample.publicBlock coins.r1 coins.r2,
    truncate P (syndrome sample.value coins.e coins.r2)⟩

private theorem mixedTwoUniform_bind_coins_eq_mixedThreeReal
    (hweight : P.omegaE = P.omegaR) :
    (mixedTwoUniformLaw P).bind (fun sample =>
      (ProbComp.eval (pkeSampleCoins P)).map (truncateEncryptionSample P sample)) =
      mixedThreeRealLaw P := by
  have heLaw :
      PMF.uniformOfFinset (weightLayer P.n P.omegaE)
          (weightLayer_nonempty P.omegaE_le_n) =
        PMF.uniformOfFinset (weightLayer P.n P.omegaR)
          (weightLayer_nonempty P.omegaR_le_n) := by
    simp only [hweight]
  simp only [mixedTwoUniformLaw, uniformSyndromeLaw, mixedThreeRealLaw,
    realTruncatedSyndromeLaw, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
    PMF.bind_bind, PMF.pure_bind, PMF.map, eval_pkeSampleCoins_bind, heLaw,
    truncateEncryptionSample, Function.comp_apply, truncate]
  pmf_swap

/-- The ideal-core IND-CPA experiment (modeled after HQC v5.1 Game1) equals the real 2-DQCSD-P
reduction game. -/
theorem eval_indCpaGame_eq_twoRealGame {State : Type}
    (encode : PKEMessage P → Codeword P)
    (adversary : TwoStage (PKEPublicKey P) (MessagePair (PKEMessage P))
      (PKECiphertext P) Bool State) :
    ProbComp.eval (indCpaGame P encode adversary) = twoRealGame P encode adversary := by
  simp only [indCpaGame, twoRealGame, mixedTwoRealLaw, realSyndromeLaw,
    ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform, PMF.bind_bind]
  rw [eval_pkeKeyGen_bind]
  unfold twoDQCSDDistinguisher SyndromeSample.toPKEPublicKey
  simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind,
    PMF.pure_bind, eval_pkeSampleCoins_bind]
  conv_rhs =>
    rw [← PMF.bind_bind, bind_uniformParity_eq_uniform]
  simp only [expandedPublicKey]
  pmf_swap

/-- The ideal-core Game2 equals the real 3-DQCSD-PT reduction game. The equality of the two
encryption weights is explicit because the source 3-DQCSD-PT sample uses one weight for all three
sparse vectors. -/
theorem twoUniformGame_eq_threeRealGame {State : Type}
    (encode : PKEMessage P → Codeword P)
    (adversary : TwoStage (PKEPublicKey P) (MessagePair (PKEMessage P))
      (PKECiphertext P) Bool State) (hweight : P.omegaE = P.omegaR) :
    twoUniformGame P encode adversary = threeRealGame P encode adversary := by
  rw [threeRealGame, ← mixedTwoUniform_bind_coins_eq_mixedThreeReal P hweight]
  simp only [twoUniformGame, PMF.bind_bind]
  refine congrArg (mixedTwoUniformLaw P).bind (funext fun sample => ?_)
  unfold twoDQCSDDistinguisher threeDQCSDDistinguisher
    SyndromeSample.toPKEPublicKey TruncatedSyndromeSample.toPKEPublicKey
    TruncatedSyndromeSample.toPKECiphertext
  simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_map, Function.comp_def,
    truncateEncryptionSample, pkeEncrypt, syndrome, truncate, add_comm]
  pmf_swap

omit [NeZero P.n] in
private theorem uniformMaskGame_eq_uniform {State : Type}
    (encode : PKEMessage P → Codeword P)
    (adversary : TwoStage (PKEPublicKey P) (MessagePair (PKEMessage P))
      (PKECiphertext P) Bool State) (pk : PKEPublicKey P) (u : RingWord P) :
    (PMF.uniformOfFintype (Codeword P)).bind (fun mask =>
      (ProbComp.eval (adversary.choose pk)).bind fun choice =>
      (PMF.uniformOfFintype Bool).bind fun bit =>
      (ProbComp.eval (adversary.guess choice.2
        ⟨u, encode (choice.1.select bit) + mask⟩)).bind fun guess =>
      PMF.pure (guess == bit)) = PMF.uniformOfFintype Bool := by
  rw [PMF.bind_comm (PMF.uniformOfFintype (Codeword P))
    (ProbComp.eval (adversary.choose pk))]
  drop_uniform with choice
  rw [PMF.bind_comm (PMF.uniformOfFintype (Codeword P)) (PMF.uniformOfFintype Bool)]
  have hmask (bit : Bool) :
      (PMF.uniformOfFintype (Codeword P)).bind (fun mask =>
        (ProbComp.eval (adversary.guess choice.2
          ⟨u, encode (choice.1.select bit) + mask⟩)).bind fun guess =>
        PMF.pure (guess == bit)) =
      ((PMF.uniformOfFintype (Codeword P)).bind fun value =>
        ProbComp.eval (adversary.guess choice.2 ⟨u, value⟩)).map (· == bit) := by
    relabel_uniform (fun mask => encode (choice.1.select bit) + mask)
  rw [congrArg (PMF.uniformOfFintype Bool).bind (funext hmask)]
  exact Game.uniform_bool_bind_map_beq_const _

/-- The ideal-core Game3 is a fair hidden-bit game: the uniform retained component one-time-pads
the selected encoded message, including when the message pair depends on the public key. -/
theorem threeUniformGame_eq_uniform {State : Type}
    (encode : PKEMessage P → Codeword P)
    (adversary : TwoStage (PKEPublicKey P) (MessagePair (PKEMessage P))
      (PKECiphertext P) Bool State) :
    threeUniformGame P encode adversary = PMF.uniformOfFintype Bool := by
  unfold threeUniformGame mixedThreeUniformLaw uniformTruncatedSyndromeLaw
    threeDQCSDDistinguisher TruncatedSyndromeSample.toPKEPublicKey
    TruncatedSyndromeSample.toPKECiphertext
  simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind]
  simp_rw [uniformMaskGame_eq_uniform P encode adversary]
  simp only [PMF.bind_const]

/-- Uncertified finite algebraic triangle-inequality bound on the idealized expanded-value HQC-PKE
core (not [HQC2026], Theorem 6.3, Equation (10); an algebraic step after it, with efficiency
certificates, hardness-assumption transfer, and non-idealized scheme gaps tracked in #4987, #5281,
#5290, and #5293): the absolute hidden-bit IND-CPA bias `Game.guessingAdvantage` of `indCpaGame`
is at most the sum of the exact finite 2-DQCSD-P and 3-DQCSD-PT `Game.advantage` terms of the
uncertified PMF distinguishers `twoDQCSDDistinguisher` and `threeDQCSDDistinguisher`. This lemma
omits seed/XOF expansion, the biased production sampler, and PPT or native-quantum efficiency
witnesses, and makes no asymptotic or native-quantum security claim. -/
theorem indCpaAdvantage_idealCore_le {State : Type}
    (encode : PKEMessage P → Codeword P)
    (adversary : TwoStage (PKEPublicKey P) (MessagePair (PKEMessage P))
      (PKECiphertext P) Bool State) (hweight : P.omegaE = P.omegaR) :
    Game.guessingAdvantage (ProbComp.eval (indCpaGame P encode adversary)) ≤
      Game.advantage (twoRealGame P encode adversary) (twoUniformGame P encode adversary) +
        Game.advantage (threeRealGame P encode adversary)
          (threeUniformGame P encode adversary) := by
  rw [eval_indCpaGame_eq_twoRealGame, twoUniformGame_eq_threeRealGame P encode adversary hweight,
    threeUniformGame_eq_uniform]
  exact Game.advantage_triangle _ _ _

end Cslib.Crypto.HQC
