/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.SchnorrProtocol
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.ProofOfKnowledge
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Crypto.Computational.LinearSigmaProtocol.Concrete
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Probability.Rewinding
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Schnorr's protocol is a proof of knowledge of discrete logarithms

Schnorr's Sigma protocol `schnorrFamily` ([BonehShoup2023]), indexed by a unary security
parameter `n` and a group description `d`, is a proof of knowledge of the discrete logarithm of
the statement `u`. The knowledge extractor `schnorrKnowledgeExtractor A` is the generic rewinding
extractor of `CslibFrontier.Crypto.Protocols.SigmaProtocol.ProofOfKnowledge` for a prover `A` on
words. It draws its two challenges with the fair-coin sampler `familySampleExp` and computes
`(c - c')⁻¹ (z - z')` modulo the group order `q` with `schnorrExtractWord`.

* **Efficiency** (`isPPTOn_schnorrKnowledgeExtractor`): the extractor is uniform strict PPT
  whenever `A` is. There is no other hypothesis.
* **Extraction** (`le_add_sqrt_schnorrExtractionGame`): for every group description and every
  statement `u`, not only on average over generated keys, the honest verifier's acceptance
  probability `ε` of `A` and the probability `ε'` that the extractor outputs the binary encoding of
  the discrete logarithm of `u` satisfy

    `ε ≤ 1 / q + 2 / 2 ^ n + √ε'`.

  The term `2 / 2 ^ n` comes from the challenge sampler, which is within statistical distance
  `1 / 2 ^ n` of uniform on `ZMod q`.

Combined with a discrete-logarithm assumption, this yields the average-key proof-of-knowledge
reduction `succProbability_schnorrPoKGame_le` / `DiscreteLog.negligible_schnorrPoKGame` (any
uniform strict PPT prover succeeds in `schnorrPoKGame` with negligible probability under
`DiscreteLog`) and is the extraction step behind the security of Schnorr identification;
`negligible_schnorrDirectProbGame` in
`CslibFrontier.Crypto.Computational.SchnorrEavesdrop` proves that security with `k`-bit challenges.
This module also instantiates the `andProof`, `orProofWith`, and `parallelRepetition` compositions
of `CslibFrontier.Crypto.Protocols.SigmaProtocol.Composition` and
`CslibFrontier.Crypto.Protocols.SigmaProtocol.Efficient` on the fair-coin Schnorr Sigma protocol
`schnorrProbFamily` (original instantiations combining [BonehShoup2023], Examples 19.1–19.3 with
Theorems 19.18–19.19 and Exercise 19.6). In the OR composition (`schnorrOrProbFamily`), the honest
prover draws the simulated side's challenge with `familySampleExp`, simulates the other side
with `schnorrSimulator`, and commits on its witness side with `schnorrProbFamily`. Because a
strict-PPT fair-coin machine cannot sample `ZMod q` with zero error when `q` is not a power of two,
Definition 19.5(ii)'s identical transcript distribution is relaxed to `4 / 2 ^ n` (`andProof`),
`6 / 2 ^ n` (`schnorrOrProbFamily`), and `2 * k / 2 ^ n` (`parallelRepetition`) statistical
closeness and to Definition 20.6 (`ComputationalSpecialHVZK`) with exact zero acceptance error.

## Main definitions

* `Cslib.Crypto.PrimeOrderGroupFamily.schnorrKnowledgeExtractor`: the rewinding knowledge
  extractor.
* `Cslib.Crypto.PrimeOrderGroupFamily.schnorrPoKGame`: the average-key proof-of-knowledge
  acceptance experiment over `setup`.
* `Cslib.Crypto.PrimeOrderGroupFamily.schnorrPoKToDLogSolver`: the discrete-logarithm solver
  built from `schnorrKnowledgeExtractor`.
* `Cslib.Crypto.PrimeOrderGroupFamily.schnorrSubChallengeWord`: word-level challenge subtraction
  modulo the group order for `orProofWith` composition.
* `Cslib.Crypto.PrimeOrderGroupFamily.schnorrOrProbFamily`: fair-coin OR-proof of two Schnorr
  protocols using `familySampleExp`, `schnorrProbFamily`, and `schnorrSimulator`.

## Main results

* `Cslib.Crypto.PrimeOrderGroupFamily.isPPTOn_schnorrKnowledgeExtractor`: it is uniform strict PPT.
* `Cslib.Crypto.PrimeOrderGroupFamily.le_add_sqrt_schnorrExtractionGame`,
  `Cslib.Crypto.PrimeOrderGroupFamily.le_add_sqrt_bind_schnorrExtractionGame`:
  `ε ≤ 1 / q + 2 / 2 ^ n + √ε'` on every statement and on average over any statement distribution.
* `Cslib.Crypto.PrimeOrderGroupFamily.succProbability_schnorrPoKGame_le`,
  `Cslib.Crypto.PrimeOrderGroupFamily.DiscreteLog.negligible_schnorrPoKGame`: average-key
  proof-of-knowledge security under `DiscreteLog`.
* `Cslib.Crypto.PrimeOrderGroupFamily.schnorrOrProbFamily_complete`: completeness of the fair-coin
  OR-proof of two Schnorr protocols.
* `Cslib.Crypto.PrimeOrderGroupFamily.efficientSpecialSoundness_andProof_schnorr`,
  `Cslib.Crypto.PrimeOrderGroupFamily.efficientSpecialSoundness_orProof_schnorr`,
  `Cslib.Crypto.PrimeOrderGroupFamily.efficientSpecialSoundness_parallelRepetition_schnorr`:
  efficient special soundness of the fair-coin composed Schnorr protocols.
* `Cslib.Crypto.PrimeOrderGroupFamily.closeTo_transcript_andProof_schnorrProbFamily_simulator`,
  `Cslib.Crypto.PrimeOrderGroupFamily.advantage_chvzkGame_andProof_schnorrProbFamily_le`,
  `Cslib.Crypto.PrimeOrderGroupFamily.computationalSpecialHVZK_andProof_schnorr`: `4 / 2 ^ n`
  statistical closeness, Attack Game 20.4 bound, and `ComputationalSpecialHVZK` for fair-coin AND.
* `Cslib.Crypto.PrimeOrderGroupFamily.closeTo_transcript_schnorrOrProbFamily_simulator`,
  `Cslib.Crypto.PrimeOrderGroupFamily.advantage_chvzkGame_schnorrOrProbFamily_le`,
  `Cslib.Crypto.PrimeOrderGroupFamily.computationalSpecialHVZK_orProof_schnorr`: `6 / 2 ^ n`
  statistical closeness, Attack Game 20.4 bound, and `ComputationalSpecialHVZK` for fair-coin OR.
* `PrimeOrderGroupFamily.closeTo_transcript_parallelRepetition_schnorrProbFamily_simulator`,
  `PrimeOrderGroupFamily.advantage_chvzkGame_parallelRepetition_schnorrProbFamily_le`,
  `PrimeOrderGroupFamily.computationalSpecialHVZK_parallelRepetition_schnorr`:
  `2 * k / 2 ^ n` statistical closeness, Attack Game 20.4 bound, and `ComputationalSpecialHVZK` for
  fair-coin `k`-fold parallel repetition under polynomially bounded `k`.

## References

* [M. Bellare, O. Goldreich, *On Defining Proofs of Knowledge*][BellareGoldreich1992]
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023]
* [C.-P. Schnorr, *Efficient Signature Generation by Smart Cards*][Schnorr1991]
-/

@[expose] public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Probability Turing.MultiTapeTM Protocols Protocols.SigmaProtocol
open scoped ENNReal NNReal

variable (F : PrimeOrderGroupFamily)

/-- The rewinding knowledge extractor for Schnorr's protocol: run the prover `A` to its
commitment, answer two challenges sampled by `familySampleExp` from the same state, and
apply `schnorrExtractWord` to the two conversations. -/
noncomputable def schnorrKnowledgeExtractor (A : MaliciousProver (ℕ × F.Desc)) :
    (ℕ × F.Desc) × List Bool → ProbComp (List Bool) :=
  knowledgeExtractor F.schnorrEncoding (fun i => F.familySampleExp i.1 i.2) F.schnorrExtractWord A

/-- **Schnorr's knowledge extractor is uniform strict PPT** whenever the prover is. -/
theorem isPPTOn_schnorrKnowledgeExtractor {A : MaliciousProver (ℕ × F.Desc)}
    (hA : A.IsPPT (encProd encUnary F.encDesc)) :
    IsPPTOn (encProd (encProd encUnary F.encDesc) encBits) encBits
      (F.schnorrKnowledgeExtractor A) :=
  isPPTOn_knowledgeExtractor (enc := F.schnorrEncoding)
    (F.isPPTOn_familySampleExp (ComputableInPolyTime.fst encUnary F.encDesc)
      (ComputableInPolyTime.snd encUnary F.encDesc))
    F.computableInPolyTime_schnorrExtractWord hA

/-- **Schnorr's protocol is a proof of knowledge of discrete logarithms.** At the security
parameter `n`, in the group described by `d` of order `q`, and on every statement `u`, if the
prover `A` convinces the honest verifier with probability `ε`, the knowledge extractor outputs the
binary encoding of the discrete logarithm of `u` with probability `ε'` such that
`ε ≤ 1 / q + 2 / 2 ^ n + √ε'`. -/
theorem le_add_sqrt_schnorrExtractionGame (A : MaliciousProver (ℕ × F.Desc)) (n : ℕ)
    (d : F.Desc) (u : F.Carrier d) :
    (Game.succProbability (acceptanceGame F.schnorrFamily F.schnorrEncoding A (n, d) u
        (PMF.uniformOfFintype (ZMod (F.order d)))) : ℝ) ≤
      1 / F.order d + 2 / 2 ^ n +
        √(Game.succProbability (extractionGame F.schnorrEncoding (fun i => F.encScalar i.2)
          (fun i α u => α • F.generator i.2 = u) (F.schnorrKnowledgeExtractor A) (n, d) u)) := by
  simpa only [ZMod.card, NNReal.coe_div, NNReal.coe_one, NNReal.coe_pow, NNReal.coe_ofNat,
    mul_one_div, schnorrKnowledgeExtractor] using
    le_add_sqrt_extractionGame (sampleChallenge := fun i => F.familySampleExp i.1 i.2)
      F.efficientSpecialSoundness_schnorr.specialSoundness
      F.extractorRealizedBy_schnorrExtractWord A (n, d) u (F.closeTo_uniform_familySampleExp n d)

/-- **Average-statement extraction for Schnorr's protocol.** At security parameter `n`, in the
group described by `d` of order `q`, and for any statement distribution `μ : PMF (F.Carrier d)`,
the honest verifier's average acceptance probability `ε` of `A` over `u ← μ` and the average
probability `ε'` over `u ← μ` that `schnorrKnowledgeExtractor A` outputs the binary encoding of
the discrete logarithm of `u` satisfy `ε ≤ 1 / q + 2 / 2 ^ n + √ε'`. -/
theorem le_add_sqrt_bind_schnorrExtractionGame (A : MaliciousProver (ℕ × F.Desc)) (n : ℕ)
    (d : F.Desc) (μ : PMF (F.Carrier d)) :
    (Game.succProbability
        (μ.bind fun u => acceptanceGame F.schnorrFamily F.schnorrEncoding A (n, d) u
          (PMF.uniformOfFintype (ZMod (F.order d)))) : ℝ) ≤
      1 / F.order d + 2 / 2 ^ n +
        √(Game.succProbability (μ.bind fun u =>
          extractionGame F.schnorrEncoding (fun i => F.encScalar i.2)
            (fun i α u => α • F.generator i.2 = u) (F.schnorrKnowledgeExtractor A) (n, d) u)) := by
  simpa only [ZMod.card, NNReal.coe_div, NNReal.coe_one, NNReal.coe_pow, NNReal.coe_ofNat,
    mul_one_div, schnorrKnowledgeExtractor] using
    le_add_sqrt_bind_extractionGame (sampleChallenge := fun i => F.familySampleExp i.1 i.2)
      F.efficientSpecialSoundness_schnorr.specialSoundness
      F.extractorRealizedBy_schnorrExtractWord A (n, d) μ (F.closeTo_uniform_familySampleExp n d)

/-! ### Average-key proof of knowledge under `DiscreteLog` -/

/-- Average-key proof-of-knowledge experiment for `schnorrFamily` at security parameter `n`:
draw group parameters `d ← setup n` and a uniform secret key `α ← PMF.uniformOfFintype (ZMod
(F.order d))`, and run `acceptanceGame` of `A` on the public key `α • F.generator d` against the
honest verifier. -/
noncomputable def schnorrPoKGame (setup : ℕ → PMF F.Desc)
    (A : MaliciousProver (ℕ × F.Desc)) (n : ℕ) : Game := do
  let d ← setup n
  let α ← PMF.uniformOfFintype (ZMod (F.order d))
  acceptanceGame F.schnorrFamily F.schnorrEncoding A (n, d) (α • F.generator d)
    (PMF.uniformOfFintype (ZMod (F.order d)))

/-- Discrete-logarithm adversary built from `schnorrKnowledgeExtractor`: on security parameter `n`
and `(d, u_word)`, run `F.schnorrKnowledgeExtractor A ((n, d), u_word)`. -/
noncomputable def schnorrPoKToDLogSolver (A : MaliciousProver (ℕ × F.Desc))
    (n : ℕ) (input : F.Desc × List Bool) : ProbComp (List Bool) :=
  F.schnorrKnowledgeExtractor A ((n, input.1), input.2)

/-- `schnorrPoKToDLogSolver A` is uniform strict PPT whenever `A` is. -/
theorem isPPTOn_schnorrPoKToDLogSolver {A : MaliciousProver (ℕ × F.Desc)}
    (hA : A.IsPPT (encProd encUnary F.encDesc)) :
    IsPPTOn (encProd encUnary (encProd F.encDesc encBits)) encBits
      (fun input => F.schnorrPoKToDLogSolver A input.1 input.2) :=
  (F.isPPTOn_schnorrKnowledgeExtractor hA).preprocess
    (prepare := fun p : ℕ × F.Desc × List Bool => ((p.1, p.2.1), p.2.2)) (by fun_prop)

private theorem schnorrExtractionGame_le_dlog (A : MaliciousProver (ℕ × F.Desc)) (n : ℕ)
    (d : F.Desc) (α : ZMod (F.order d)) :
    Game.succProbability (extractionGame F.schnorrEncoding (fun i => F.encScalar i.2)
        (fun i α' u => α' • F.generator i.2 = u) (F.schnorrKnowledgeExtractor A) (n, d)
        (α • F.generator d)) ≤
      Game.succProbability
        ((ProbComp.eval (F.schnorrPoKToDLogSolver A n (d, F.encode d (α • F.generator d)))).bind
          fun guess => PMF.pure (decide ((ofBits guess : ZMod (F.order d)) = α))) := by
  classical
  simp only [extractionGame, schnorrEncoding, encodeEmbedding, schnorrPoKToDLogSolver,
    Function.Embedding.coeFn_mk, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
  refine Game.succProbability_bind_mono_on_support _ fun w _ => ?_
  by_cases h : ∃ x : ZMod (F.order d), F.encScalar d x = w ∧
      x • F.generator d = α • F.generator d
  · have ⟨x, hx, hsmul⟩ := h
    have hα : (ofBits w : ZMod (F.order d)) = α :=
      hx ▸ by simp [encScalar, F.smul_generator_injective d hsmul]
    simp [h, hα]
  · simp [Game.succProbability, h]

/-- **Quantitative average-key reduction from `schnorrPoKGame` to `discreteLogGame`.** When every
group in the support of `setup n` has order at least `m > 0`, a prover's average acceptance
probability in `schnorrPoKGame` is at most `1 / m + 2 / 2 ^ n + √ε'`, where `ε'` is the
discrete-logarithm success probability of `schnorrPoKToDLogSolver A`. -/
theorem succProbability_schnorrPoKGame_le (setup : ℕ → PMF F.Desc)
    (A : MaliciousProver (ℕ × F.Desc)) (n m : ℕ) (hm0 : 0 < m)
    (hm : ∀ d ∈ (setup n).support, m ≤ F.order d) :
    (Game.succProbability (F.schnorrPoKGame setup A n) : ℝ) ≤
      1 / m + 2 / 2 ^ n +
        √(Game.succProbability (F.discreteLogGame setup (F.schnorrPoKToDLogSolver A) n)) := by
  classical
  set δ : ℝ≥0 := 1 / 2 ^ n
  let G (d : F.Desc) : Game := (PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
    acceptanceGame F.schnorrFamily F.schnorrEncoding A (n, d) (α • F.generator d)
      (ProbComp.eval (F.familySampleExp n d))
  have hswap : (Game.succProbability (F.schnorrPoKGame setup A n) : ℝ) ≤
      Game.succProbability ((setup n).bind G) + δ :=
    Game.coe_succProbability_le_add_of_advantage_le <| NNReal.coe_le_coe.mpr <|
      Game.closeTo_iff_advantage_le.mp <| by
        simp only [schnorrPoKGame, G, acceptanceGame]
        peel_binds d α ts
        exact (F.closeTo_uniform_familySampleExp n d).bind_left _
  refine hswap.trans ((add_le_add_left (Rewinding.le_add_sqrt_of_sq_sub_mul_le (κ := 1 / m + δ)
    (by positivity) <| Game.sq_sub_mul_le_bind (setup n) G _ fun d hd => by
      have hsq := sq_sub_mul_le_bind_extractionGame
        F.efficientSpecialSoundness_schnorr.specialSoundness
        F.extractorRealizedBy_schnorrExtractWord (fun i => F.familySampleExp i.1 i.2) A (n, d)
        ((PMF.uniformOfFintype (ZMod (F.order d))).map (· • F.generator d)) fun c =>
          ((F.closeTo_uniform_familySampleExp n d).toReal_apply_le_of_uniformOfFintype c).trans
            (add_le_add_left (ZMod.card (F.order d) ▸ one_div_le_one_div_of_le (by positivity)
              (Nat.cast_le.mpr (hm d hd))) _)
      simp only [PMF.bind_map, Function.comp_def] at hsq
      exact hsq.trans <| NNReal.coe_le_coe.mpr <| Game.succProbability_bind_mono_on_support _
        fun α _ => F.schnorrExtractionGame_le_dlog A n d α) _).trans_eq ?_)
  simp only [δ, discreteLogGame, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, NNReal.coe_div,
    NNReal.coe_one, NNReal.coe_pow, NNReal.coe_ofNat]; ring

/-- **Average-key proof-of-knowledge security of `schnorrFamily` under `DiscreteLog`.** When every
group in the support of `setup n` has order at least `m n > 0` with `1 / m n` negligible, every
uniform strict PPT prover succeeds in `schnorrPoKGame` with negligible probability under
`F.DiscreteLog setup`. -/
theorem DiscreteLog.negligible_schnorrPoKGame {F : PrimeOrderGroupFamily}
    {setup : ℕ → PMF F.Desc} (hDL : F.DiscreteLog setup)
    {m : ℕ → ℕ} (hm0 : ∀ n, 0 < m n) (hm : ∀ n, ∀ d ∈ (setup n).support, m n ≤ F.order d)
    (hinv : Negligible fun n => (1 / m n : ℝ≥0))
    {A : MaliciousProver (ℕ × F.Desc)} (hA : A.IsPPT (encProd encUnary F.encDesc)) :
    Negligible fun n => Game.succProbability (F.schnorrPoKGame setup A n) := by
  have hdl := hDL _ (F.isPPTOn_schnorrPoKToDLogSolver hA)
  negligible using fun n => F.succProbability_schnorrPoKGame_le setup A n (m n) (hm0 n) (hm n)

/-! ### Composed fair-coin Schnorr protocols (`andProof`, `schnorrOrProbFamily`,
  `parallelRepetition`) -/

/-- Word-level challenge subtraction `(c - c₀) mod q` for `schnorrFamily` and `schnorrProbFamily`.
-/
def schnorrSubChallengeWord : (ℕ × F.Desc) × List Bool × List Bool → List Bool
  | ((_, d), c, c₀) =>
    ((ofBits c + (F.order d - ofBits c₀ % F.order d)) % F.order d).bits

/-- `schnorrSubChallengeWord` is computable in polynomial time. -/
theorem computableInPolyTime_schnorrSubChallengeWord :
    ComputableInPolyTime F.schnorrSubChallengeWord
      (encSubChallengeWordInput F.schnorrEncoding.index) encBits := by
  unfold encSubChallengeWordInput schnorrEncoding
  realize_ppt [schnorrSubChallengeWord]

/-- `schnorrSubChallengeWord` computes `c - c₀` on encoded Schnorr challenges. -/
theorem schnorrSubChallengeWord_eq (i : ℕ × F.Desc) (c c₀ : ZMod (F.order i.2)) :
    F.schnorrSubChallengeWord (i, F.schnorrEncoding.challenge i c,
      F.schnorrEncoding.challenge i c₀) = F.schnorrEncoding.challenge i (c - c₀) := by
  obtain ⟨n, d⟩ := i
  simp only [schnorrSubChallengeWord, schnorrEncoding, encScalar, Function.Embedding.coeFn_mk,
    encNat_apply, ofBits_bits, Nat.mod_eq_of_lt (ZMod.val_lt c₀)]
  rw [← ZMod.val_natCast, Nat.cast_add, Nat.cast_sub (ZMod.val_lt c₀).le, ZMod.natCast_self,
    ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, zero_sub, sub_eq_add_neg]

private theorem mem_support_schnorrSimulator_accepts (i : ℕ × F.Desc) (u : F.Carrier i.2)
    (c : ZMod (F.order i.2)) {tz : F.Carrier i.2 × ZMod (F.order i.2)}
    (htz : tz ∈ (ProbComp.eval (F.schnorrSimulator i u c)).support) :
    (F.schnorrProbFamily i).Accepts u tz.1 c tz.2 :=
  (PMF.toOuterMeasure_apply_eq_one_iff _ _).mp (F.accepts_schnorrSimulator i u c) htz

private theorem one_sub_zero_le_toOuterMeasure {α : Type} {p : PMF α} {s : Set α}
    (h : ∀ x ∈ p.support, x ∈ s) : (1 : ℝ≥0∞) - 0 ≤ p.toOuterMeasure s := by
  rw [tsub_zero, (PMF.toOuterMeasure_apply_eq_one_iff p s).mpr h]

private theorem closeTo_familySampleExp_ennreal (i : ℕ × F.Desc) :
    CloseTo (PMF.uniformOfFintype (ZMod (F.order i.2)))
      (ProbComp.eval (F.familySampleExp i.1 i.2)) (1 / 2 ^ i.1 : ℝ≥0∞) := by
  simpa using F.closeTo_uniform_familySampleExp i.1 i.2

private theorem closeTo_transcript_schnorrProb (i : ℕ × F.Desc) (α : ZMod (F.order i.2))
    (u : F.Carrier i.2) (c : ZMod (F.order i.2)) :
    CloseTo ((F.schnorrFamily i).transcript α u c)
      ((F.schnorrProbFamily i).transcript α u c) (1 / 2 ^ i.1 : ℝ≥0∞) :=
  (F.closeTo_transcript_linearProbFamily
    (fun j _ => LinearMap.toSpanSingleton (ZMod (F.order j.2)) (F.Carrier j.2) (F.generator j.2))
    (fun _ => id) (fun _ => Function.Embedding.refl _) i α u c).mono (by simp)

/-! #### Conjunction (`andProof`) -/

/-- **Efficient special soundness of the conjunction of two fair-coin Schnorr protocols** (original
instantiation combining [BonehShoup2023], Example 19.2, p. 773, with Theorem 19.18, pp. 787–788).
-/
theorem efficientSpecialSoundness_andProof_schnorr :
    EfficientSpecialSoundness
      (fun i => (F.schnorrProbFamily i).andProof (F.schnorrProbFamily i))
      (fun i x y => x.1 • F.generator i.2 = y.1 ∧ x.2 • F.generator i.2 = y.2)
      (F.schnorrEncoding.andProof F.schnorrEncoding)
      (fun i => encProd (F.encScalar i.2) (F.encScalar i.2))
      (fun i => andExtract (F.schnorrExtract i) (F.schnorrExtract i)) :=
  EfficientSpecialSoundness.andProof rfl (fun _ => rfl)
    F.efficientSpecialSoundness_schnorrProb F.efficientSpecialSoundness_schnorrProb

/-- On every valid pair `(x, y)` and challenge `c`, the honest transcript of the fair-coin AND
protocol `(F.schnorrProbFamily i).andProof (F.schnorrProbFamily i)` and the strict PPT simulator
`andSimulator F.schnorrSimulator F.schnorrSimulator` are within statistical distance `4 / 2 ^ n`
(`2 / 2 ^ n` from the two honest commitment nonces and `2 / 2 ^ n` from the two simulated
responses; original instantiation combining [BonehShoup2023], Example 19.3, p. 774, with
Theorem 19.18, pp. 787–788, relaxing Definition 19.5(ii)'s identical transcript distribution to
`4 / 2 ^ n` statistical closeness in the strict-PPT fair-coin model). -/
theorem closeTo_transcript_andProof_schnorrProbFamily_simulator (i : ℕ × F.Desc)
    {x : ZMod (F.order i.2) × ZMod (F.order i.2)} {y : F.Carrier i.2 × F.Carrier i.2}
    (hxy : x.1 • F.generator i.2 = y.1 ∧ x.2 • F.generator i.2 = y.2)
    (c : ZMod (F.order i.2)) :
    CloseTo (((F.schnorrProbFamily i).andProof (F.schnorrProbFamily i)).transcript x y c)
      (ProbComp.eval (andSimulator F.schnorrSimulator F.schnorrSimulator i y c))
      (4 / 2 ^ i.1) :=
  ((simulatorRealizedBy_andSimulator F.simulatorRealizedBy_schnorrSimulator
    F.simulatorRealizedBy_schnorrSimulator).closeTo_transcript_of_closeTo
    (P := fun j => (F.schnorrFamily j).andProof (F.schnorrFamily j))
    (P' := fun j => (F.schnorrProbFamily j).andProof (F.schnorrProbFamily j))
    (δP := fun j => 1 / 2 ^ j.1 + 1 / 2 ^ j.1)
    (fun _ => andProof_specialHVZK schnorr_specialHVZK schnorr_specialHVZK) hxy
    (closeTo_andProof_transcript (F.closeTo_transcript_schnorrProb i x.1 y.1 c)
      (F.closeTo_transcript_schnorrProb i x.2 y.2 c))).mono
    (by simp only [← ENNReal.add_div]; norm_num)

/-- In Attack Game 20.4 (`chvzkRealGame` vs `chvzkSimGame`), the fair-coin AND-proof of two Schnorr
protocols and `andSimulator F.schnorrSimulator F.schnorrSimulator` differ in distinguishing
advantage by at most `4 / 2 ^ n` against *every* adversary (including computationally unbounded
ones). -/
theorem advantage_chvzkGame_andProof_schnorrProbFamily_le {σ : Type} (setup : ℕ → PMF F.Desc)
    (A : CHVZKAdversary (ℕ × F.Desc)
      (fun i => ZMod (F.order i.2) × ZMod (F.order i.2))
      (fun i => F.Carrier i.2 × F.Carrier i.2)
      (fun i => F.Carrier i.2 × F.Carrier i.2)
      (fun i => ZMod (F.order i.2))
      (fun i => ZMod (F.order i.2) × ZMod (F.order i.2)) σ) (n : ℕ) :
    Game.advantage
      (chvzkRealGame (fun i => (F.schnorrProbFamily i).andProof (F.schnorrProbFamily i))
        (fun i x y => x.1 • F.generator i.2 = y.1 ∧ x.2 • F.generator i.2 = y.2)
        (fun m => (setup m).map (m, ·)) A n)
      (chvzkSimGame (fun i x y => x.1 • F.generator i.2 = y.1 ∧ x.2 • F.generator i.2 = y.2)
        (fun m => (setup m).map (m, ·))
        (andSimulator F.schnorrSimulator F.schnorrSimulator) A n) ≤
      4 / 2 ^ n := by
  refine (F.indistinguishableWithin_chvzkGame_linearProbFamily_andProof setup
    (fun _ => schnorr_specialHVZK) (fun _ => schnorr_specialHVZK)
    F.simulatorRealizedBy_schnorrSimulator F.simulatorRealizedBy_schnorrSimulator
    (εS₀ := fun n (_ : Unit) => (1 / 2 : ℝ≥0) ^ n) (εS₁ := fun n (_ : Unit) => (1 / 2 : ℝ≥0) ^ n)
    (fun _ _ _ _ => by simp) (fun _ _ _ _ => by simp)
    (Within := fun _ (_ : Unit) _ => True) n () A trivial).trans_eq ?_
  simp only [one_div_pow]; ring

/-- **Computational special HVZK of the conjunction of two fair-coin Schnorr protocols** (original
instantiation combining [BonehShoup2023], Example 19.3, p. 774, and Theorem 19.18, pp. 787–788,
with Definition 20.6, p. 840): against the fair-coin honest prover of
`(F.schnorrProbFamily i).andProof (F.schnorrProbFamily i)`, the strict PPT simulator
`andSimulator F.schnorrSimulator F.schnorrSimulator` satisfies Definition 20.6 with exact zero
acceptance error (`δ = fun _ => 0`), relaxing Theorem 19.18's exact transcript identity to
`4 / 2 ^ n` statistical closeness (`closeTo_transcript_andProof_schnorrProbFamily_simulator`) and
Definition 20.6 in the strict-PPT fair-coin model. -/
theorem computationalSpecialHVZK_andProof_schnorr (setup : ℕ → PMF F.Desc) :
    ComputationalSpecialHVZK
      (fun i => (F.schnorrProbFamily i).andProof (F.schnorrProbFamily i))
      (fun i x y => x.1 • F.generator i.2 = y.1 ∧ x.2 • F.generator i.2 = y.2)
      (F.schnorrEncoding.andProof F.schnorrEncoding)
      (fun i => encProd (F.encScalar i.2) (F.encScalar i.2))
      (fun n => (setup n).map (n, ·))
      (andSimulator F.schnorrSimulator F.schnorrSimulator)
      (fun _ => 0) where
  ppt := isPPT_andSimulator rfl (fun _ => rfl) F.isPPT_schnorrSimulator F.isPPT_schnorrSimulator
  accepts i y c := one_sub_zero_le_toOuterMeasure fun tz htz => by
    supp_cases htz [andSimulator] with ⟨a, ha, b, hb, rfl⟩
    exact andProof_accepts_iff.mpr
      ⟨F.mem_support_schnorrSimulator_accepts i y.1 c ha,
       F.mem_support_schnorrSimulator_accepts i y.2 c hb⟩
  indistinguishable _ A _ := by
    negligible using F.advantage_chvzkGame_andProof_schnorrProbFamily_le setup A

/-! #### Disjunction (`schnorrOrProbFamily`) -/

private noncomputable abbrev schnorrIdealSimulate (i : ℕ × F.Desc) :
    F.Carrier i.2 → ZMod (F.order i.2) → PMF (F.Carrier i.2 × ZMod (F.order i.2)) :=
  linearSimulate
    (fun _ => LinearMap.toSpanSingleton (ZMod (F.order i.2)) (F.Carrier i.2) (F.generator i.2))
    id (Function.Embedding.refl _)

private noncomputable abbrev schnorrOrIdealFamily (i : ℕ × F.Desc) :
    SigmaProtocol (ZMod (F.order i.2) ⊕ ZMod (F.order i.2))
      (F.Carrier i.2 × F.Carrier i.2) (F.Carrier i.2 × F.Carrier i.2)
      (ZMod (F.order i.2)) (ZMod (F.order i.2) × ZMod (F.order i.2) × ZMod (F.order i.2)) :=
  SigmaProtocol.orProof (F.schnorrFamily i) (F.schnorrFamily i)
    (F.schnorrIdealSimulate i) (F.schnorrIdealSimulate i)

/-- Fair-coin OR-proof of two Schnorr protocols ([BonehShoup2023], Section 19.7.2, pp. 788–789):
the honest prover draws the simulated side's challenge with `familySampleExp`, simulates the
other side with `schnorrSimulator`, and commits on its witness side with `schnorrProbFamily`. -/
noncomputable abbrev schnorrOrProbFamily (i : ℕ × F.Desc) :
    SigmaProtocol (ZMod (F.order i.2) ⊕ ZMod (F.order i.2))
      (F.Carrier i.2 × F.Carrier i.2) (F.Carrier i.2 × F.Carrier i.2)
      (ZMod (F.order i.2)) (ZMod (F.order i.2) × ZMod (F.order i.2) × ZMod (F.order i.2)) :=
  SigmaProtocol.orProofWith (ProbComp.eval (F.familySampleExp i.1 i.2))
    (F.schnorrProbFamily i) (F.schnorrProbFamily i)
    (fun u c => ProbComp.eval (F.schnorrSimulator i u c))
    (fun u c => ProbComp.eval (F.schnorrSimulator i u c))

/-- **Completeness of the fair-coin OR-proof of two Schnorr protocols** (original instantiation
combining [BonehShoup2023], Examples 19.1 and 19.3, pp. 773–774, with Theorem 19.19, p. 789):
every simulated conversation of `schnorrSimulator` is accepting, so every honest conversation of
`schnorrOrProbFamily` is accepting. -/
theorem schnorrOrProbFamily_complete (i : ℕ × F.Desc) :
    (F.schnorrOrProbFamily i).Complete
      (orRelation (fun α u => α • F.generator i.2 = u) (fun α u => α • F.generator i.2 = u)) :=
  orProofWith_complete (F.schnorrProbFamily_complete i) (F.schnorrProbFamily_complete i)
    (fun u c _ => F.mem_support_schnorrSimulator_accepts i u c)
    (fun u c _ => F.mem_support_schnorrSimulator_accepts i u c)

/-- **Efficient special soundness of the fair-coin OR-proof of two Schnorr protocols** (original
instantiation combining [BonehShoup2023], Example 19.2, p. 773, with Theorem 19.19, p. 789). -/
theorem efficientSpecialSoundness_orProof_schnorr :
    EfficientSpecialSoundness F.schnorrOrProbFamily
      (fun i => orRelation (fun α u => α • F.generator i.2 = u)
        (fun α u => α • F.generator i.2 = u))
      (F.schnorrEncoding.orProof F.schnorrEncoding)
      (fun i => encSum (F.encScalar i.2) (F.encScalar i.2))
      (fun i => orExtract (F.schnorrExtract i) (F.schnorrExtract i)) :=
  (EfficientSpecialSoundness.orProof
    (simulate₀ := F.schnorrIdealSimulate) (simulate₁ := F.schnorrIdealSimulate)
    rfl (fun _ => rfl) F.computableInPolyTime_schnorrSubChallengeWord F.schnorrSubChallengeWord_eq
    F.efficientSpecialSoundness_schnorrProb F.efficientSpecialSoundness_schnorrProb).of_verify_eq
    fun _ => by funext _ _ _ ⟨_, _, _⟩; rfl

private theorem closeTo_transcript_schnorrOrProbFamily (i : ℕ × F.Desc)
    {x : ZMod (F.order i.2) ⊕ ZMod (F.order i.2)} {y : F.Carrier i.2 × F.Carrier i.2}
    (hxy : orRelation (fun α u => α • F.generator i.2 = u)
      (fun α u => α • F.generator i.2 = u) x y)
    (c : ZMod (F.order i.2)) :
    CloseTo ((F.schnorrOrIdealFamily i).transcript x y c)
      ((F.schnorrOrProbFamily i).transcript x y c) (3 / 2 ^ i.1 : ℝ≥0∞) :=
  (closeTo_orProofWith_transcript
    (sampleChallenge := PMF.uniformOfFintype (ZMod (F.order i.2)))
    (sampleChallenge' := ProbComp.eval (F.familySampleExp i.1 i.2))
    (P₀ := F.schnorrFamily i) (P₀' := F.schnorrProbFamily i)
    (P₁ := F.schnorrFamily i) (P₁' := F.schnorrProbFamily i)
    (simulate₀ := F.schnorrIdealSimulate i)
    (simulate₀' := fun u c => ProbComp.eval (F.schnorrSimulator i u c))
    (simulate₁ := F.schnorrIdealSimulate i)
    (simulate₁' := fun u c => ProbComp.eval (F.schnorrSimulator i u c))
    hxy c (F.closeTo_familySampleExp_ennreal i)
    (F.simulatorRealizedBy_schnorrSimulator i y.1) (F.simulatorRealizedBy_schnorrSimulator i y.2)
    (fun α _ c₀ => F.closeTo_transcript_schnorrProb i α y.1 c₀)
    (fun α _ c₁ => F.closeTo_transcript_schnorrProb i α y.2 c₁)).mono
    (by simp only [← ENNReal.add_div]; norm_num)

/-- On every valid pair `(x, y)` and challenge `c`, the honest transcript of `schnorrOrProbFamily`
and the strict PPT simulator
`orSimulator (fun i => F.familySampleExp i.1 i.2) F.schnorrSimulator F.schnorrSimulator` are within
statistical distance `6 / 2 ^ n` (`3 / 2 ^ n` from the honest OR prover's three `sampleExp` draws
and `3 / 2 ^ n` from the OR simulator's three `sampleExp` draws; original instantiation combining
[BonehShoup2023], Example 19.3, p. 774, with Theorem 19.19, p. 789, relaxing Definition 19.5(ii)'s
identical transcript distribution to `6 / 2 ^ n` statistical closeness in the strict-PPT fair-coin
model). -/
theorem closeTo_transcript_schnorrOrProbFamily_simulator (i : ℕ × F.Desc)
    {x : ZMod (F.order i.2) ⊕ ZMod (F.order i.2)} {y : F.Carrier i.2 × F.Carrier i.2}
    (hxy : orRelation (fun α u => α • F.generator i.2 = u)
      (fun α u => α • F.generator i.2 = u) x y)
    (c : ZMod (F.order i.2)) :
    CloseTo ((F.schnorrOrProbFamily i).transcript x y c)
      (ProbComp.eval
        (orSimulator (fun i => F.familySampleExp i.1 i.2) F.schnorrSimulator F.schnorrSimulator
          i y c))
      (6 / 2 ^ i.1) :=
  ((simulatorRealizedBy_orSimulator F.closeTo_familySampleExp_ennreal
    F.simulatorRealizedBy_schnorrSimulator
    F.simulatorRealizedBy_schnorrSimulator).closeTo_transcript_of_closeTo
    (P := F.schnorrOrIdealFamily) (P' := F.schnorrOrProbFamily) (δP := fun j => 3 / 2 ^ j.1)
    (fun _ => orProof_specialHVZK schnorr_specialHVZK schnorr_specialHVZK) hxy
    (F.closeTo_transcript_schnorrOrProbFamily i hxy c)).mono
    (by simp only [← ENNReal.add_div]; norm_num)

/-- In Attack Game 20.4 (`chvzkRealGame` vs `chvzkSimGame`), the fair-coin OR-proof
`schnorrOrProbFamily` and
`orSimulator (fun i => F.familySampleExp i.1 i.2) F.schnorrSimulator F.schnorrSimulator` differ in
distinguishing advantage by at most `6 / 2 ^ n` against *every* adversary (including computationally
unbounded ones). -/
theorem advantage_chvzkGame_schnorrOrProbFamily_le {σ : Type} (setup : ℕ → PMF F.Desc)
    (A : CHVZKAdversary (ℕ × F.Desc)
      (fun i => ZMod (F.order i.2) ⊕ ZMod (F.order i.2))
      (fun i => F.Carrier i.2 × F.Carrier i.2)
      (fun i => F.Carrier i.2 × F.Carrier i.2)
      (fun i => ZMod (F.order i.2))
      (fun i => ZMod (F.order i.2) × ZMod (F.order i.2) × ZMod (F.order i.2)) σ) (n : ℕ) :
    Game.advantage
      (chvzkRealGame F.schnorrOrProbFamily
        (fun i => orRelation (fun α u => α • F.generator i.2 = u)
          (fun α u => α • F.generator i.2 = u))
        (fun m => (setup m).map (m, ·)) A n)
      (chvzkSimGame
        (fun i => orRelation (fun α u => α • F.generator i.2 = u)
          (fun α u => α • F.generator i.2 = u))
        (fun m => (setup m).map (m, ·))
        (orSimulator (fun i => F.familySampleExp i.1 i.2) F.schnorrSimulator F.schnorrSimulator)
        A n) ≤
      6 / 2 ^ n :=
  ((simulatorRealizedBy_orSimulator F.closeTo_familySampleExp_ennreal
    F.simulatorRealizedBy_schnorrSimulator
    F.simulatorRealizedBy_schnorrSimulator).advantage_chvzkGame_le_of_closeTo_transcript
    (P := F.schnorrOrIdealFamily) (P' := F.schnorrOrProbFamily)
    (εP := 3 / 2 ^ n) (εS := 3 / 2 ^ n)
    (fun _ => orProof_specialHVZK schnorr_specialHVZK schnorr_specialHVZK)
    (fun i hi _ _ hxy c => by
      supp_cases hi with ⟨d, -, rfl⟩
      simpa using F.closeTo_transcript_schnorrOrProbFamily (n, d) hxy c)
    (fun i hi => by
      supp_cases hi
      simp only [ENNReal.coe_div (by positivity : (2 ^ n : ℝ≥0) ≠ 0), ENNReal.coe_ofNat,
        ENNReal.coe_pow, ← ENNReal.add_div]; norm_num)
    A).trans_eq (by ring)

/-- **Computational special HVZK of the fair-coin OR-proof of two Schnorr protocols** (original
instantiation combining [BonehShoup2023], Example 19.3, p. 774, and Theorem 19.19, p. 789, with
Definition 20.6, p. 840): against the fair-coin honest prover of `schnorrOrProbFamily`, the strict
PPT simulator
`orSimulator (fun i => F.familySampleExp i.1 i.2) F.schnorrSimulator F.schnorrSimulator`
satisfies Definition 20.6 with exact zero acceptance error (`δ = fun _ => 0`), relaxing
Theorem 19.19's exact transcript identity to `6 / 2 ^ n` statistical closeness
(`closeTo_transcript_schnorrOrProbFamily_simulator`) and Definition 20.6 in the strict-PPT
fair-coin model. -/
theorem computationalSpecialHVZK_orProof_schnorr (setup : ℕ → PMF F.Desc) :
    ComputationalSpecialHVZK F.schnorrOrProbFamily
      (fun i => orRelation (fun α u => α • F.generator i.2 = u)
        (fun α u => α • F.generator i.2 = u))
      (F.schnorrEncoding.orProof F.schnorrEncoding)
      (fun i => encSum (F.encScalar i.2) (F.encScalar i.2))
      (fun n => (setup n).map (n, ·))
      (orSimulator (fun i => F.familySampleExp i.1 i.2) F.schnorrSimulator F.schnorrSimulator)
      (fun _ => 0) where
  ppt := isPPT_orSimulator rfl (fun _ => rfl)
    (F.isPPTOn_familySampleExp (ComputableInPolyTime.fst encUnary F.encDesc)
      (ComputableInPolyTime.snd encUnary F.encDesc))
    F.computableInPolyTime_schnorrSubChallengeWord F.schnorrSubChallengeWord_eq
    F.isPPT_schnorrSimulator F.isPPT_schnorrSimulator
  accepts i y c := one_sub_zero_le_toOuterMeasure fun tz htz => by
    supp_cases htz [orSimulator] with ⟨c₀, -, a, ha, b, hb, rfl⟩
    exact orProofWith_accepts_iff.mpr
      ⟨F.mem_support_schnorrSimulator_accepts i y.1 c₀ ha,
       F.mem_support_schnorrSimulator_accepts i y.2 (c - c₀) hb⟩
  indistinguishable _ A _ := by
    negligible using F.advantage_chvzkGame_schnorrOrProbFamily_le setup A

/-! #### `k`-fold parallel repetition (`parallelRepetition`) -/

/-- **Efficient special soundness of the `k`-fold parallel repetition of the fair-coin Schnorr
protocol** (original instantiation combining [BonehShoup2023], Example 19.2, p. 773, with
Exercise 19.6(b), pp. 810–811, allowing `k = 0`). -/
theorem efficientSpecialSoundness_parallelRepetition_schnorr (k : ℕ × F.Desc → ℕ) :
    EfficientSpecialSoundness
      (fun i => (F.schnorrProbFamily i).parallelRepetition (k i))
      (fun i α u => α • F.generator i.2 = u)
      (F.schnorrEncoding.parallelRepetition k)
      (fun i => F.encScalar i.2)
      (fun i => parallelExtract (F.schnorrExtract i) (k i)) :=
  EfficientSpecialSoundness.parallelRepetition_of_default
    ((funext fun i => show F.encScalar i.2 0 = encNat 0 by simp [encScalar] :
      (fun i : ℕ × F.Desc => F.encScalar i.2 default) = fun _ => encNat 0) ▸
      ComputableInPolyTime.const _)
    F.efficientSpecialSoundness_schnorrProb

private theorem closeTo_transcript_parallelRepetition_schnorrProbFamily (k : ℕ × F.Desc → ℕ)
    (i : ℕ × F.Desc) (α : ZMod (F.order i.2)) (u : F.Carrier i.2)
    (c : Fin (k i) → ZMod (F.order i.2)) :
    CloseTo (((F.schnorrFamily i).parallelRepetition (k i)).transcript α u c)
      (((F.schnorrProbFamily i).parallelRepetition (k i)).transcript α u c)
      ((k i : ℝ≥0∞) / 2 ^ i.1) := by
  simpa only [mul_one_div] using
    closeTo_parallelRepetition_transcript (P := F.schnorrFamily i) (P' := F.schnorrProbFamily i)
      (δ := (1 / 2 ^ i.1 : ℝ≥0∞)) fun j => F.closeTo_transcript_schnorrProb i α u (c j)

/-- On every valid pair `(α, u)` and challenge tuple `c`, the honest transcript of the `k`-fold
parallel repetition `(F.schnorrProbFamily i).parallelRepetition (k i)` and the strict PPT simulator
`parallelSimulator F.schnorrSimulator k` are within statistical distance `2 * k i / 2 ^ n`
(`k i / 2 ^ n` from the `k i` honest commitment nonces and `k i / 2 ^ n` from the `k i` simulated
responses; original instantiation combining [BonehShoup2023], Example 19.3, p. 774, with
Exercise 19.6(c), pp. 810–811, allowing `k = 0` and relaxing Definition 19.5(ii)'s identical
transcript distribution to `2 * k i / 2 ^ n` statistical closeness in the strict-PPT fair-coin
model). -/
theorem closeTo_transcript_parallelRepetition_schnorrProbFamily_simulator (k : ℕ × F.Desc → ℕ)
    (i : ℕ × F.Desc) {α : ZMod (F.order i.2)} {u : F.Carrier i.2}
    (hxy : α • F.generator i.2 = u) (c : Fin (k i) → ZMod (F.order i.2)) :
    CloseTo (((F.schnorrProbFamily i).parallelRepetition (k i)).transcript α u c)
      (ProbComp.eval (parallelSimulator F.schnorrSimulator k i u c))
      ((2 * k i : ℕ) / 2 ^ i.1) :=
  ((simulatorRealizedBy_parallelSimulator k
    F.simulatorRealizedBy_schnorrSimulator).closeTo_transcript_of_closeTo
    (P := fun j => (F.schnorrFamily j).parallelRepetition (k j))
    (P' := fun j => (F.schnorrProbFamily j).parallelRepetition (k j))
    (δP := fun j => (k j : ℝ≥0∞) / 2 ^ j.1)
    (fun j => parallelRepetition_specialHVZK (k := k j) schnorr_specialHVZK) hxy
    (F.closeTo_transcript_parallelRepetition_schnorrProbFamily k i α u c)).mono
    (le_of_eq (by rw [mul_one_div, ← ENNReal.add_div, ← two_mul, Nat.cast_mul, Nat.cast_ofNat]))

/-- When `k (n, d) ≤ K` across `(setup n).support`, Attack Game 20.4 distinguishing advantage for
the `k`-fold parallel repetition of `schnorrProbFamily` and `parallelSimulator F.schnorrSimulator k`
is at most `2 * K / 2 ^ n` against *every* adversary (including computationally unbounded ones). -/
theorem advantage_chvzkGame_parallelRepetition_schnorrProbFamily_le {σ : Type}
    (k : ℕ × F.Desc → ℕ) (setup : ℕ → PMF F.Desc) (n K : ℕ)
    (hk : ∀ d ∈ (setup n).support, k (n, d) ≤ K)
    (A : CHVZKAdversary (ℕ × F.Desc)
      (fun i => ZMod (F.order i.2))
      (fun i => F.Carrier i.2)
      (fun i => Fin (k i) → F.Carrier i.2)
      (fun i => Fin (k i) → ZMod (F.order i.2))
      (fun i => Fin (k i) → ZMod (F.order i.2)) σ) :
    Game.advantage
      (chvzkRealGame (fun i => (F.schnorrProbFamily i).parallelRepetition (k i))
        (fun i α u => α • F.generator i.2 = u)
        (fun m => (setup m).map (m, ·)) A n)
      (chvzkSimGame (fun i α u => α • F.generator i.2 = u)
        (fun m => (setup m).map (m, ·))
        (parallelSimulator F.schnorrSimulator k) A n) ≤
      (2 * K : ℝ≥0) / 2 ^ n := by
  have hle {d} (hd : d ∈ (setup n).support) :
      (k (n, d) : ℝ≥0∞) / 2 ^ n ≤ ((K : ℝ≥0) / 2 ^ n : ℝ≥0) := by
    simpa only [ENNReal.coe_div (by positivity : (2 ^ n : ℝ≥0) ≠ 0), ENNReal.coe_natCast,
      ENNReal.coe_pow, ENNReal.coe_ofNat] using
      ENNReal.div_le_div_right (Nat.cast_le.mpr (hk d hd)) (2 ^ n : ℝ≥0∞)
  exact ((simulatorRealizedBy_parallelSimulator k
    F.simulatorRealizedBy_schnorrSimulator).advantage_chvzkGame_le_of_closeTo_transcript
    (P := fun j => (F.schnorrFamily j).parallelRepetition (k j))
    (P' := fun i => (F.schnorrProbFamily i).parallelRepetition (k i))
    (εP := (K : ℝ≥0) / 2 ^ n) (εS := (K : ℝ≥0) / 2 ^ n)
    (fun j => parallelRepetition_specialHVZK (k := k j) schnorr_specialHVZK)
    (fun i hi α u _ c => by
      supp_cases hi with ⟨d, hd, rfl⟩
      exact (F.closeTo_transcript_parallelRepetition_schnorrProbFamily k _ α u c).mono (hle hd))
    (fun i hi => by
      supp_cases hi with ⟨d, hd, rfl⟩
      simpa only [mul_one_div] using hle hd) A).trans_eq (by ring)

/-- **Computational special HVZK of the `k`-fold parallel repetition of the fair-coin Schnorr
protocol** (original instantiation combining [BonehShoup2023], Example 19.3, p. 774, and
Exercise 19.6(c), pp. 810–811, with Definition 20.6, p. 840): when `k (n, d) ≤ K n` across
`(setup n).support` for a polynomially bounded `K : ℕ → ℕ`, the strict PPT simulator
`parallelSimulator F.schnorrSimulator k` satisfies Definition 20.6 against
`(F.schnorrProbFamily i).parallelRepetition (k i)` with exact zero acceptance error
(`δ = fun _ => 0`), allowing `k = 0` and relaxing Exercise 19.6(c)'s exact transcript identity to
`2 * k / 2 ^ n` statistical closeness
(`closeTo_transcript_parallelRepetition_schnorrProbFamily_simulator`) and Definition 20.6 in the
strict-PPT fair-coin model. -/
theorem computationalSpecialHVZK_parallelRepetition_schnorr
    (k : ℕ × F.Desc → ℕ) (setup : ℕ → PMF F.Desc)
    {K : ℕ → ℕ} (hK : PolynomiallyBounded K)
    (hk : ∀ n, ∀ d ∈ (setup n).support, k (n, d) ≤ K n) :
    ComputationalSpecialHVZK
      (fun i => (F.schnorrProbFamily i).parallelRepetition (k i))
      (fun i α u => α • F.generator i.2 = u)
      (F.schnorrEncoding.parallelRepetition k)
      (fun i => F.encScalar i.2)
      (fun n => (setup n).map (n, ·))
      (parallelSimulator F.schnorrSimulator k)
      (fun _ => 0) where
  ppt := isPPT_parallelSimulator k F.isPPT_schnorrSimulator
  accepts i y c := one_sub_zero_le_toOuterMeasure fun tz htz => by
    supp_cases htz [parallelSimulator, ProbComp.eval_pi_eq_piFin, PMF.mem_support_piFin_iff] with
      ⟨v, hv, rfl⟩
    exact parallelRepetition_accepts_iff.mpr fun j =>
      F.mem_support_schnorrSimulator_accepts i y (c j) (hv j)
  indistinguishable _ A _ := by
    negligible using fun n =>
      F.advantage_chvzkGame_parallelRepetition_schnorrProbFamily_le k setup n (K n) (hk n) A

end Cslib.Crypto.PrimeOrderGroupFamily
