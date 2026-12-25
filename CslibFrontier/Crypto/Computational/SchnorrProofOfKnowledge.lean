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
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.SqrtExpect
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.Rewinding
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Schnorr's protocol is a proof of knowledge of discrete logarithms

Schnorr's Sigma protocol `schnorrProbFamily` ([BonehShoup2023]), indexed by a unary security
parameter `n` and a group description `d`, is a proof of knowledge of the discrete logarithm of
the statement `u`. The knowledge extractor `schnorrKnowledgeExtractor A` is the generic rewinding
extractor of `CslibFrontier.Crypto.Protocols.SigmaProtocol.ProofOfKnowledge` for a uniform
word-level prover `A : MaliciousProver (ℕ × F.Desc)` (with no auxiliary input). It draws its two
challenges with the fair-coin sampler `familySampleExp` and computes `(c - c')⁻¹ (z - z')` modulo
the group order `q` with `schnorrExtractWord`.

* **Word-verifier bridge** (`acceptsWord_schnorr_iff`, `acceptsWord_schnorr_canonicalize_iff`):
  `AcceptsWord` for `schnorrFamily` / `schnorrProbFamily` holds if and only if the certified
  polynomial-time verifier `encodeSchnorrVerify` accepts and the response word `z` is in canonical
  binary form `(ofBits z % F.order d).bits`. Reducing `z` modulo `F.order d` aligns `AcceptsWord`
  with `encodeSchnorrVerify` on all response words without changing `schnorrExtractWord`.
* **Efficiency** (`isPPTOn_schnorrKnowledgeExtractor`, `isPPTOn_schnorrProbAcceptExperiment`,
  `isPPTOn_schnorrProbImpersonationExperiment`): the extractor and the fair-coin verification /
  impersonation experiments are uniform strict PPT whenever `A` is (with no auxiliary input).
* **Fair-coin extraction** (`sq_sub_mul_le_schnorrExtractionGame`,
  `le_add_sqrt_schnorrExtractionGame`): for every group description `d` of order `q` and every
  statement `u`, when the verifier draws its challenge with the fair-coin sampler
  `familySampleExp n d` and verifies with `encodeSchnorrVerify` (`schnorrProbAcceptExperiment`),
  the acceptance probability `ε` of an arbitrary `A : MaliciousProver (ℕ × F.Desc)` and the
  probability `ε'` that `schnorrKnowledgeExtractor A` outputs the binary encoding of the discrete
  logarithm of `u` satisfy

    `ε ^ 2 - (1 / q + 1 / 2 ^ n) * ε ≤ ε'`   and   `ε ≤ 1 / q + 1 / 2 ^ n + √ε'`.

  The term `1 / 2 ^ n` comes from the fair-coin challenge sampler `familySampleExp`, which is
  within statistical distance `1 / 2 ^ n` of uniform on `ZMod q`.
* **Fair-coin random-key direct impersonation under `DiscreteLog`**
  (`succProbability_schnorrProbImpersonationGame_le`,
  `DiscreteLog.negligible_schnorrProbImpersonationGame`): sampling the key with the strict-PPT
  key generator `schnorrSigKeyGen`, the challenge with `familySampleExp`, and verifying with
  `encodeSchnorrVerify` (`schnorrProbImpersonationGame`), every uniform strict PPT prover succeeds
  with probability at most `(∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal + 2 / 2 ^ n + √ε'`
  (negligible under `DiscreteLog`, with no uniform group-order lower-bound floor). This is
  key-only direct-attack impersonation security (without transcript eavesdropping); for `k`-bit
  challenges and eavesdropping security see `negligible_schnorrDirectProbGame` and
  `negligible_schnorrEavesdropProbGame` in `CslibFrontier.Crypto.Computational.SchnorrEavesdrop`.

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
  extractor for word-level provers (without auxiliary input).
* `Cslib.Crypto.PrimeOrderGroupFamily.schnorrProbAcceptExperiment`: fair-coin executable acceptance
  experiment using `familySampleExp` and `encodeSchnorrVerify`.
* `Cslib.Crypto.PrimeOrderGroupFamily.schnorrProbImpersonationExperiment`,
  `Cslib.Crypto.PrimeOrderGroupFamily.schnorrProbImpersonationGame`: fair-coin random-key
  direct-impersonation experiment and game using `schnorrSigKeyGen`, `familySampleExp`, and
  `encodeSchnorrVerify`.
* `Cslib.Crypto.PrimeOrderGroupFamily.schnorrPoKToDLogSolver`: the discrete-logarithm solver
  built from `schnorrKnowledgeExtractor`.
* `Cslib.Crypto.PrimeOrderGroupFamily.schnorrSubChallengeWord`: word-level challenge subtraction
  modulo the group order for `orProofWith` composition.
* `Cslib.Crypto.PrimeOrderGroupFamily.schnorrOrProbFamily`: fair-coin OR-proof of two Schnorr
  protocols using `familySampleExp`, `schnorrProbFamily`, and `schnorrSimulator`.

## Main results

* `Cslib.Crypto.PrimeOrderGroupFamily.acceptsWord_schnorr_iff`,
  `Cslib.Crypto.PrimeOrderGroupFamily.acceptsWord_schnorr_canonicalize_iff`: exact bridge between
  `AcceptsWord` and `encodeSchnorrVerify` plus canonical binary scalar form.
* `Cslib.Crypto.PrimeOrderGroupFamily.isPPTOn_schnorrKnowledgeExtractor`,
  `Cslib.Crypto.PrimeOrderGroupFamily.isPPTOn_schnorrProbAcceptExperiment`,
  `Cslib.Crypto.PrimeOrderGroupFamily.isPPTOn_schnorrProbImpersonationExperiment`: uniform strict
  PPT certificates.
* `Cslib.Crypto.PrimeOrderGroupFamily.sq_sub_mul_le_schnorrExtractionGame`,
  `Cslib.Crypto.PrimeOrderGroupFamily.sq_sub_mul_le_bind_schnorrExtractionGame`,
  `Cslib.Crypto.PrimeOrderGroupFamily.le_add_sqrt_schnorrExtractionGame`,
  `Cslib.Crypto.PrimeOrderGroupFamily.le_add_sqrt_bind_schnorrExtractionGame`:
  fair-coin, `encodeSchnorrVerify`-verified extraction bounds
  `ε ^ 2 - (1 / q + 1 / 2 ^ n) * ε ≤ ε'` and `ε ≤ 1 / q + 1 / 2 ^ n + √ε'` on every statement
  and averaged over any statement distribution.
* `Cslib.Crypto.PrimeOrderGroupFamily.succProbability_schnorrProbImpersonationGame_le`,
  `Cslib.Crypto.PrimeOrderGroupFamily.DiscreteLog.negligible_schnorrProbImpersonationGame`:
  fair-coin random-key direct-impersonation security under `DiscreteLog`.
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

/-! ### Word verifier bridge (`AcceptsWord` vs `encodeSchnorrVerify`) -/

/-- `AcceptsWord` for Schnorr's protocol holds on `(u, t, c, z)` if and only if the
polynomial-time verifier `F.encodeSchnorrVerify` accepts and the response word `z` is in canonical
binary normal form `(ofBits z % F.order d).bits` (representing a scalar in `[0, F.order d)` with
no trailing `false` bits). The same equivalence holds for `F.schnorrProbFamily`, which shares the
verifier of `F.schnorrFamily`. -/
theorem acceptsWord_schnorr_iff (n : ℕ) (d : F.Desc) (u : F.Carrier d) (t : List Bool)
    (c : ZMod (F.order d)) (z : List Bool) :
    AcceptsWord F.schnorrFamily F.schnorrEncoding (n, d) u t c z ↔
      F.encodeSchnorrVerify d (F.encode d u) t (F.encScalar d c) z = true ∧
        z = (ofBits z % F.order d).bits := by
  have hc : (ofBits (F.encScalar d c) : ZMod (F.order d)) = c := by
    simp only [encScalar, Function.Embedding.coeFn_mk, encNat_apply, ofBits_bits,
      ZMod.natCast_zmod_val]
  constructor
  · rintro ⟨t', z', ht', hz', hacc⟩
    have hz_eq : z = z'.val.bits := hz'.symm
    have hofz : ofBits z = z'.val := by simp only [hz_eq, ofBits_bits]
    have hz_can : z = (ofBits z % F.order d).bits := by
      rw [hofz, Nat.mod_eq_of_lt (ZMod.val_lt z'), hz_eq]
    have hsmul : z' • F.generator d = t' + c • u := by
      simpa only [schnorrFamily, schnorr_accepts_iff, Function.Embedding.refl_apply] using hacc
    refine ⟨(F.encodeSchnorrVerify_eq_true_iff d u t (F.encScalar d c) z).mpr ?_, hz_can⟩
    rw [hc, hofz, ZMod.natCast_zmod_val, ← ht', ← eq_sub_iff_add_eq.mpr hsmul.symm]
    rfl
  · rintro ⟨hver, hcan⟩
    have ht := (F.encodeSchnorrVerify_eq_true_iff d u t (F.encScalar d c) z).mp hver
    rw [hc] at ht
    refine ⟨(ofBits z : ZMod (F.order d)) • F.generator d - c • u, (ofBits z : ZMod (F.order d)),
      ht.symm, ?_, ?_⟩
    · simp only [schnorrEncoding, encScalar, Function.Embedding.coeFn_mk, encNat_apply,
        ZMod.val_natCast, ← hcan]
    · simp only [schnorrFamily, schnorr_accepts_iff, Function.Embedding.refl_apply, sub_add_cancel]

/-- Canonicalizing a response word via `z ↦ (ofBits z % F.order d).bits` aligns `AcceptsWord`
with the polynomial-time verifier `F.encodeSchnorrVerify` for all response words `z`. -/
theorem acceptsWord_schnorr_canonicalize_iff (n : ℕ) (d : F.Desc) (u : F.Carrier d)
    (t : List Bool) (c : ZMod (F.order d)) (z : List Bool) :
    AcceptsWord F.schnorrFamily F.schnorrEncoding (n, d) u t c ((ofBits z % F.order d).bits) ↔
      F.encodeSchnorrVerify d (F.encode d u) t (F.encScalar d c) z = true := by
  rw [F.acceptsWord_schnorr_iff, F.encodeSchnorrVerify_eq_true_iff,
    F.encodeSchnorrVerify_eq_true_iff]
  simp only [ofBits_bits, Nat.mod_mod, ZMod.natCast_mod, and_true]

/-! ### Knowledge extraction and fair-coin acceptance -/

/-- The rewinding knowledge extractor for Schnorr's protocol: run the uniform word-level prover `A`
(without auxiliary input) to its commitment, answer two challenges sampled by `familySampleExp`
from the same state, and apply `schnorrExtractWord` to the two conversations. -/
noncomputable def schnorrKnowledgeExtractor (A : MaliciousProver (ℕ × F.Desc)) :
    (ℕ × F.Desc) × List Bool → ProbComp (List Bool) :=
  knowledgeExtractor F.schnorrEncoding (fun i => F.familySampleExp i.1 i.2) F.schnorrExtractWord A

/-- **Schnorr's knowledge extractor is uniform strict PPT** whenever the uniform word-level prover
`A : MaliciousProver (ℕ × F.Desc)` (without auxiliary input) is. -/
theorem isPPTOn_schnorrKnowledgeExtractor {A : MaliciousProver (ℕ × F.Desc)}
    (hA : A.IsPPT (encProd encUnary F.encDesc)) :
    IsPPTOn (encProd (encProd encUnary F.encDesc) encBits) encBits
      (F.schnorrKnowledgeExtractor A) :=
  isPPTOn_knowledgeExtractor (enc := F.schnorrEncoding)
    (F.isPPTOn_familySampleExp (ComputableInPolyTime.fst encUnary F.encDesc)
      (ComputableInPolyTime.snd encUnary F.encDesc))
    F.computableInPolyTime_schnorrExtractWord hA

/-- Fair-coin Schnorr acceptance experiment on group description `d` and encoded public key `pk`
at security parameter `n`: run `A.commit (n, d) pk`, sample a challenge word
`c ← F.encScalar d <$> F.familySampleExp n d` (within statistical distance `1 / 2 ^ n` of uniform
on `ZMod (F.order d)`), run `A.respond (n, d) s c`, and verify with the certified polynomial-time
verifier `F.encodeSchnorrVerify` (which reduces response words modulo `F.order d`, accepting both
canonical and non-canonical response encodings). -/
noncomputable def schnorrProbAcceptExperiment (A : MaliciousProver (ℕ × F.Desc))
    (n : ℕ) (d : F.Desc) (pk : List Bool) : ProbComp Bool := do
  let (t, s) ← A.commit (n, d) pk
  let c ← F.encScalar d <$> F.familySampleExp n d
  let z ← A.respond (n, d) s c
  return F.encodeSchnorrVerify d pk t c z

/-- `schnorrProbAcceptExperiment A` is uniform strict PPT in `(n, d, pk)` whenever `A` is. -/
theorem isPPTOn_schnorrProbAcceptExperiment {A : MaliciousProver (ℕ × F.Desc)}
    (hA : A.IsPPT (encProd encUnary F.encDesc)) :
    IsPPTOn (encProd (encProd encUnary F.encDesc) encBits) encBool
      (fun p => F.schnorrProbAcceptExperiment A p.1.1 p.1.2 p.2) := by
  have _ := hA.commit
  have _ := hA.respond
  have _ := F.isPPTOn_familySampleExp
    (encIn := encProd (encProd encUnary F.encDesc) encBits)
    (n := fun p => p.1.1) (d := fun p => p.1.2) (by fun_prop) (by fun_prop)
  realize_ppt [schnorrProbAcceptExperiment]

private def schnorrCanonicalizeProver (A : MaliciousProver (ℕ × F.Desc)) :
    MaliciousProver (ℕ × F.Desc) where
  commit := A.commit
  respond i s c := (fun z => (ofBits z % F.order i.2).bits) <$> A.respond i s c

private theorem eval_schnorrProbAcceptExperiment_eq_acceptanceGame
    (A : MaliciousProver (ℕ × F.Desc)) (n : ℕ) (d : F.Desc) (u : F.Carrier d) :
    ProbComp.eval (F.schnorrProbAcceptExperiment A n d (F.encode d u)) =
      acceptanceGame F.schnorrFamily F.schnorrEncoding (F.schnorrCanonicalizeProver A) (n, d) u
        (ProbComp.eval (F.familySampleExp n d)) := by
  classical
  simp only [schnorrProbAcceptExperiment, acceptanceGame, schnorrCanonicalizeProver, pmf_norm]
  refine congrArg (PMF.bind _) (funext fun ts => congrArg (PMF.bind _) (funext fun c =>
    congrArg (PMF.bind _) (funext fun z => congrArg PMF.pure ?_)))
  simp only [F.acceptsWord_schnorr_canonicalize_iff, Bool.decide_eq_true]

private theorem extractionGame_schnorrCanonicalize (A : MaliciousProver (ℕ × F.Desc))
    (n : ℕ) (d : F.Desc) (u : F.Carrier d) :
    extractionGame F.schnorrEncoding (fun i => F.encScalar i.2)
        (fun i α u => α • F.generator i.2 = u)
        (knowledgeExtractor F.schnorrEncoding (fun i => F.familySampleExp i.1 i.2)
          F.schnorrExtractWord (F.schnorrCanonicalizeProver A)) (n, d) u =
      extractionGame F.schnorrEncoding (fun i => F.encScalar i.2)
        (fun i α u => α • F.generator i.2 = u) (F.schnorrKnowledgeExtractor A) (n, d) u := by
  have heq : ProbComp.eval (knowledgeExtractor F.schnorrEncoding
      (fun i => F.familySampleExp i.1 i.2) F.schnorrExtractWord (F.schnorrCanonicalizeProver A)
      ((n, d), F.schnorrEncoding.statement (n, d) u)) =
      ProbComp.eval (F.schnorrKnowledgeExtractor A
        ((n, d), F.schnorrEncoding.statement (n, d) u)) := by
    simp only [schnorrKnowledgeExtractor, knowledgeExtractor, schnorrCanonicalizeProver,
      schnorrExtractWord, extractNat, ofBits_bits, Nat.mod_mod, pmf_norm]
  simp only [extractionGame, heq]

/-- **Average-statement fair-coin rewinding extraction for Schnorr's protocol.** At security
parameter `n`, in the group `d` of order `q`, and for any statement distribution `μ`, for an
arbitrary word-level prover `A` (without auxiliary input), if `A` succeeds in
`schnorrProbAcceptExperiment` (using fair-coin `familySampleExp` challenges and the polynomial-time
verifier `encodeSchnorrVerify`) with average probability `ε` over `u ← μ`, then
`schnorrKnowledgeExtractor A` outputs the binary encoding of the discrete logarithm of `u` with
average probability `ε'` satisfying `ε ^ 2 - (1 / q + 1 / 2 ^ n) * ε ≤ ε'`. -/
theorem sq_sub_mul_le_bind_schnorrExtractionGame (A : MaliciousProver (ℕ × F.Desc)) (n : ℕ)
    (d : F.Desc) (μ : PMF (F.Carrier d)) :
    (Game.succProbability (μ.bind fun u =>
        ProbComp.eval (F.schnorrProbAcceptExperiment A n d (F.encode d u))) : ℝ) ^ 2 -
      (1 / F.order d + 1 / 2 ^ n) * Game.succProbability (μ.bind fun u =>
        ProbComp.eval (F.schnorrProbAcceptExperiment A n d (F.encode d u))) ≤
      Game.succProbability (μ.bind fun u =>
        extractionGame F.schnorrEncoding (fun i => F.encScalar i.2)
          (fun i α u => α • F.generator i.2 = u) (F.schnorrKnowledgeExtractor A) (n, d) u) := by
  have hsq := sq_sub_mul_le_bind_extractionGame
    F.efficientSpecialSoundness_schnorr.specialSoundness
    F.extractorRealizedBy_schnorrExtractWord (fun i => F.familySampleExp i.1 i.2)
    (F.schnorrCanonicalizeProver A) (n, d) μ
    (κ := (1 / F.order d + 1 / 2 ^ n : ℝ)) fun c => by
      simpa only [ZMod.card, NNReal.coe_div, NNReal.coe_one, NNReal.coe_pow, NNReal.coe_ofNat] using
        (F.closeTo_uniform_familySampleExp n d).toReal_apply_le_of_uniformOfFintype c
  simpa only [← F.eval_schnorrProbAcceptExperiment_eq_acceptanceGame A n d,
    F.extractionGame_schnorrCanonicalize A n d] using hsq

/-- **Fair-coin rewinding extraction for Schnorr's protocol.** At security parameter `n`, in group
`d` of order `q`, and on every statement `u`, for an arbitrary word-level prover `A` (without
auxiliary input), if `A` succeeds in `schnorrProbAcceptExperiment` (fair-coin `familySampleExp`
challenges and `encodeSchnorrVerify`) with probability `ε`, then `schnorrKnowledgeExtractor A`
outputs the binary encoding of the discrete logarithm of `u` with probability `ε'` satisfying
`ε ^ 2 - (1 / q + 1 / 2 ^ n) * ε ≤ ε'`. -/
theorem sq_sub_mul_le_schnorrExtractionGame (A : MaliciousProver (ℕ × F.Desc)) (n : ℕ)
    (d : F.Desc) (u : F.Carrier d) :
    (Game.succProbability
        (ProbComp.eval (F.schnorrProbAcceptExperiment A n d (F.encode d u))) : ℝ) ^ 2 -
      (1 / F.order d + 1 / 2 ^ n) * Game.succProbability
        (ProbComp.eval (F.schnorrProbAcceptExperiment A n d (F.encode d u))) ≤
      Game.succProbability (extractionGame F.schnorrEncoding (fun i => F.encScalar i.2)
        (fun i α u => α • F.generator i.2 = u) (F.schnorrKnowledgeExtractor A) (n, d) u) := by
  simpa only [PMF.pure_bind] using
    F.sq_sub_mul_le_bind_schnorrExtractionGame A n d (PMF.pure u)

/-- **Average-statement proof of knowledge for fair-coin Schnorr.** Square-root form of
`sq_sub_mul_le_bind_schnorrExtractionGame`: for any statement distribution `μ` and any word-level
prover `A` (without auxiliary input), `ε ≤ 1 / q + 1 / 2 ^ n + √ε'`. -/
theorem le_add_sqrt_bind_schnorrExtractionGame (A : MaliciousProver (ℕ × F.Desc)) (n : ℕ)
    (d : F.Desc) (μ : PMF (F.Carrier d)) :
    (Game.succProbability (μ.bind fun u =>
        ProbComp.eval (F.schnorrProbAcceptExperiment A n d (F.encode d u))) : ℝ) ≤
      1 / F.order d + 1 / 2 ^ n +
        √(Game.succProbability (μ.bind fun u =>
          extractionGame F.schnorrEncoding (fun i => F.encScalar i.2)
            (fun i α u => α • F.generator i.2 = u) (F.schnorrKnowledgeExtractor A) (n, d) u)) :=
  Rewinding.le_add_sqrt_of_sq_sub_mul_le (by positivity)
    (F.sq_sub_mul_le_bind_schnorrExtractionGame A n d μ)

/-- **Schnorr's protocol is a proof of knowledge of discrete logarithms** (fair-coin verifier using
`familySampleExp` and certified polynomial-time verifier `encodeSchnorrVerify`). At security
parameter `n`, in group `d` of order `q`, and on every statement `u`, for any word-level prover `A`
(without auxiliary input), `ε ≤ 1 / q + 1 / 2 ^ n + √ε'`. -/
theorem le_add_sqrt_schnorrExtractionGame (A : MaliciousProver (ℕ × F.Desc)) (n : ℕ)
    (d : F.Desc) (u : F.Carrier d) :
    (Game.succProbability
        (ProbComp.eval (F.schnorrProbAcceptExperiment A n d (F.encode d u))) : ℝ) ≤
      1 / F.order d + 1 / 2 ^ n +
        √(Game.succProbability (extractionGame F.schnorrEncoding (fun i => F.encScalar i.2)
          (fun i α u => α • F.generator i.2 = u) (F.schnorrKnowledgeExtractor A) (n, d) u)) :=
  Rewinding.le_add_sqrt_of_sq_sub_mul_le (by positivity)
    (F.sq_sub_mul_le_schnorrExtractionGame A n d u)

/-! ### Random-key direct impersonation under `DiscreteLog` -/

/-- Fair-coin random-key direct-impersonation experiment for Schnorr's protocol at security
parameter `n` and group description `d`: generate the public key with the strict-PPT key generator
`F.schnorrSigKeyGen n d` (using `F.sampleExp n d`), draw the verifier challenge with
`F.familySampleExp n d`, and verify with the certified polynomial-time verifier
`F.encodeSchnorrVerify`. -/
noncomputable def schnorrProbImpersonationExperiment (A : MaliciousProver (ℕ × F.Desc))
    (n : ℕ) (d : F.Desc) : ProbComp Bool := do
  let (pk, _) ← F.schnorrSigKeyGen n d
  F.schnorrProbAcceptExperiment A n d pk

/-- `schnorrProbImpersonationExperiment A` is uniform strict PPT in `(n, d)` whenever `A` is. -/
theorem isPPTOn_schnorrProbImpersonationExperiment {A : MaliciousProver (ℕ × F.Desc)}
    (hA : A.IsPPT (encProd encUnary F.encDesc)) :
    IsPPTOn (encProd encUnary F.encDesc) encBool
      (fun p : ℕ × F.Desc => F.schnorrProbImpersonationExperiment A p.1 p.2) := by
  have _ := F.isPPTOn_schnorrSigKeyGen
  have _ := F.isPPTOn_schnorrProbAcceptExperiment hA
  realize_ppt [schnorrProbImpersonationExperiment]

/-- Fair-coin random-key direct-impersonation game for Schnorr's protocol at security parameter
`n`: draw group parameters `d ← setup n` and run `F.schnorrProbImpersonationExperiment A n d`.
This is a key-only direct-attack impersonation experiment (not a proof-of-knowledge extraction
statement and without eavesdropping transcripts), using fair-coin `schnorrSigKeyGen` /
`familySampleExp` sampling and the certified polynomial-time verifier `F.encodeSchnorrVerify`. -/
noncomputable def schnorrProbImpersonationGame (setup : ℕ → PMF F.Desc)
    (A : MaliciousProver (ℕ × F.Desc)) (n : ℕ) : Game := do
  let d ← setup n
  ProbComp.eval (F.schnorrProbImpersonationExperiment A n d)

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

/-- **Quantitative fair-coin random-key direct-impersonation reduction to `discreteLogGame`.**
Across any setup distribution `setup`, a word-level prover's success probability in
`F.schnorrProbImpersonationGame setup A n` (using `schnorrSigKeyGen`, `familySampleExp`, and
`encodeSchnorrVerify`) is at most `(∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal + 2 / 2 ^ n +
√ε'`, where `ε'` is the discrete-logarithm success probability of `F.schnorrPoKToDLogSolver A`. -/
theorem succProbability_schnorrProbImpersonationGame_le (setup : ℕ → PMF F.Desc)
    (A : MaliciousProver (ℕ × F.Desc)) (n : ℕ) :
    (Game.succProbability (F.schnorrProbImpersonationGame setup A n) : ℝ) ≤
      (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal + 2 / 2 ^ n +
        √(Game.succProbability (F.discreteLogGame setup (F.schnorrPoKToDLogSolver A) n)) := by
  let g (d : F.Desc) : Game := (PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
    ProbComp.eval (F.schnorrProbAcceptExperiment A n d (F.encode d (α • F.generator d)))
  let dl (d : F.Desc) : Game := (PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
    (ProbComp.eval (F.schnorrPoKToDLogSolver A n (d, F.encode d (α • F.generator d)))).bind
      fun guess => PMF.pure (decide ((ofBits guess : ZMod (F.order d)) = α))
  have hadv : Game.advantage (F.schnorrProbImpersonationGame setup A n) ((setup n).bind g) ≤
      1 / 2 ^ n := by
    simp only [schnorrProbImpersonationGame, schnorrProbImpersonationExperiment, g, pmf_norm]
    peel_binds d
    exact F.advantage_bind_schnorrSigKeyGen_le n d fun pk _ =>
      ProbComp.eval (F.schnorrProbAcceptExperiment A n d pk)
  have hpoint (d : F.Desc) :
      (g d true).toReal ≤ 1 / F.order d + 1 / 2 ^ n + √(dl d true).toReal := by
    have h := F.le_add_sqrt_bind_schnorrExtractionGame A n d
      ((PMF.uniformOfFintype (ZMod (F.order d))).map (· • F.generator d))
    simp only [PMF.bind_map, Function.comp_def, Game.coe_succProbability] at h
    have hdl_le := Game.succProbability_bind_mono_on_support
      (PMF.uniformOfFintype (ZMod (F.order d))) fun α _ =>
        F.schnorrExtractionGame_le_dlog A n d α
    have hsqrt := Real.sqrt_le_sqrt
      (by simpa only [Game.coe_succProbability] using NNReal.coe_le_coe.mpr hdl_le)
    linarith
  have hsum {f : F.Desc → ℝ} (h0 : ∀ d, 0 ≤ f d) (h1 : ∀ d, f d ≤ 1) :
      Summable fun d => ((setup n) d).toReal * f d :=
    (Probability.PMF.summable_toReal (setup n)).of_nonneg_of_le
      (fun d => mul_nonneg ENNReal.toReal_nonneg (h0 d))
      (fun d => mul_le_of_le_one_right ENNReal.toReal_nonneg (h1 d))
  have hinv_s := hsum (f := fun d => (1 / F.order d : ℝ)) (fun _ => by positivity)
    fun d => div_le_one_of_le₀ (by exact_mod_cast (F.prime_order d).one_le) (by positivity)
  have h2_s := hsum (f := fun _ => (1 / 2 ^ n : ℝ)) (fun _ => by positivity)
    fun _ => div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)
  have hsq_s := hsum (f := fun d => √(dl d true).toReal) (fun _ => Real.sqrt_nonneg _)
    fun d => Real.sqrt_le_one.mpr (Probability.PMF.toReal_apply_le_one _ _)
  have hjensen := Probability.PMF.tsum_mul_sqrt_le_sqrt_tsum (setup n) 1
    (fun _ => ENNReal.toReal_nonneg) fun d => Probability.PMF.toReal_apply_le_one (dl d) true
  have hinv_eq : ((∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal : ℝ) =
      ∑' d, ((setup n) d).toReal * (1 / F.order d) := by
    change (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toReal = _
    rw [ENNReal.tsum_toReal_eq fun d => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
      (ENNReal.inv_ne_top.mpr (by exact_mod_cast (F.prime_order d).ne_zero))]
    exact tsum_congr fun d => by simp [ENNReal.toReal_mul, ENNReal.toReal_inv, one_div]
  have hswap := Game.coe_succProbability_le_add_of_advantage_le (NNReal.coe_le_coe.mpr hadv)
  simp only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_pow, NNReal.coe_ofNat,
    Game.coe_succProbability] at hswap
  have htsum := Summable.tsum_le_tsum (fun d => by
      have := mul_le_mul_of_nonneg_left (hpoint d) (ENNReal.toReal_nonneg (a := setup n d))
      linarith) (hsum (fun _ => ENNReal.toReal_nonneg)
        fun d => Probability.PMF.toReal_apply_le_one (g d) true)
    ((hinv_s.add h2_s).add hsq_s)
  rw [(hinv_s.add h2_s).tsum_add hsq_s, hinv_s.tsum_add h2_s, tsum_mul_right,
    Probability.PMF.tsum_toReal, one_mul, ← Probability.PMF.bind_apply_toReal_tsum] at htsum
  change ((F.schnorrProbImpersonationGame setup A n) true).toReal ≤
    ((∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal : ℝ) + 2 / 2 ^ n +
      √(((setup n).bind dl) true).toReal
  rw [hinv_eq, Probability.PMF.bind_apply_toReal_tsum]
  have h2 : (1 / 2 ^ n + 1 / 2 ^ n : ℝ) = 2 / 2 ^ n := by ring
  linarith

/-- **Random-key direct-impersonation security of fair-coin Schnorr under `DiscreteLog`.** Every
uniform strict PPT word-level prover `A` (with no auxiliary input) succeeds in
`F.schnorrProbImpersonationGame setup A n` (sampling keys via `schnorrSigKeyGen`, challenges via
`familySampleExp`, and verifying via `encodeSchnorrVerify`) with negligible probability under
`F.DiscreteLog setup`, with no separate group-order lower-bound hypothesis. This states key-only
direct-attack unforgeability rather than per-statement proof-of-knowledge extraction (see
`sq_sub_mul_le_schnorrExtractionGame` and `le_add_sqrt_schnorrExtractionGame`). -/
theorem DiscreteLog.negligible_schnorrProbImpersonationGame {F : PrimeOrderGroupFamily}
    {setup : ℕ → PMF F.Desc} (hDL : F.DiscreteLog setup)
    {A : MaliciousProver (ℕ × F.Desc)} (hA : A.IsPPT (encProd encUnary F.encDesc)) :
    Negligible fun n => Game.succProbability (F.schnorrProbImpersonationGame setup A n) := by
  have hinv : Negligible fun n => (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal := by
    have hzero : IsPPTOn (encProd encUnary (encProd F.encDesc encBits)) encBits
        (fun _ : ℕ × F.Desc × List Bool => (pure [] : ProbComp (List Bool))) :=
      (ComputableInPolyTime.const ([] : List Bool)).isPPTOn
    refine (hDL (fun _ _ => pure []) hzero).congr fun n => ?_
    rw [Game.succProbability, discreteLogGame, PMF.monad_bind_eq_bind, PMF.bind_apply]
    congr 1
    refine tsum_congr fun d => congrArg (setup n d * ·) ?_
    simp only [ProbComp.eval_pure, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.pure_bind,
      show (ofBits [] : ZMod (F.order d)) = 0 from Nat.cast_zero, PMF.bind_apply]
    rw [tsum_eq_single (0 : ZMod (F.order d)) fun α hα => by simp [Ne.symm hα]]
    simp [PMF.uniformOfFintype_apply, ZMod.card]
  have hdl := hDL _ (F.isPPTOn_schnorrPoKToDLogSolver hA)
  negligible using fun n => F.succProbability_schnorrProbImpersonationGame_le setup A n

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
