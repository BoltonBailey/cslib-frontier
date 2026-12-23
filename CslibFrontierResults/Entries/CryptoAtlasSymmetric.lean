/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Computational.CollisionResistant.GenericAttacks
import CslibFrontier.Crypto.Computational.Encryption.MACThenEncrypt
import CslibFrontier.Crypto.Computational.EvenMansour
import CslibFrontier.Crypto.Computational.GGM.Security
import CslibFrontier.Crypto.Computational.OneWay.Amplification
import CslibFrontier.Crypto.Computational.OneWay.NP
import CslibFrontier.Crypto.Computational.TargetCollisionResistant
import CslibFrontier.Crypto.Computational.WeakPRF
import CslibFrontier.Crypto.Primitives.ChameleonHash.ProbComp
import CslibFrontier.Crypto.Primitives.PRP.StrongSwitching
import CslibFrontier.Crypto.Protocols.Cipher.EvenMansour
import CslibFrontier.Crypto.Protocols.MAC.CarterWegman

/-!
# Collected results: Symmetric cryptography atlas

Result registry entries covering symmetric authenticated encryption, pseudorandom functions and
permutations, Even–Mansour constructions, hash collision resistance and target collision
resistance (UOWHF), chameleon hashes, Carter–Wegman issued-counter MACs, and one-way function
foundations.
-/

register_result "mac-then-encrypt-cca-counterexample" where
  title := "MAC-then-Encrypt preserves IND-CPA but generically fails ciphertext integrity and \
    IND-CCA"
  topic := "cryptography"
  sources := [
    { paper := BonehShoup2023,
      theorem := "Section 9.4.2 (generic MtE failure) and Exercise 9.15(a) (CPA half)",
      locator := "v0.6, Section 9.4.2, printed pp. 369–371 (PDF pp. 385–387); \
        Section 9.13, Exercise 9.15(a), printed p. 395 (PDF p. 411)" }
  ]
  theorems := [
    Cslib.Crypto.indcpa_macThenEncrypt,
    Cslib.Crypto.eval_ciOneTimeGame_macThenEncrypt_extendCipher,
    Cslib.Crypto.not_ciphertextIntegrity_macThenEncrypt_extendCipher,
    Cslib.Crypto.advantage_ccaOneTimeGame_macThenEncrypt_extendCipher_eq_one,
    Cslib.Crypto.not_indcca_macThenEncrypt_extendCipher,
    Cslib.Crypto.macThenEncrypt_extendCipher_counterexample,
    Cslib.Crypto.PseudorandomFunction.prfMacThenEncryptExtend_counterexample
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author agent audit at commit ae3f2055fa on 2026-12-23 by \
    Gemini (separate-context audit, reviewer-gemini-pr21495, @SamuelSchlesinger; 0 human \
    reviews, not human review; 6-point check on \
    https://github.com/cslib-community/cslib-frontier/pull/21495) against BonehShoup2023 \
    (https://toc.cryptobook.us/book.pdf, v0.6, 1130 pp., SHA-256 \
    67bc4507f7558c99f0ecc331651da224f0a73b2453fdd8ff5e67c8d4e56cc7dd: Section 9.4.2 printed \
    pp. 369–371 / PDF pp. 385–387 and Section 9.13 Exercise 9.15(a) printed p. 395 / PDF \
    p. 411). Checked indcpa_macThenEncrypt and the redundant-bit extendCipher CI/IND-CCA \
    counterexample theorems; scope discloses the extendCipher witness."
  scope := "Given a SymmetricCipher E, a MACScheme M with M.msgLen n = n, and a strictly monotone \
    polytime length schedule ptLen matching encoded (msg, tag) pairs, macThenEncrypt preserves \
    INDCPA (indcpa_macThenEncrypt, covering the CPA half of Boneh–Shoup Exercise 9.15(a); its \
    plaintext-integrity half is registered separately as mac-then-encrypt-plaintext-integrity). \
    Rather than Section 9.4.2's SSL 3.0 CBC padding-oracle (POODLE) attack, generic CI/CCA failure \
    is proved by extending any IND-CPA cipher via extendCipher (appending an ignored trailing \
    false bit), yielding a 1-query uniform oracle-PPT CI adversary succeeding with probability 1 \
    (eval_ciOneTimeGame_macThenEncrypt_extendCipher) and a 2-query uniform oracle-PPT CCA \
    adversary achieving advantage 1 for n ≥ 1 \
    (advantage_ccaOneTimeGame_macThenEncrypt_extendCipher_eq_one). The combined theorems \
    macThenEncrypt_extendCipher_counterexample and prfMacThenEncryptExtend_counterexample \
    jointly establish E.extendCipher.INDCPA, M.SUFCMA, composed INDCPA, \
    ¬ OneTimeCiphertextIntegrity, ¬ CiphertextIntegrity, ¬ OneTimeINDCCA, and ¬ INDCCA (with \
    joint non-vacuity from any PseudorandomFunction). See also Katz–Lindell 3rd ed., \
    Section 5.3.1, p. 154 (paywalled, TOC-verified only)."

register_result "ggm-prf-from-prg" where
  title := "Goldreich–Goldwasser–Micali adaptive PRF construction from a pseudorandom generator"
  topic := "cryptography"
  sources := [
    { paper := BonehShoup2023,
      theorem := "Theorem 4.10",
      locator := "v0.6, Section 4.6, printed pp. 147–151 (PDF pp. 163–167)" }
  ]
  theorems := [
    Cslib.Crypto.GGM.pseudorandomFunction_of_indistinguishable,
    Cslib.Crypto.PseudorandomGenerator.ggm,
    Cslib.Crypto.PseudorandomGenerator.exists_pseudorandomFunction
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author agent audit at commit ae3f2055fa on 2026-12-23 by \
    Gemini (separate-context audit, reviewer-gemini-pr21495, @SamuelSchlesinger; 0 human \
    reviews, not human review; 6-point check on \
    https://github.com/cslib-community/cslib-frontier/pull/21495) against BonehShoup2023 \
    (https://toc.cryptobook.us/book.pdf, v0.6, 1130 pp., SHA-256 \
    67bc4507f7558c99f0ecc331651da224f0a73b2453fdd8ff5e67c8d4e56cc7dd: Section 4.6 Theorem \
    4.10, printed pp. 147–151 / PDF pp. 163–167). Checked all three GGM PRF theorems for \
    length-doubling n → 2n tree evaluation against adaptive oracle-PPT distinguishers."
  scope := "Asymptotic specialization of Boneh–Shoup Theorem 4.10 to S = {0,1}^n and input length \
    ℓ = n (originally due to Goldreich–Goldwasser–Micali, JACM 1986, Theorem 3, paywalled/\
    uninspected): for any efficiently computable length-doubling generator (or any uniform \
    PseudorandomGenerator with output length ≥ 2n, truncating surplus bits to two n-bit labels), \
    the GGM binary tree evaluator GGM.eval is a length-preserving PseudorandomFunction (n-bit \
    keys, inputs, and outputs) against adaptive uniform strict oracle-PPT distinguishers. \
    PseudorandomGenerator.exists_pseudorandomFunction removes the doubling assumption via \
    sequential polynomial-stretch PRG iteration (matching Boneh–Shoup v0.6 Section 4.6, printed \
    p. 147 footnote 2)."

register_result "weak-prf-separation" where
  title := "Weak PRFs from adaptive PRFs and zero-patching separation"
  topic := "cryptography"
  original := true
  sources := [
    { paper := BonehShoup2023,
      theorem := "Definition 4.3 (weakly secure PRF; background)",
      locator := "v0.6, Section 4.4.1, printed p. 133 (PDF p. 149)" }
  ]
  theorems := [
    Cslib.Crypto.PseudorandomFunction.weakPseudorandomFunction,
    Cslib.Crypto.WeakPseudorandomFunction.zeroPatch,
    Cslib.Crypto.PseudorandomFunction.exists_weak_not_pseudorandom
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author agent audit at commit ae3f2055fa on 2026-12-23 by \
    Gemini (separate-context audit, reviewer-gemini-pr21495, @SamuelSchlesinger; 0 human \
    reviews, not human review; audit record on \
    https://github.com/cslib-community/cslib-frontier/pull/21495). Reclassified as \
    library-original (original := true, keeping the registry slug stable and keeping \
    BonehShoup2023 Definition 4.3 as background) because WeakPRF.lean proves the separation \
    via zeroPatch rather than Exercise 4.2's F₅((k₁, k₂), (x₁, x₂)) := F(k₁, x₁) ⊕ F(k₂, x₂) \
    (matching results/boneh-shoup-2023.md, which marks Exercise 4.2 Not located and Exercise \
    4.1 Not reusable). Verified BonehShoup2023 (https://toc.cryptobook.us/book.pdf, v0.6, \
    1130 pp., SHA-256 67bc4507f7558c99f0ecc331651da224f0a73b2453fdd8ff5e67c8d4e56cc7dd: \
    Section 4.4.1 Definition 4.3 printed p. 133 / PDF p. 149; Section 4.10 Exercises 4.1(e) \
    and 4.2(a) printed p. 167 / PDF p. 183) and checked all three registered theorems."
  scope := "Library-original weak-PRF separation via zeroPatch (without a claim of novelty; \
    background: Boneh–Shoup v0.6 Section 4.4.1 Definition 4.3, printed p. 133 / PDF p. 149). \
    Uniform WeakPseudorandomFunction over K = X = Y = {0,1}^n against uniform strict \
    oracle-PPT distinguishers: each weakSample oracle call draws a fresh uniform n-bit input \
    and pairs it with the keyed family's evaluation (real game) or a uniform random function's \
    evaluation (ideal game). Every uniform PseudorandomFunction is a WeakPseudorandomFunction \
    (weakPseudorandomFunction), and patching a family on the all-zero input (zeroPatch) \
    preserves WeakPseudorandomFunction (with concrete weak-game loss Q / 2 ^ n in companion \
    lemma advantage_weakPrfRealGame_zeroPatch_le) while refuting adaptive PseudorandomFunction. \
    Thus exists_weak_not_pseudorandom proves the existential weak-vs.-adaptive PRF separation \
    via zeroPatch rather than formalizing Boneh–Shoup Exercises 4.1(e) and 4.2(a) (printed \
    p. 167 / PDF p. 183, which use F₅((k₁, k₂), (x₁, x₂)) := F(k₁, x₁) ⊕ F(k₂, x₂); see also \
    Katz–Lindell 3rd ed. Exercise 3.28, paywalled/uninspected). The companion \
    exists_weak_not_eufCma_prfMAC separation is deferred pending firsthand inspection of \
    Katz–Lindell 3rd ed. Exercise 4.9."

register_result "even-mansour-word-prp-security" where
  title := "Word-level two-key and single-key Even–Mansour ideal-permutation PRP security"
  topic := "cryptography"
  sources := [
    { paper := BonehShoup2023,
      theorem := "Theorem 4.14 (single-permutation Even–Mansour case)",
      locator := "v0.6, Section 4.7, printed p. 159 (PDF p. 175)" }
  ]
  theorems := [
    Cslib.Crypto.advantage_evenMansourWordRealGame_evenMansourWordIdealGame_le,
    Cslib.Crypto.advantage_singleKeyEvenMansourWordRealGame_evenMansourWordIdealGame_le,
    Cslib.Crypto.indistinguishable_evenMansourWordRealGame_evenMansourWordIdealGame,
    Cslib.Crypto.indistinguishable_singleKeyEvenMansourWordRealGame_evenMansourWordIdealGame
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author agent audit at commit ae3f2055fa on 2026-12-23 by \
    Gemini (separate-context audit, reviewer-gemini-pr21495, @SamuelSchlesinger; 0 human \
    reviews, not human review; 6-point check on \
    https://github.com/cslib-community/cslib-frontier/pull/21495) against BonehShoup2023 \
    (https://toc.cryptobook.us/book.pdf, v0.6, 1130 pp., SHA-256 \
    67bc4507f7558c99f0ecc331651da224f0a73b2453fdd8ff5e67c8d4e56cc7dd: Section 4.7.3 \
    eqs. (4.35)–(4.36) printed p. 158 / PDF p. 174 and Section 4.7.4 Theorem 4.14 printed \
    p. 159 / PDF p. 175). Checked all four two-key and single-key Even–Mansour \
    ideal-permutation PRP bounds."
  scope := "Word-level two-key E_{k1,k2}(x) = P(x ⊕ k1) ⊕ k2 (Even–Mansour 1997) and single-key \
    E_k(x) = P(x ⊕ k) ⊕ k (Dunkelman–Keller–Shamir 2012) block ciphers over n-bit strings in the \
    bidirectional ideal-permutation model, answering malformed queries of length ≠ n with []. \
    Proves the concrete bound 2 * Q_e * Q_π / 2 ^ n in cipher-query budget Q_e and \
    primitive-query budget Q_π, and asymptotic indistinguishability against IsOraclePPT encBool \
    distinguishers. Security is purely information-theoretic (IsOraclePPT is used only for its \
    polynomial query bound); covers the single-permutation |K| = 1, X' = X Even–Mansour case of \
    Boneh–Shoup Theorem 4.14 rather than the general keyed-cipher EX construction over X' ⊆ X."

register_result "even-mansour-whitening-key-necessity" where
  title := "Two-query ideal-permutation key recovery for single-whitened Even–Mansour over finite \
    groups"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.EvenMansour.isCallBounded_preWhitenKeyRecoveryAttack,
    Cslib.Crypto.EvenMansour.isCallBounded_postWhitenKeyRecoveryAttack,
    Cslib.Crypto.EvenMansour.preWhitenKeyRecoveryRealGame_eq_pure_true,
    Cslib.Crypto.EvenMansour.postWhitenKeyRecoveryRealGame_eq_pure_true,
    Cslib.Crypto.EvenMansour.advantage_preWhitenKeyRecoveryGame_eq,
    Cslib.Crypto.EvenMansour.advantage_postWhitenKeyRecoveryGame_eq
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author agent audit at commit ae3f2055fa on 2026-12-23 by \
    Gemini (separate-context audit, reviewer-gemini-pr21495, @SamuelSchlesinger; 0 human \
    reviews, not human review; audit record on \
    https://github.com/cslib-community/cslib-frontier/pull/21495) of library-original \
    (original := true; no external source locators claimed) 2-query key-recovery attacks on \
    single-whitened Even–Mansour over finite groups in \
    CslibFrontier.Crypto.Protocols.Cipher.EvenMansour; scope explicitly distinguishes key \
    recovery from Exercise 4.20 distinguishing insecurity."
  scope := "Library-original ideal-permutation key-recovery game analysis over any finite additive \
    group G ([AddGroup G] [Fintype G] [DecidableEq G], not necessarily abelian, hence \
    [Nonempty G]; motivated by Boneh–Shoup v0.6 Section 4.7.3 and Exercise 4.20, printed p. 173 / \
    PDF p. 189, cf. Attack Game 4.4): omitting post-whitening (preWhitenEquiv) or pre-whitening \
    (postWhitenEquiv) lets explicit 2-query deterministic adversaries (IsCallBounded _ 1 1: \
    1 forward cipher query + 1 ideal-permutation query, inverse π⁻¹ for pre-whitening and \
    forward π for post-whitening) recover the secret key with probability 1 \
    (preWhitenKeyRecoveryRealGame_eq_pure_true, postWhitenKeyRecoveryRealGame_eq_pure_true) and \
    achieve exact key-recovery advantage 1 - |G|⁻¹ against an independent ideal permutation and \
    uniform target key (degenerating to 0 at |G| = 1). Explicitly does not formalize block-cipher \
    distinguishing insecurity against evenMansourIdealGame (Boneh–Shoup Attack Game 4.1, which \
    Exercise 4.20 asks for)."

register_result "collision-resistant-implies-tcr" where
  title := "Collision resistance implies target collision resistance (UOWHF)"
  topic := "cryptography"
  sources := [
    { paper := BonehShoup2023,
      theorem := "Attack Game 8.5, Definition 8.7, and CR ⇒ TCR",
      locator := "v0.6, Section 8.11.2, printed pp. 337–338 (PDF pp. 353–354)" }
  ]
  theorems := [
    Cslib.Crypto.CollisionResistantOn.targetCollisionResistantOn
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author agent audit at commit ae3f2055fa on 2026-12-23 by \
    Gemini (separate-context audit, reviewer-gemini-pr21495, @SamuelSchlesinger; 0 human \
    reviews, not human review; 6-point check on \
    https://github.com/cslib-community/cslib-frontier/pull/21495) against BonehShoup2023 \
    (https://toc.cryptobook.us/book.pdf, v0.6, 1130 pp., SHA-256 \
    67bc4507f7558c99f0ecc331651da224f0a73b2453fdd8ff5e67c8d4e56cc7dd: Section 8.11.2 Attack \
    Game 8.5, Definition 8.7, and CR ⇒ TCR, printed pp. 337–338 / PDF pp. 353–354). Checked \
    CollisionResistantOn.targetCollisionResistantOn and reduction tcrToCollisionFinder."
  scope := "Two-stage uniform strict-PPT TargetCollisionResistantOn (UOWHF; matching Boneh–Shoup \
    v0.6 Section 8.11.2 Attack Game 8.5 and Definition 8.7, printed pp. 337–338 / PDF \
    pp. 353–354): CollisionResistantOn.targetCollisionResistantOn proves the zero-loss \
    implication CollisionResistantOn H valid → TargetCollisionResistantOn id \
    (fun _ k msg => H k msg) valid (CR ⇒ TCR, printed p. 338 / PDF p. 354) via the certified \
    strict-PPT reduction tcrToCollisionFinder (preserving exact game PMF via PMF.bind_comm). \
    The level-keyed binary-tree domain extension uowhfTreeHash in the same module \
    (succProbability_targetCollisionGame_uowhfTreeHash_le and \
    KeyedCompressionFamily.targetCollisionResistant_treeHash) is deferred pending firsthand \
    verification of an open-access primary source."

register_result "collision-resistant-generic-ppt-attacks" where
  title := "Certified PPT brute-force and birthday collision finders refute short-digest CRHFs"
  topic := "cryptography"
  sources := [
    { paper := BonehShoup2023,
      theorem := "Lemma 8.2",
      locator := "v0.6, Section 8.3, printed pp. 293–295 (PDF pp. 309–311)" }
  ]
  theorems := [
    Cslib.Crypto.succProbability_bruteForceCollisionFinder,
    Cslib.Crypto.half_le_succProbability_birthdayCollisionFinder,
    Cslib.Crypto.not_collisionResistantOn_of_birthday,
    Cslib.Crypto.not_collisionResistantOn_of_bruteForce,
    Cslib.Crypto.not_collisionResistant_of_two_pow_polyTime
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author agent audit at commit ae3f2055fa on 2026-12-23 by \
    Gemini (separate-context audit, reviewer-gemini-pr21495, @SamuelSchlesinger; 0 human \
    reviews, not human review; 6-point check on \
    https://github.com/cslib-community/cslib-frontier/pull/21495) against BonehShoup2023 \
    (https://toc.cryptobook.us/book.pdf, v0.6, 1130 pp., SHA-256 \
    67bc4507f7558c99f0ecc331651da224f0a73b2453fdd8ff5e67c8d4e56cc7dd: Section 8.3 Lemma 8.2, \
    printed pp. 293–295 / PDF pp. 309–311). Checked all five brute-force and birthday \
    collision-finder theorems."
  scope := "Word-level certified strict-PPT CollisionFinder implementations (complementing the \
    oracle-query entry birthday-collision-finder) for brute force (success probability 1 on a \
    list of > 2 ^ ℓ(n) distinct valid messages) and the birthday attack (success probability \
    ≥ 1/2 with ⌈2√N⌉ + 1 uniform samples when 100 N ≤ 2 ^ msgLen(n), N = 2 ^ ℓ(n)). \
    not_collisionResistant_of_two_pow_polyTime refutes unrestricted CollisionResistant H for \
    polytime H with ℓ(k.length)-bit digests whenever 2 ^ ℓ(n) is unary polytime; \
    not_collisionResistantOn_of_bruteForce and not_collisionResistantOn_of_birthday additionally \
    require polytime msgs (> 2 ^ ℓ(n) distinct valid messages) or polytime msgLen with \
    100 * 2 ^ ℓ(n) ≤ 2 ^ msgLen(n) and all msgLen(n)-bit messages valid. Both refutations \
    require 2 ^ ℓ(n) polynomial in n (constant/logarithmic digest lengths), and nothing compares \
    √N against N + 1 in machine time."

section
open Cslib.Crypto.PrimeOrderGroupFamily

register_result "chameleon-hash-fair-coin-collision-resistance" where
  title := "Discrete-log chameleon hash fair-coin trapdoor indistinguishability and collision \
    resistance"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    advantage_dlWordTrapdoorGameProb_le,
    dlWordTrapdoorIndistinguishable_prob,
    succProbability_collisionGameFor_dlChameleonWordHash_le_discreteLogGame,
    DiscreteLog.collisionResistantForOn_dlChameleonWordHash
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author agent audit at commit ae3f2055fa on 2026-12-23 by \
    Gemini (separate-context audit, reviewer-gemini-pr21495, @SamuelSchlesinger; 0 human \
    reviews, not human review; audit record on \
    https://github.com/cslib-community/cslib-frontier/pull/21495) of library-original \
    (original := true; no external source locators claimed) fair-coin discrete-log chameleon \
    hash trapdoor indistinguishability and collision-resistance reduction theorems in \
    CslibFrontier.Crypto.Primitives.ChameleonHash.ProbComp."
  scope := "Library-original fair-coin ProbComp word-level discrete-log chameleon hash analysis \
    over any PrimeOrderGroupFamily F and arbitrary setup : ℕ → PMF F.Desc (motivated by \
    Krawczyk–Rabin NDSS 2000 and Pedersen's algebraic representation). Fair-coin nonzero-key and \
    randomness sampling yields unconditional trapdoor-forging indistinguishability within \
    concrete advantage 2 / 2 ^ n (advantage_dlWordTrapdoorGameProb_le) for any arbitrary \
    (possibly computationally unbounded) Admissible class (dlWordTrapdoorIndistinguishable_prob), \
    and a certified uniform strict-PPT discrete-log reduction on canonical framed-pair inputs \
    validDLChameleonInput with concrete bound 2 * Pr[discreteLogGame] + 1 / 2 ^ n \
    (succProbability_collisionGameFor_dlChameleonWordHash_le_discreteLogGame), establishing \
    CollisionResistantForOn under F.DiscreteLog setup."

end

register_result "carter-wegman-issued-counter-delta-uhf-mac" where
  title := "Unconditional multi-query issued-counter Carter–Wegman MACs from Δ-universal hashing"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.Protocols.CarterWegman.counterSlotGame_le,
    Cslib.Crypto.Protocols.CarterWegman.counterGame_le,
    Cslib.Crypto.Protocols.CarterWegman.counterStrongGame_le
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author agent audit at commit ae3f2055fa on 2026-12-23 by \
    Gemini (separate-context audit, reviewer-gemini-pr21495, @SamuelSchlesinger; 0 human \
    reviews, not human review; audit record on \
    https://github.com/cslib-community/cslib-frontier/pull/21495) of library-original \
    (original := true; no external source locators claimed) unconditional multi-query \
    issued-counter Carter–Wegman MAC bounds (counterSlotGame_le, counterGame_le, \
    counterStrongGame_le) from Δ-universal hashing in \
    CslibFrontier.Crypto.Protocols.MAC.CarterWegman."
  scope := "Library-original information-theoretic multi-query issued-counter unforgeability \
    bounds (≤ ε with zero query degradation) for Carter–Wegman MACs built from any \
    IsDeltaUniversalHash seed hash ε into a finite additive group Y masked by fresh uniform \
    per-counter pads (motivated by Wegman–Carter 1981 and Boneh–Shoup v0.6 Section 7.4). Both \
    counterGame and counterStrongGame reject all unissued counter indices \
    (pads[idx]? = none → false), eliminating zero-query / unused-slot guessing and yielding the \
    ≤ ε bound without a 1 / |Y| floor. (One-time bounds specialize Boneh–Shoup Theorem 7.12, \
    registered separately as one-time-mac-from-pairwise-unpredictable-hash.)"

register_result "strong-prp-bidirectional-forgetful-switching" where
  title := "Bidirectional strong-PRP switching against the forgetful sampler and 2-query tightness"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.PRP.advantage_strongIdealExperiment_forgetful_le,
    Cslib.Crypto.PRP.eval_strongIdealExperiment_eq_forgetful_of_subsingleton,
    Cslib.Crypto.PRP.advantage_strongAdaptiveInverseHitTest
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author agent audit at commit ae3f2055fa on 2026-12-23 by \
    Gemini (separate-context audit, reviewer-gemini-pr21495, @SamuelSchlesinger; 0 human \
    reviews, not human review; audit record on \
    https://github.com/cslib-community/cslib-frontier/pull/21495) of library-original \
    (original := true; no external source locators claimed) bidirectional strong-PRP switching \
    bound and 2-query tightness witness in CslibFrontier.Crypto.Primitives.PRP.StrongSwitching."
  scope := "Library-original information-theoretic bidirectional switching bound (analogous to \
    Boneh–Shoup v0.6 Theorem 4.6, printed p. 135 / PDF p. 151, registered as prp-prf-switching, \
    comparing against the lazy forgetfulAnswer sampler rather than a random function): any \
    Q-query bidirectional PRP.StrongAdversary D over finite [Nonempty D] distinguishes a uniform \
    random permutation from forgetfulAnswer with advantage at most Q.choose 2 / |D|. Exact \
    distribution equality holds under [Subsingleton D] and [Nonempty D] \
    (eval_strongIdealExperiment_eq_forgetful_of_subsingleton), and given x₀ : D and a \
    fixed-point-free step : D → D (∀ y, step y ≠ y, implying |D| ≥ 2), the computable 2-query \
    adaptive distinguisher strongAdaptiveInverseHitTest attains exact advantage |D|⁻¹."

register_result "yao-weak-to-strong-owf-amplification" where
  title := "Yao's hardness amplification from weak to strong one-way functions"
  topic := "cryptography"
  sources := [
    { paper := LiuPass2020,
      theorem := "Theorem 2.3",
      locator := "arXiv:2009.11514v1, Section 2.1, printed p. 8 (PDF p. 9)" }
  ]
  theorems := [
    Cslib.Crypto.WeakOneWay.exists_oneWay,
    Cslib.Crypto.exists_oneWay_of_exists_weakOneWay,
    Cslib.Crypto.exists_oneWay_iff_exists_weakOneWay
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author agent audit at commit ae3f2055fa on 2026-12-23 by \
    Gemini (separate-context audit, reviewer-gemini-pr21495, @SamuelSchlesinger; 0 human \
    reviews, not human review; 6-point check on \
    https://github.com/cslib-community/cslib-frontier/pull/21495) against LiuPass2020 \
    (https://arxiv.org/pdf/2009.11514v1.pdf, 24 pp., SHA-256 \
    22fd253c7f5720739d07771b4c9a6c9639a29350abdab7192a57ee0fd3039919: Section 2.1 Definitions \
    2.1–2.2 printed p. 7 / PDF p. 8 and Theorem 2.3 printed p. 8 / PDF p. 9). Checked all three \
    amplification theorems and opened WeakOneWay and OneWay definitions."
  scope := "Equivalence between the existence of a uniform WeakOneWay function and a uniform \
    strong OneWay function (both against uniform strict-PPT inverters, matching Liu–Pass \
    arXiv:2009.11514v1 Definitions 2.1–2.2, p. 7, and Theorem 2.3, p. 8; originally due to Yao, \
    FOCS 1982; see also Goldreich 2001 Vol. 1 Section 2.3 Theorem 2.3.2, paywalled/uninspected). \
    Proved by output-length normalization followed by parallel direct product on \
    k(n) = 2 q(n+1)(n+1) blocks, schedule reindexing (OneWayReindex.reindex pairing n in unary \
    into wrappedImage), and a certified uniform strict-PPT planted-slot repeated-trial inverter."

register_result "owf-implies-p-ne-np" where
  title := "Existence of one-way functions separates P from NP"
  topic := "cryptography"
  sources := [
    { paper := AroraBarak07,
      theorem := "Chapter 10, Exercise 1 (one-way function half)",
      locator := "Web draft (2007-01-08), Section 10.1 and Chapter 10 Exercises, \
        printed pp. 189–190, 204 (PDF pp. 205–206, 220)" }
  ]
  theorems := [
    Cslib.Crypto.OneWay.preimagePrefix_notMem_P,
    Cslib.Crypto.OneWay.P_ne_NP,
    Cslib.Crypto.OneWay.SAT_notMem_P
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author agent audit at commit ae3f2055fa on 2026-12-23 by \
    Gemini (separate-context audit, reviewer-gemini-pr21495, @SamuelSchlesinger; 0 human \
    reviews, not human review; 6-point check on \
    https://github.com/cslib-community/cslib-frontier/pull/21495) against AroraBarak07 \
    (https://theory.cs.princeton.edu/complexity/book.pdf, Web draft 2007-01-08, 489 pp., \
    SHA-256 da0881782a35bde6a0779a2eb1a8d480f39fbddf70bbb92824d1dc5550a033b2: Section 10.1 \
    printed pp. 189–190 / PDF pp. 205–206 and Chapter 10 Exercise 1 printed p. 204 / PDF \
    p. 220). Checked preimagePrefix_notMem_P, P_ne_NP, and SAT_notMem_P."
  scope := "Covers the one-way-function half of Arora–Barak Chapter 10, Exercise 1 (the \
    pseudorandom-generator half is not included here; see also Goldreich 2001 Vol. 1 Chapter 2 \
    and Katz–Lindell 3rd ed. Exercise 8.11, paywalled/uninspected). For any uniform strict-PPT \
    OneWay function f : List Bool → List Bool (evaluated on uniform n-bit inputs with explicit \
    unary 1^n to the inverter, relaxing Arora–Barak Definition 10.1's fixed output length m(n) \
    to arbitrary List Bool and weakening the inverter runtime bound from superpolynomial s(n) \
    to strict PPT, which strengthens OneWay → P ≠ NP), the preimage-prefix language \
    preimagePrefix f lies in NP (under encPreimagePrefix) but not in P, because bit-by-bit \
    prefix search yields a deterministic polynomial-time inverter contradicting OneWay. Hence \
    P ≠ NP (at encPreimagePrefix) and SAT ∉ P encCNF via Cook–Levin."
