/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.PerfectSecrecy.Affine
import CslibFrontier.Crypto.Protocols.PerfectSecrecy.Coincidence
import CslibFrontier.Crypto.Protocols.PerfectSecrecy.Hill
import CslibFrontier.Crypto.Primitives.PRG.LFSR
import CslibFrontier.Foundations.Algebra.Polynomial.LinearRecurringRegister
import CslibFrontier.Foundations.GroupTheory.Perm.Involution
import CslibFrontier.Probability.Collision

/-!
# Classical ciphers: the affine and Hill ciphers, the coincidences of the Vigenère, the LFSR, and
the Enigma's involutions
-/

register_result "affine-cipher-keys" where
  title := "Affine keys: x ↦ a x is a bijection of ℤₙ exactly when a is prime to n, so there are \
    n φ(n) keys"
  topic := "cryptography"
  sources := [
    { paper := StinsonPaterson2019,
      theorem := "Theorem 2.1 and the count of Affine Cipher keys that follows it",
      locator := "4th edition, §2.1.3, p. 23" },
    { paper := Sinkov1966,
      theorem := "The residues of a, 2a, …, na are all distinct exactly when a is prime to n",
      locator := "pp. 23–25" }
  ]
  theorems := [
    Cslib.Crypto.Protocols.PerfectSecrecy.bijective_mul_left_iff_coprime,
    Cslib.Crypto.Protocols.PerfectSecrecy.card_affineKeys]
  review := .agentReviewed
  reviewNote := "Agent source check (0 human reviews) by a separate-context Claude Opus 5.5 \
    agent started from the author's session, on 2026-12-23 UTC, against the 4th edition, §2.1.3, \
    p. 23 (agent review, not human review): PASS. \
    Sinkov source: agent source check (0 human reviews) by a separate-context Claude Opus 5.5 \
    agent started from the author's session, on 2026-12-23 UTC, against Sinkov, fifth printing, \
    pp. 23–25 (agent review, not human review): PASS with notes; its corrections were applied."
  scope := "On ZMod n with n > 0, multiplication by a is a bijection exactly when a is prime to \
    n, and the keys, pairs of a unit and any element, number n φ(n). The book states Theorem 2.1 \
    as unique solvability of ax ≡ b (mod m) for every b, which is the bijection. No adversary or \
    computational bound."

register_result "affine-involutory-keys" where
  title := "The involutory affine keys, and the 24 of them over ℤ₁₅"
  topic := "cryptography"
  sources := [
    { paper := StinsonPaterson2019, theorem := "Exercise 2.11(a) and (b)",
      locator := "4th edition, p. 52" }
  ]
  theorems := [
    Cslib.Crypto.Protocols.PerfectSecrecy.affine_involutive_iff,
    Cslib.Crypto.Protocols.PerfectSecrecy.card_involutive_affine_fifteen]
  review := .agentReviewed
  reviewNote := "Agent source check (0 human reviews) by a separate-context Claude Opus 5.5 \
    agent started from the author's session, on 2026-12-23 UTC, against the 4th edition, \
    Exercises 2.6 and 2.11, p. 52 (agent review, not human review): PASS with notes; its wording \
    corrections were applied and a delta re-check passed."
  scope := "On any ring, the affine substitution by (a, b), a a unit, is its own inverse exactly \
    when a a = 1 and a b + b = 0, the book's a⁻¹ = a and b(a + 1) ≡ 0 for ℤₙ; over ℤ₁₅ there \
    are 24 such keys. Part (b)'s list is given only as its count. Part (c), the count \
    n + p + q + 1 for n = pq, is checked only at n = 15. Involutive means the book's e_K = d_K. \
    No adversary or computational bound."

register_result "affine-key-from-two-letters" where
  title := "Two letters whose difference is a unit determine an affine key"
  topic := "cryptography"
  sources := [
    { paper := StinsonPaterson2019, theorem := "Example 2.10",
      locator := "4th edition, §2.2.1, pp. 41–42" },
    { paper := Sinkov1966, theorem := "Two correct plain-cipher equivalents usually suffice",
      locator := "p. 37" }
  ]
  theorems := [
    Cslib.Crypto.Protocols.PerfectSecrecy.affineSolve_eq,
    Cslib.Crypto.Protocols.PerfectSecrecy.affine_key_eq_of_two,
    Cslib.Crypto.Protocols.PerfectSecrecy.affine_not_determined]
  review := .agentReviewed
  reviewNote := "Agent source check (0 human reviews) by a separate-context Claude Opus 5.5 \
    agent started from the author's session, on 2026-12-23 UTC, against the 4th edition, §2.2.1, \
    Example 2.10, pp. 41–42 (agent review, not human review): PASS with notes: Example 2.10 is a \
    ciphertext- only attack; the title, scope and docstrings were reworded and a delta re-check \
    passed. \
    Sinkov source: agent source check (0 human reviews) by a separate-context Claude Opus 5.5 \
    agent started from the author's session, on 2026-12-23 UTC, against Sinkov, fifth printing, \
    §2.1, p. 37 (agent review, not human review): PASS with notes; its corrections were applied."
  scope := "On any ring, two plaintext letters whose difference is a unit, with their images \
    under an affine key, determine the key, and affineSolve computes it; without the unit \
    condition they need not (two keys over ℤ₂₆ agree on 0 and 13). The book's Example 2.10 is a \
    ciphertext-only attack that guesses two plaintext-ciphertext pairs from letter frequencies \
    and solves the two congruences over ℤ₂₆; the theorem is that solving step. No adversary or \
    computational bound."

register_result "affine-perfect-secrecy" where
  title := "The affine cipher on one letter is perfectly secret"
  topic := "cryptography"
  sources := [
    { paper := StinsonPaterson2019, theorem := "Exercise 3.5(a)",
      locator := "4th edition, p. 80" }
  ]
  theorems := [
    Cslib.Crypto.Protocols.PerfectSecrecy.affineScheme_ciphertextIndist,
    Cslib.Crypto.Protocols.PerfectSecrecy.affineScheme_perfectlySecret]
  review := .agentReviewed
  reviewNote := "Agent source check (0 human reviews) by a separate-context Claude Opus 5.5 \
    agent started from the author's session, on 2026-12-23 UTC, against the 4th edition, \
    Exercise 3.5, pp. 80–81 (agent review, not human review): PASS."
  scope := "On one letter of any finite ring, with the key (a, b) uniform over units a and all \
    b, every letter has the same ciphertext law, so the scheme is perfectly secret. The exercise \
    is the case ℤ₂₆ with 312 keys; its part (b), a key law uniform only in b, is not \
    formalized. No adversary or computational bound."

register_result "hill-invertibility" where
  title := "A matrix over ℤₙ is invertible exactly when its determinant is prime to n"
  topic := "cryptography"
  sources := [
    { paper := StinsonPaterson2019,
      theorem := "Invertibility of Hill keys modulo 26",
      locator := "4th edition, §2.1.5, p. 30" },
    { paper := Sinkov1966,
      theorem := "A 2 × 2 matrix modulo 26 has an inverse exactly when its determinant is odd \
        and not divisible by 13",
      locator := "pp. 125–126" }
  ]
  theorems := [Cslib.Crypto.Protocols.PerfectSecrecy.isUnit_iff_coprime_det]
  review := .agentReviewed
  reviewNote := "Agent source check (0 human reviews) by a separate-context Claude Opus 5.5 \
    agent started from the author's session, on 2026-12-23 UTC, against the 4th edition, §2.1.5, \
    p. 30 (agent review, not human review): PASS with notes; the scope was corrected and a delta \
    re-check passed. \
    Sinkov source: agent source check (0 human reviews) by a separate-context Claude Opus 5.5 \
    agent started from the author's session, on 2026-12-23 UTC, against Sinkov, fifth printing, \
    pp. 125–126 (agent review, not human review): PASS with notes; its corrections were applied."
  scope := "For any n > 0 and square matrix over ZMod n indexed by a finite type, the matrix is \
    a unit exactly when the natural representative of its determinant is prime to n. The book \
    states this for 26 and gives the inverse over ℤ_n when det K is invertible (Theorem 2.3, \
    p. 30). No adversary or computational bound."

register_result "permutation-cipher-is-hill" where
  title := "The Permutation Cipher is the Hill cipher with a permutation matrix"
  topic := "cryptography"
  sources := [
    { paper := StinsonPaterson2019,
      theorem := "The Permutation Cipher as a special case of the Hill Cipher",
      locator := "4th edition, §2.1.6, pp. 33–34" }
  ]
  theorems := [Cslib.Crypto.Protocols.PerfectSecrecy.hillPerm_permKey_apply]
  review := .agentReviewed
  reviewNote := "Agent source check (0 human reviews) by a separate-context Claude Opus 5.5 \
    agent started from the author's session, on 2026-12-23 UTC, against the 4th edition, §2.1.6, \
    pp. 32–34 (agent review, not human review): PASS."
  scope := "Over any commutative ring, the Hill map of the key K_π, with 1 at (π j, j) and 0 \
    elsewhere, sends a block x to x ∘ π, the Permutation Cipher's (x_{π(1)}, …, x_{π(m)}). The \
    book's K_π has k_{i,j} = 1 exactly when i = π(j). No adversary or computational bound."

register_result "hill-known-plaintext-attack" where
  title := "Known-plaintext attack on the Hill cipher: K = X⁻¹ Y"
  topic := "cryptography"
  sources := [
    { paper := StinsonPaterson2019,
      theorem := "Known-plaintext attack on the Hill Cipher",
      locator := "4th edition, §2.2.4, pp. 48–49" },
    { paper := Sinkov1966,
      theorem := "Two plain-cipher equivalents give four congruences for the four key entries",
      locator := "§4.5, p. 132" }
  ]
  theorems := [
    Cslib.Crypto.Protocols.PerfectSecrecy.hillKey_eq,
    Cslib.Crypto.Protocols.PerfectSecrecy.key_eq_of_vecMul]
  review := .agentReviewed
  reviewNote := "Agent source check (0 human reviews) by a separate-context Claude Opus 5.5 \
    agent started from the author's session, on 2026-12-23 UTC, against the 4th edition, §2.2.4, \
    pp. 48–49, and Cryptosystem 2.5, p. 32 (agent review, not human review): PASS with notes; \
    the scope was corrected and a delta re-check passed. \
    Sinkov source: agent source check (0 human reviews) by a separate-context Claude Opus 5.5 \
    agent started from the author's session, on 2026-12-23 UTC, against Sinkov, fifth printing, \
    §4.5, p. 132 (agent review, not human review): PASS with notes; its corrections were applied."
  scope := "Over any commutative ring, if m plaintext blocks form a matrix X with unit \
    determinant and Y holds their images under the key K, then X⁻¹ Y = K, and two keys that \
    agree on those blocks are equal. The book states it over ℤ₂₆ for any m, with an example at \
    m = 2; its display writes the blocks as columns of X, but Y = XK and its example take them \
    as rows, as here. Blocks of any size m are allowed (the book takes m ≥ 2). No adversary or \
    computational bound."

register_result "affine-hill-known-plaintext-attack" where
  title := "Known-plaintext attack on the Affine-Hill cipher from m + 1 blocks"
  topic := "cryptography"
  sources := [
    { paper := StinsonPaterson2019, theorem := "Exercise 2.24",
      locator := "4th edition, pp. 55–56" }
  ]
  theorems := [Cslib.Crypto.Protocols.PerfectSecrecy.affineHillKey_eq]
  review := .agentReviewed
  reviewNote := "Agent source check (0 human reviews) by a separate-context Claude Opus 5.5 \
    agent started from the author's session, on 2026-12-23 UTC, against the 4th edition, \
    Exercise 2.24, pp. 55–56 (agent review, not human review): PASS."
  scope := "Over any commutative ring, for the map x ↦ x L + b, a block x₀ and m more blocks \
    whose differences from x₀ form a matrix with unit determinant, with their images, give \
    (L, b). The exercise asks for the key from one plaintext and ciphertext with m = 3 over ℤ₂₆. \
    No adversary or computational bound."

register_result "hill-keys-two-by-two-twenty-six" where
  title := "There are 157248 invertible 2 × 2 matrices over ℤ₂₆"
  topic := "cryptography"
  sources := [
    { paper := StinsonPaterson2019, theorem := "Exercise 2.13, case n = 26",
      locator := "4th edition, p. 53" }
  ]
  theorems := [Cslib.Crypto.Protocols.PerfectSecrecy.card_GL_two_zmod_twentySix]
  review := .agentReviewed
  reviewNote := "Agent source check (0 human reviews) by a separate-context Claude Opus 5.5 \
    agent started from the author's session, on 2026-12-23 UTC, against the 4th edition, \
    Exercise 2.13, p. 53 (agent review, not human review): PASS."
  scope := "|GL₂(ℤ₂₆)| = 157248, through ℤ₂₆ ≅ ℤ₂ × ℤ₁₃ and the count of invertible matrices \
    over a finite field. The exercise also asks for n = 6 and n = 9, which are not formalized. \
    No adversary or computational bound."

register_result "hill-involutory-keys" where
  title := "Involutory Hill keys over ℤ₂₆ have determinant ±1, and there are 736 of size 2"
  topic := "cryptography"
  sources := [
    { paper := StinsonPaterson2019, theorem := "Exercise 2.14",
      locator := "4th edition, p. 53" },
    { paper := Sinkov1966,
      theorem := "The determinant of an involutory matrix is congruent to 1 or 25 (mod 26)",
      locator := "§4.3, p. 128" }
  ]
  theorems := [
    Cslib.Crypto.Protocols.PerfectSecrecy.det_eq_one_or_neg_one_of_mul_self,
    Cslib.Crypto.Protocols.PerfectSecrecy.card_involutory_GL_two_zmod_twentySix]
  review := .agentReviewed
  reviewNote := "Agent source check (0 human reviews) by a separate-context Claude Opus 5.5 \
    agent started from the author's session, on 2026-12-23 UTC, against the 4th edition, \
    Exercise 2.14, p. 53 (agent review, not human review): PASS. \
    Sinkov source: agent source check (0 human reviews) by a separate-context Claude Opus 5.5 \
    agent started from the author's session, on 2026-12-23 UTC, against Sinkov, fifth printing, \
    §4.3, p. 128 (agent review, not human review): PASS with notes; its corrections were applied."
  scope := "A square matrix over ℤ₂₆ with A A = 1 has determinant 1 or -1 (part (a)), and \
    exactly 736 of the 2 × 2 invertible matrices square to 1 (part (b)); since distinct keys give \
    distinct maps (hillPerm_injective), K K = 1 is the book's e_K = d_K. The count goes through \
    ℤ₂₆ ≅ ℤ₂ × ℤ₁₃ and is decided over each factor, not through the book's Corollary 2.4. No \
    adversary or computational bound."

register_result "hill-not-perfectly-secret" where
  title := "The Hill cipher on one block is not perfectly secret"
  topic := "cryptography"
  original := true
  sources := [
    { paper := Shannon1949Secrecy, theorem := "Theorem 3 (background)",
      locator := "§7, pp. 675–676" }
  ]
  theorems := [Cslib.Crypto.Protocols.PerfectSecrecy.hillScheme_not_perfectlySecret]
  review := .agentReviewed
  reviewNote := "Agent source check (0 human reviews) by a separate-context Claude Opus 5.5 \
    agent started from the author's session, on 2026-12-23 UTC, against the 4th edition, \
    Cryptosystem 2.5, p. 32, Chapter 3 and its exercises, and Shannon §7, pp. 673–678 (agent \
    review, not human review): PASS; the residue-class credit to Shannon's Theorem 3 it \
    suggested was added, and a delta re-check passed with wording notes, which were applied."
  scope := "Over a finite nontrivial commutative ring, with blocks of m > 0 letters \
    (Stinson-Paterson's Cryptosystem 2.5 takes m ≥ 2; m = 1 multiplies each letter by a unit) \
    and a uniformly random invertible key, the zero block is always enciphered as itself and a \
    unit vector never is, so the ciphertext law depends on the message. With m = 0, or over a \
    trivial ring, there is one message and the scheme is perfectly secret. In Shannon's terms the \
    zero block is a residue class of its own; neither Shannon nor Stinson-Paterson says whether \
    the Hill cipher is perfectly secret. No adversary or computational bound."

register_result "vigenere-kappa-test" where
  title := "The kappa test: a Vigenère cryptogram keeps the plaintext's coincidences at the \
    multiples of the period and, averaged over keys, has the random rate at every other shift"
  topic := "cryptography"
  original := true
  sources := [
    { paper := Kullback1938,
      theorem := "Coincidences between superimposed texts: kept under a common encipherment, \
        N p on average for N pairs with p the sum of the squared letter probabilities, and the \
        expected numbers for rows a period apart and for random text (background)",
      locator := "Revised edition, §24a–f, pp. 81–83; §26b, pp. 84–85" },
    { paper := Friedman1935,
      theorem := "The test: repetitions in a column at the true period, and the ratios .066 and \
        .038 (background)",
      locator := "p. 11 and its footnote 3" }
  ]
  theorems := [
    Cslib.Crypto.Protocols.PerfectSecrecy.collisionCount_eq_sum_coincidencesAt,
    Cslib.Crypto.Protocols.PerfectSecrecy.sum_iid_mul_coincidencesAt,
    Cslib.Crypto.Protocols.PerfectSecrecy.coincidencesAt_vigenereWord_of_dvd,
    Cslib.Crypto.Protocols.PerfectSecrecy.sum_coincidencesAt_vigenereWord,
    Cslib.Crypto.Protocols.PerfectSecrecy.sum_mul_coincidencesAt_vigenereWord,
    Cslib.Crypto.Protocols.PerfectSecrecy.sum_collisionCount_vigenereWord]
  scope := "For a finite additive commutative group G, a keyword Fin p → G with p > 0 and a \
    message Fin n → G, enciphering cᵢ = mᵢ + k (i mod p). At a shift s that p divides the \
    cryptogram has exactly the plaintext's coincidences, for every key. At any other shift, \
    summed over all keys, it has (n − s) |G|^(p − 1), so (n − s) / |G| on average under a \
    uniformly random key, for every plaintext. Summing over shifts gives the collisions of the \
    cryptogram over all keys. For n letters drawn independently from a PMF μ, the expected \
    coincidences at a shift s > 0 are (n − s) ∑ₐ μ(a)². Kullback says that texts enciphered so \
    that letters the same distance from the start undergo the same encipherment show the same \
    coincidences as the plaintexts (§24a), the invariance here; that N superimposed pairs give N p \
    coincidences on average with p the sum of the squared letter probabilities (§24b–f), the \
    i.i.d. mean here for two independent texts, where for a word against its own shift the pairs \
    are not independent but the mean is the same; and, for rows of N letters a period apart, the \
    expected number Np with p = 0.066 for English, and N/26 for random text (§26b). Friedman says \
    that at the true period the repetitions in a column come from the same secondary alphabet, and \
    his footnote 3 gives the ratios .066 and .038 from his and Kullback's later analyses. Neither \
    states the exact counts over all keys for a fixed plaintext, nor the identity between \
    collisions and coincidences summed over the shifts."

register_result "mutual-index-of-coincidence" where
  title := "The expected mutual index of coincidence M_g of a shifted column is largest at the \
    true shift"
  topic := "cryptography"
  sources := [
    { paper := StinsonPaterson2019,
      theorem := "The mutual index M_g, eq. (2.1), and Exercise 2.22",
      locator := "4th edition, §2.2.3, p. 47; Exercise 2.22, p. 55" }
  ]
  theorems := [
    Cslib.Crypto.Protocols.PerfectSecrecy.sum_iid_mul_mutualIndex,
    Cslib.Crypto.Protocols.PerfectSecrecy.sum_iid_mul_mutualIndex_le,
    Cslib.Crypto.Protocols.PerfectSecrecy.sum_iid_mul_mutualIndex_eq_iff]
  scope := "For a finite additive commutative group G, a PMF μ on G and a column of n > 0 \
    letters drawn independently from μ and shifted by k, M_g = ∑ₐ μ(a) f_{a+g} / n has expected \
    value ∑ₐ μ(a) μ(a + g − k), at most the collision probability ∑ₐ μ(a)², with equality \
    exactly when μ is invariant under the shift by g − k. The book defines M_g over ℤ₂₆ against \
    English frequencies, says M_g ≈ ∑ pᵢ² = 0.065 when g = kᵢ and usually significantly smaller \
    otherwise (p. 47), and leaves the justification to Exercise 2.22, whose part (a) is the \
    rearrangement inequality and part (b) asks why eq. (2.1) is likely to be largest at g = kᵢ. \
    Here the claims are about the expectation over the column; the equality case is not in the \
    book."

register_result "lfsr-period-bound" where
  title := "An LFSR of order m > 0 over a finite nontrivial ring with q elements has an eventual \
    period of at most q^m − 1, and is periodic from the start when c₀ is a unit"
  topic := "cryptography"
  original := true
  sources := [
    { paper := StinsonPaterson2019,
      theorem := "Exercise 2.20 (period at most |Σ| for a finite-state keystream generator); \
        LFSR keystream and Example 2.8 (background)",
      locator := "4th edition, Exercise 2.20, p. 54; §2.1.7, pp. 36–37" }
  ]
  theorems := [
    Cslib.LinearRecurringSeq.tupleSucc_injective,
    Cslib.LinearRecurringSeq.exists_eventually_periodic_le,
    Cslib.LinearRecurringSeq.exists_periodic_le,
    Cslib.LinearRecurringSeq.leastPeriod_le_card_pow]
  review := .agentReviewed
  reviewNote := "Agent source check (0 human reviews) by a separate-context Claude Opus 5.5 agent \
    started from the author's session, on 2026-12-23 UTC, against the 4th edition, Exercise 2.20, \
    p. 54 and §2.1.7, pp. 36–37 (agent review, not human review): PASS. After the PR's review \
    weakened the hypotheses, a delta re-check by a second separate-context agent on 2026-12-23 \
    UTC: PASS with a note on the title, applied."
  scope := "For a linear recurrence u (n + m) = ∑ⱼ cⱼ u (n + j) of order m > 0 over a finite \
    nontrivial commutative ring with q elements and any initial terms: the sequence is periodic \
    from some point on with a period of at most q^m − 1, so leastPeriod (the eventual period) is \
    positive and at most q^m − 1. If the contents ever reach zero the sequence is zero from then \
    on, with period 1; otherwise two of the first q^m contents are equal nonzero contents. When \
    c₀ is a unit one clock of the register is injective, and the sequence is periodic from the \
    start with a period of at most q^m − 1. The bit-list register's form is \
    lfsr-bit-list-recurrence. Stinson-Paterson's Exercise 2.20 (p. 54) asks to prove that a \
    keystream generator with a finite set Σ of states has period at most |Σ|; the bound here is \
    that exercise for Σ the q^m − 1 nonzero contents, with zero contents handled separately, \
    which the book does not do. They also say over ℤ₂ that suitable coefficients give period \
    2^m − 1 from every nonzero initialization vector (p. 36), and Example 2.8 has period 15."

register_result "lfsr-known-plaintext-attack" where
  title := "From 2m terms of an LFSR keystream, the m × m Hankel matrix is invertible exactly when \
    m is the least order of a recurrence that makes it, and then it gives the coefficients"
  topic := "cryptography"
  sources := [
    { paper := StinsonPaterson2019,
      theorem := "Cryptanalysis of the LFSR stream cipher; Exercise 2.27",
      locator := "4th edition, §2.2.5, pp. 49–50; Exercise 2.27, p. 57" }
  ]
  theorems := [
    Cslib.LinearRecurringSeq.hankel_mulVec,
    Cslib.LinearRecurringSeq.coeffs_eq_of_isUnit,
    Cslib.LinearRecurringSeq.isUnit_det_hankel_iff,
    Cslib.LinearRecurringSeq.coeffs_eq_of_minimal]
  review := .agentReviewed
  reviewNote := "Agent source check (0 human reviews) by a separate-context Claude Opus 5.5 agent \
    started from the author's session, on 2026-12-23 UTC, against the 4th edition, §2.2.5, pp. \
    49–50 and Exercise 2.27, p. 57 (agent review, not human review): PASS with notes, applied. \
    After the PR's review weakened the hypotheses, a delta re-check by a second separate-context \
    agent on 2026-12-23 UTC: title only, PASS with a note on the title, applied."
  scope := "Over any field (the book: ℤ₂), for a sequence that satisfies a linear recurrence of \
    order m: the m equations of the recurrence at times 0, …, m − 1 are H c = (u m, …, u (2m − \
    1)) for the m × m Hankel matrix H = (u (i + j)), so when H is invertible the coefficients \
    are H⁻¹ (u m, …, u (2m − 1)) (§2.2.5, p. 50). H is invertible exactly when no recurrence of \
    order less than m makes the sequence. Exercise 2.27 (a)–(c) proves the direction from least \
    m to invertible H; the book's claim (p. 50) and Exercise 2.27 (d) that H is invertible \
    whenever m is the degree of the generating recurrence, with c₀ = 1 (p. 36), is corrected; \
    see lfsr-attack-counterexample. Indices are 0-based (the book's z₁ is u 0), and the system \
    is written H c rather than the book's row-vector form c H, the same system since H is \
    symmetric. The known plaintext gives the keystream; that step is not stated here. hankel and \
    its determinant facts are frontier's det_hankel_ne_zero and det_hankel_eq_zero. No running \
    time is claimed."

register_result "lfsr-attack-counterexample" where
  title := "The Hankel matrix of an LFSR keystream can be singular at the order of the \
    recurrence that made it"
  topic := "cryptography"
  original := true
  sources := [
    { paper := StinsonPaterson2019, theorem := "Claim of §2.2.5 and Exercise 2.27 (refuted)",
      locator := "4th edition, p. 50; Exercise 2.27, p. 57" }
  ]
  theorems := [Cslib.LinearRecurringSeq.not_isUnit_det_hankel_example]
  review := .agentReviewed
  reviewNote := "Agent source check (0 human reviews) by a separate-context Claude Opus 5.5 \
    agent started from the author's session, on 2026-12-23 UTC, against the 4th edition, p. 36, \
    p. 50 and Exercise 2.27, p. 57 (agent review, not human review): PASS; the counterexample \
    is fair to the book's definition of degree."
  scope := "Over ℤ₂, z (i + 2) = z i with c₀ = 1 and the nonzero initialization vector (1, 1) \
    makes 1 1 1 ⋯, which also satisfies z (i + 1) = z i, and its 2 × 2 Hankel matrix is \
    singular. Stinson-Paterson say the matrix is invertible whenever m is the degree of the \
    recurrence used to generate the keystream (p. 50), where degree is the length of the \
    recurrence with c₀ = 1 (p. 36), and Exercise 2.27 asks for a proof whose part (d) asks to rule \
    out a recurrence of lower degree by considering only the initialization vector (0, …, 0, 1)."

register_result "lfsr-bit-list-recurrence" where
  title := "The bit-list LFSR is the solution of a linear recurrence over 𝔽₂, and, with the \
    oldest tap set, has a period of at most 2^n − 1"
  topic := "cryptography"
  original := true
  theorems := [
    Cslib.Crypto.PRG.LFSR.getD_output_eq_bit,
    Cslib.Crypto.PRG.LFSR.mkSol_eq_bit,
    Cslib.Crypto.PRG.LFSR.periodic_bit]
  review := .agentReviewed
  reviewNote := "Agent check (0 human reviews) by a separate-context Claude Opus 5.5 agent started \
    from the author's session, on 2026-12-23 UTC (agent review, not human review): no source \
    states it; the statement matches the scope. After the PR's review dropped the seed hypothesis, \
    a delta re-check by a second separate-context agent: PASS with a note on n > 0, applied."
  scope := "Read in 𝔽₂ through bitEquiv, the output bits of the register with tap mask taps \
    started in state (Cslib.Crypto.PRG.LFSR.step) are the solution of the recurrence u (i + n) = \
    ∑ⱼ tapsⱼ u (i + j) of order n = state.length started from the seed, so the results of \
    Cslib.LinearRecurringSeq apply to the register. In that recurrence tap bit j is the \
    coefficient of u (i + j), so tap 0 multiplies the oldest bit. With n > 0 and the oldest tap \
    set, the output therefore has a period of at most 2^n − 1, from any seed (from \
    exists_periodic_le; see lfsr-period-bound). A bridge between two existing formalizations; no \
    source states it."

register_result "affine-cipher-equivocations" where
  title := "The affine cipher's key equivocations: H(K | C) = log₂ |Rˣ| + H(M) and \
    H(K | M, C) = log₂ |Rˣ|"
  topic := "cryptography"
  sources := [
    { paper := StinsonPaterson2019, theorem := "Exercise 3.16",
      locator := "4th edition, p. 82" }
  ]
  theorems := [
    Cslib.Crypto.Protocols.PerfectSecrecy.affineScheme_marginalCiphertextDist,
    Cslib.Crypto.Protocols.PerfectSecrecy.affineScheme_keyEquivocation,
    Cslib.Crypto.Protocols.PerfectSecrecy.affineScheme_residualKeyEquivocation,
    Cslib.Crypto.Protocols.PerfectSecrecy.affineScheme_keyEquivocation_zmod_uniform,
    Cslib.Crypto.Protocols.PerfectSecrecy.affineScheme_residualKeyEquivocation_zmod]
  review := .agentReviewed
  reviewNote := "Agent source check (0 human reviews) by a separate-context Claude Opus 5.5 \
    agent started from the author's session, on 2026-12-23 UTC, against the 4th edition, \
    Exercise 3.16, p. 82, with Cryptosystem 2.3 (p. 25), the key count on p. 23 and §3.5 \
    (agent review, not human review): PASS with notes; the values at n = 26 are marked as our \
    computation at its suggestion."
  scope := "On one letter of any finite ring R, with the key (a, b) uniform over units a and all \
    b, the ciphertext is uniform for every prior, H(K | C) = log₂ |Rˣ| + H(M) and \
    H(K | M, C) = log₂ |Rˣ| for every prior. Over ZMod n with uniform messages these are \
    log₂ (n φ(n)) and log₂ φ(n). The exercise asks for H(K | C) and H(K | P, C) for the affine \
    cipher with keys and plaintexts equiprobable, which in the book is over ℤ₂₆; at n = 26 \
    (φ(26) = 12) these theorems give log₂ 312 ≈ 8.29 and log₂ 12 ≈ 3.58, a computation of ours: \
    the book prints no answer. No adversary or computational bound."

register_result "hill-involutory-keys-by-determinant" where
  title := "A 2 × 2 Hill key of determinant −1 is involutory exactly when its trace is 0, and on \
    26 letters the involutory keys of determinant 1 are the identity and seven others"
  topic := "cryptography"
  sources := [
    { paper := Sinkov1966,
      theorem := "Involutory matrices of determinant 1 and of determinant −1",
      locator := "Fifth printing, §4.3, pp. 128–129" }
  ]
  theorems := [
    Cslib.Crypto.Protocols.PerfectSecrecy.mul_self_eq_one_iff_trace_eq_zero,
    Cslib.Crypto.Protocols.PerfectSecrecy.mul_self_eq_one_and_det_eq_one_iff,
    Cslib.Crypto.Protocols.PerfectSecrecy.card_involutoryDetOne]
  review := .agentReviewed
  reviewNote := "Agent source check (0 human reviews) by a separate-context Claude Opus 5.5 \
    agent launched by the author's coordinating agent, on 2026-12-23 UTC, against Sinkov, fifth \
    printing, §4.3, pp. 128–129, rendered as images, with a brute-force count over all 26⁴ \
    matrices (agent review, not human review): PASS with notes; the agent found that Sinkov's \
    'involutory' excludes the identity by definition (p. 128), which the scope now says, and the \
    locator was widened."
  scope := "Over any commutative ring a 2 × 2 matrix of determinant −1 squares to 1 exactly when \
    its trace is 0; Sinkov proves this over ℤ₂₆. Over ℤ₂₆ the 2 × 2 matrices with A A = 1 and \
    det A = 1 are exactly eight: ±1, the four with one off-diagonal entry 13 and diagonal ±1, \
    and the two with both off-diagonal entries 13 and diagonal 12 or 14. Sinkov calls a matrix \
    involutory only if it has period 2 (M² = I and M ≠ I, p. 128), which excludes the identity, \
    so his 'only 7 instances' (p. 129) are these eight less the identity; he leaves finding them \
    as an exercise, with the hint m₁₁ = m₂₂ and 2m₁₂ = 2m₂₁ = 0. No adversary or computational \
    bound."

register_result "bauer-kappa-chi-kappa-phi" where
  title := "Kappa-Chi and Kappa-Phi: the coincidences of two words over all cyclic turns are \
    their pairs of equal letters, and of one word over the nonzero turns twice its collisions"
  topic := "cryptography"
  sources := [
    { paper := Bauer2002, theorem := "Kappa-Chi Theorem and Kappa-Phi Theorem",
      locator := "3rd edition, §16.3.2, p. 307; §16.4.1, p. 308" }
  ]
  theorems := [
    Cslib.Crypto.Protocols.PerfectSecrecy.sum_cyclicCoincidencesAt,
    Cslib.Crypto.Protocols.PerfectSecrecy.sum_cyclicCoincidencesAt_self]
  review := .agentReviewed
  reviewNote := "Agent source check (0 human reviews) by a separate-context Claude Opus 5.5 \
    agent started from the author's session, on 2026-12-23 UTC, against Bauer, 3rd edition, \
    §16.3.2, p. 307 and §16.4.1, p. 308 (agent review, not human review): PASS; the optional \
    credit to Kullback was added."
  scope := "For words x, y : Fin n → α over a type with decidable equality, the number of \
    positions with x (i + r) = y i, summed over every r : Fin n, is ∑ₐ nₐ(x) nₐ(y); for x = y \
    the sum over r ≠ 0 is ∑ₐ nₐ (nₐ − 1). Bauer states these as means: the mean over all M turns \
    of Kappa(T⁽ʳ⁾, T') is Chi(T, T'), and the mean over the M − 1 nonzero turns of Kappa(T⁽ʳ⁾, \
    T) is Phi(T) = ∑ mᵢ (mᵢ − 1)/(M (M − 1)); he credits Chi and the Phi test to Kullback. Here \
    the counts are stated before dividing; Bauer turns the text the other way, which does not \
    change a sum over all turns."

register_result "bauer-kappa-phi-u" where
  title := "Kappa-Phi⁽ᵘ⁾: the coincidences of a word at the nonzero cyclic turns that are \
    multiples of u count the pairs of equal letters within the columns of width u"
  topic := "cryptography"
  sources := [
    { paper := Bauer2002, theorem := "Kappa-Phi⁽ᵘ⁾ Theorem",
      locator := "3rd edition, §17.5.2, p. 327" }
  ]
  theorems := [Cslib.Crypto.Protocols.PerfectSecrecy.sum_cyclicCoincidencesAt_dvd]
  review := .agentReviewed
  reviewNote := "Agent source check (0 human reviews) by a separate-context Claude Opus 5.5 \
    agent started from the author's session, on 2026-12-23 UTC, against Bauer, 3rd edition, \
    §17.5.2–17.5.3, p. 327, rendered as an image (agent review, not human review): PASS with \
    notes; the agent rederived the factor (M − u)/(M − 1) and found that Bauer's example breaks \
    u ∣ M and that the factor holds against his gloss, not his formula read literally; both are \
    now in the scope and docstring."
  scope := "For u ∣ n and x : Fin n → α, the coincidences of x with itself turned by r, summed \
    over the r ≠ 0 with u ∣ r, equal the number of ordered pairs i ≠ j with i ≡ j (mod u) and x \
    i = x j, the sum of the columns' φ in Bauer's notation. The mean of Kappa over those n/u − 1 \
    turns is therefore this count over n (n/u − 1). Bauer glosses Phi⁽ᵘ⁾ as the arithmetic mean \
    of all Kappa(T⁽ᵘρ⁾, T) and normalizes the sum of the φ by u/(M (M − 1)); against that mean \
    his normalization is off by the factor (M − u)/(M − 1). Read literally, with ρ running to M \
    − 1 and the turns taken mod M, his sum differs from Phi⁽ᵘ⁾ by an added term instead. His \
    example (M = 187, u = 12) does not satisfy u ∣ M; its columns of 16 and 15 letters have 2730 \
    ordered pairs, so the properly normalized value there is 190/2730 ≈ 6.96%, not his 6.56%. \
    The statement here is the count."

register_result "vigenere-cyclic-kappa" where
  title := "When the period divides the length and the turn, a Vigenère cryptogram keeps the \
    plaintext's cyclic coincidences"
  topic := "cryptography"
  sources := [
    { paper := Bauer2002, theorem := "Theorem 1 of §17.1",
      locator := "3rd edition, §17.1, p. 311" }
  ]
  theorems := [Cslib.Crypto.Protocols.PerfectSecrecy.cyclicCoincidencesAt_vigenereWord_of_dvd]
  review := .agentReviewed
  reviewNote := "Agent source check (0 human reviews) by a separate-context Claude Opus 5.5 \
    agent started from the author's session, on 2026-12-23 UTC, against Bauer, 3rd edition, \
    §17.1, Theorem 1, p. 311 (agent review, not human review): PASS."
  scope := "For a finite additive commutative group G, a keyword Fin p → G and a message Fin n → \
    G with p ∣ n, enciphered cᵢ = mᵢ + k (i mod p): at a turn r with p ∣ r the cryptogram's \
    cyclic coincidences with itself equal the plaintext's, for every key. Bauer's Theorem 1 \
    states for any periodic polyalphabetic encryption of period d ∣ M that C and C⁽ᵏᵈ⁾ come from \
    the same source, so their expected Kappa is ∑ pᵢ²; his proof is that enciphering commutes \
    with the turn, which is the statement here for the Vigenère and one fixed plaintext and key."

register_result "sinkov-expected-ioc-independent-alphabets" where
  title := "The expected index of coincidence of an i.i.d. message under p independent random \
    alphabets"
  topic := "cryptography"
  sources := [
    { paper := Sinkov1966,
      theorem := "Expected I.C. of a polyalphabetic cipher with p alphabets",
      locator := "Fifth printing, p. 69" }
  ]
  theorems := [
    Cslib.Crypto.Protocols.PerfectSecrecy.card_mul_card_apply_eq_apply,
    Cslib.Crypto.Protocols.PerfectSecrecy.expected_ioc_independentAlphabets]
  review := .agentReviewed
  reviewNote := "Agent source check (0 human reviews) by a separate-context Claude Opus 5.5 \
    agent started from the author's session, on 2026-12-23 UTC, against Sinkov, fifth printing, \
    p. 69 (agent review, not human review): the formula and locator passed and the agent \
    rederived the right-hand side; FAIL on the first scope's wording, which credited Sinkov with \
    notation he does not use; the scope was corrected."
  scope := "For a finite nonempty alphabet α, a distribution q on α, p ∣ L with L ≥ 2, an i.i.d. \
    message of L letters from q enciphered by p alphabets chosen independently and uniformly \
    from Equiv.Perm α and used in turn: the expected fraction of ordered pairs of distinct \
    positions holding the same cipher letter is (1/p)·(L − p)/(L − 1)·∑ q(a)² + ((p − 1)/p)·L/(L \
    − 1)·(1/|α|). Sinkov gives this formula for m alphabets, each applied to the same number of \
    letters, with the numbers .066 (English) and .038 (1/26) in place of ∑ q(a)² and 1/|α|; he \
    says it 'can be shown to be' by methods 'beyond the scope of this text', and gives no proof \
    and no model of the alphabets. Here the model is explicit: independent uniform alphabets, \
    under which letters in different columns coincide with probability exactly 1/|α|."

register_result "collision-probability-extremes" where
  title := "The collision probability is 1 exactly for a point mass and 1/n exactly for the \
    uniform distribution"
  topic := "cryptography"
  sources := [
    { paper := Bauer2002, theorem := "Theorem of §16.1.3 (bounds on the expected Kappa)",
      locator := "3rd edition, §16.1.3, p. 304" }
  ]
  theorems := [
    Cslib.Probability.PMF.collisionProbability_eq_one_iff,
    Cslib.Probability.PMF.collisionProbability_eq_inv_card_iff]
  review := .agentReviewed
  reviewNote := "Agent source check (0 human reviews) by a separate-context Claude Opus 5.5 \
    agent started from the author's session, on 2026-12-23 UTC, against Bauer, 3rd edition, \
    §16.1.3, p. 304 (agent review, not human review): PASS."
  scope := "For a PMF on any type, finite or not, the sum of the squared masses is 1 exactly \
    when the PMF is a point mass, and, on a nonempty finite type of n elements, 1/n exactly when \
    it is the uniform distribution. Bauer states both for the expected Kappa of two texts from \
    one source: the left bound 1/N is attained for the equal distribution and only for it, the \
    right bound 1 for every deterministic distribution and for no other."

register_result "rejewski-paired-cycles" where
  title := "The cycles of a product of two fixed-point-free involutions come in pairs of equal \
    length"
  topic := "cryptography"
  sources := [
    { paper := Bauer2002,
      theorem := "Theorem of group theory on products of properly self-reciprocal \
        permutations (as used by Rejewski)",
      locator := "3rd edition, §19.6.2.1, p. 391" }
  ]
  theorems := [
    Cslib.ForMathlib.Equiv.Perm.even_count_cycleType,
    Cslib.ForMathlib.Equiv.Perm.even_card_fixedPoints,
    Cslib.ForMathlib.Equiv.Perm.not_sameCycle_apply,
    Cslib.ForMathlib.Equiv.Perm.apply_zpow_apply]
  review := .agentReviewed
  reviewNote := "Agent source check (0 human reviews) by a separate-context Claude Opus 5.5 \
    agent started from the author's session, on 2026-12-23 UTC, against the 3rd edition, \
    §19.6.2.1, p. 391, and the definition on p. 46 (agent review, \
    not human review): PASS with notes; its corrections were applied."
  scope := "For permutations σ, τ of a finite type with σ σ = τ τ = 1 and no fixed point, every \
    length occurs an even number of times in the cycle type of σ τ, and its fixed points are \
    even in number. The pairing is explicit: σ (ρⁱ x) = ρ⁻ⁱ (σ x) for ρ = σ τ, and x, σ x lie on \
    different cycles. Bauer's interleaving of the two involutions' 2-cycles is not stated."

register_result "involution-counts" where
  title := "Involutions with k swaps number N! / (2ᵏ (N − 2k)! k!), and fixed-point-free ones \
    (2k − 1)!!"
  topic := "cryptography"
  sources := [
    { paper := Bauer2002,
      theorem := "The number d(k, N) of reflections; properly self-reciprocal permutations",
      locator := "3rd edition, §3.2.2, p. 46, and §12.1.1.3, p. 221" }
  ]
  theorems := [
    Cslib.ForMathlib.Equiv.Perm.card_cycleType_replicate_two_mul,
    Cslib.ForMathlib.Equiv.Perm.card_cycleType_replicate_two,
    Cslib.ForMathlib.Equiv.Perm.cycleType_eq_replicate_iff]
  review := .agentReviewed
  reviewNote := "Agent source check (0 human reviews) by a separate-context Claude Opus 5.5 \
    agent started from the author's session, on 2026-12-23 UTC, against the 3rd edition, \
    §3.2.2, p. 46, and §12.1.1.2–§12.1.1.3, p. 221 (agent review, \
    not human review): PASS."
  scope := "Counts of permutations of a finite type by cycle type, as corollaries of Mathlib's \
    card_of_cycleType: k twos (stated multiplied out, for 2k ≤ N) and k twos on 2k letters; a \
    permutation of 2k letters has cycle type k twos exactly when it is an involution with no \
    fixed point. The one-cycle count (N − 1)! is Mathlib's card_of_cycleType_singleton."
