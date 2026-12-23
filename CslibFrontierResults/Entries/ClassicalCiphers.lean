/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.PerfectSecrecy.Affine
import CslibFrontier.Crypto.Protocols.PerfectSecrecy.Hill

/-!
# The affine and Hill ciphers: keys, known-plaintext attacks and perfect secrecy
-/

register_result "affine-cipher-keys" where
  title := "Affine keys: x ↦ a x is a bijection of ℤₙ exactly when a is prime to n, so there are \
    n φ(n) keys"
  topic := "cryptography"
  sources := [
    { paper := StinsonPaterson2019,
      theorem := "Theorem 2.1 and the count of Affine Cipher keys that follows it",
      locator := "4th edition, §2.1.3, p. 23" }
  ]
  theorems := [
    Cslib.Crypto.Protocols.PerfectSecrecy.bijective_mul_left_iff_coprime,
    Cslib.Crypto.Protocols.PerfectSecrecy.card_affineKeys]
  review := .agentReviewed
  reviewNote := "Agent source check (0 human reviews) by a separate-context Claude Opus 5.5 \
    agent started from the author's session, on 2026-12-23 UTC, against the 4th edition, §2.1.3, \
    p. 23 (agent review, not human review): PASS."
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
      locator := "4th edition, §2.2.1, pp. 41–42" }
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
    passed."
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
      locator := "4th edition, §2.1.5, p. 30" }
  ]
  theorems := [Cslib.Crypto.Protocols.PerfectSecrecy.isUnit_iff_coprime_det]
  review := .agentReviewed
  reviewNote := "Agent source check (0 human reviews) by a separate-context Claude Opus 5.5 \
    agent started from the author's session, on 2026-12-23 UTC, against the 4th edition, §2.1.5, \
    p. 30 (agent review, not human review): PASS with notes; the scope was corrected and a delta \
    re-check passed."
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
      locator := "4th edition, §2.2.4, pp. 48–49" }
  ]
  theorems := [
    Cslib.Crypto.Protocols.PerfectSecrecy.hillKey_eq,
    Cslib.Crypto.Protocols.PerfectSecrecy.key_eq_of_vecMul]
  review := .agentReviewed
  reviewNote := "Agent source check (0 human reviews) by a separate-context Claude Opus 5.5 \
    agent started from the author's session, on 2026-12-23 UTC, against the 4th edition, §2.2.4, \
    pp. 48–49, and Cryptosystem 2.5, p. 32 (agent review, not human review): PASS with notes; \
    the scope was corrected and a delta re-check passed."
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
      locator := "4th edition, p. 53" }
  ]
  theorems := [
    Cslib.Crypto.Protocols.PerfectSecrecy.det_eq_one_or_neg_one_of_mul_self,
    Cslib.Crypto.Protocols.PerfectSecrecy.card_involutory_GL_two_zmod_twentySix]
  review := .agentReviewed
  reviewNote := "Agent source check (0 human reviews) by a separate-context Claude Opus 5.5 \
    agent started from the author's session, on 2026-12-23 UTC, against the 4th edition, \
    Exercise 2.14, p. 53 (agent review, not human review): PASS."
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
