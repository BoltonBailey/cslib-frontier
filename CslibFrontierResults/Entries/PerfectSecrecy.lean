/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.PerfectSecrecy.Characterization
import CslibFrontier.Crypto.Protocols.PerfectSecrecy.Combination
import CslibFrontier.Crypto.Protocols.PerfectSecrecy.Equivocation
import CslibFrontier.Crypto.Protocols.PerfectSecrecy.Leakage
import CslibFrontier.Crypto.Protocols.PerfectSecrecy.Pure
import CslibFrontier.Crypto.Protocols.PerfectSecrecy.Vigenere

/-!
# Perfect secrecy, equivocation of encryption schemes, their products and weighted sums, and pure
  ciphers
-/

register_result "perfect-secrecy-equal-cardinalities" where
  title := "Perfect secrecy with equally many keys, messages and ciphertexts"
  topic := "cryptography"
  sources := [
    { paper := Shannon1949Secrecy,
      theorem := "Characterization of perfect systems with equal cardinalities",
      locator := "§10, p. 681" },
    { paper := StinsonPaterson2019, theorem := "Theorem 3.4",
      locator := "4th edition, §3.3, p. 68" }
  ]
  theorems := [
    Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme.perfectlySecret_ofPure_iff_of_card_eq]
  review := .externalAgentReviewed
  reviewNote := "Outside-fleet agent source check by codex-edemaine-source-20650 (via @edemaine) \
    on 2026-12-22 UTC, PASS at 6e93e987bc8bffdac030dba21ec7f41d8c71c39c, against \
    the 1949 journal text, §10, pp. 680–681, and Stinson–Paterson, 4th edition, §3.3, \
    pp. 66 and 68–69 (agent review, not human review): \
    https://github.com/cslib-community/cslib-frontier/pull/20650#issuecomment-7942285917"
  scope := "For finite K, M and C with |K| = |C| = |M|, any key PMF and deterministic encryption \
    that decryption inverts for every key, perfect secrecy holds exactly when the key is uniform \
    and each message goes to each ciphertext under exactly one key. Perfect secrecy quantifies \
    over every message PMF and every ciphertext of positive probability. M denotes Stinson and \
    Paterson's P. No adversary or computational bound."

register_result "deterministic-key-equivocation" where
  title := "Key equivocation equals joint input entropy minus ciphertext entropy"
  topic := "cryptography"
  sources := [
    { paper := Shannon1949Secrecy, theorem := "Key equivocation formula following Theorem 7",
      locator := "§12, p. 687" },
    { paper := StinsonPaterson2019, theorem := "Theorem 3.10",
      locator := "4th edition, §3.5, p. 75" }
  ]
  theorems := [Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme.keyEquivocation_ofPure]
  scope := "For arbitrary independent PMFs on finite keys K and messages M, ofPure encrypts \
    deterministically to a finite C and decryption inverts encryption for every key. With \
    ciphertext first in the joint law, H(K | C) = H(K) + H(M) − H(C) in bits. C denotes \
    Shannon's E and M denotes Stinson and Paterson's P. No adversary or computational bound."

register_result "hellman-spurious-keys-lower-bound" where
  title := "Every cipher has at least |K| |L| / |C| − 1 spurious keys on average"
  topic := "cryptography"
  sources := [
    { paper := Hellman1977, theorem := "Theorem 2", locator := "eq. (17), p. 292" }
  ]
  theorems := [Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme.le_expectedSpuriousKeyCount]
  review := .agentReviewed
  reviewNote := "Agent source check (0 human reviews) by a separate-context Claude Opus 5.5 \
    agent started from the author's session, on 2026-12-23 UTC, against the 1977 journal text, \
    Theorem 2, eq. (17), p. 292, and the definitions on pp. 289–290 (agent review, not human \
    review): PASS."
  scope := "For a uniform key on a finite K, a uniform message on a nonempty finite set L of \
    meaningful messages, and deterministic encryption into a finite C that decryption inverts \
    for every key, the expected number of spurious keys over the ciphertext law is at least \
    |K| |L| / |C| − 1. Hellman's hypotheses are each meaningful message with probability \
    2^(−RN) and each key with probability 2^(−H(K)); with |L| = 2^(RN), |K| = 2^H(K), \
    |C| = 2^(R₀N) and D = R₀ − R the bound is his n̄ₖ ≥ 2^(H(K) − ND) − 1. No adversary or \
    computational bound."

register_result "hellman-few-spurious-keys" where
  title := "Every cipher has fewer than m spurious keys with probability at most m |C| / (|K| |L|)"
  topic := "cryptography"
  sources := [
    { paper := Hellman1977, theorem := "Theorem 3", locator := "eq. (22), p. 292" }
  ]
  theorems := [
    Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme.sum_marginal_spuriousKeyCount_lt_le]
  review := .agentReviewed
  reviewNote := "Agent source check (0 human reviews) by a separate-context Claude Opus 5.5 \
    agent started from the author's session, on 2026-12-23 UTC, against the 1977 journal \
    text, Theorem 3, eq. (22), p. 292, and eq. (5), p. 290 (agent review, \
    not human review): PASS with notes."
  scope := "For a uniform key on a finite K, a uniform message on a nonempty finite set L of \
    meaningful messages, and deterministic encryption into a finite C that decryption inverts \
    for every key, the ciphertext law puts mass at most m |C| / (|K| |L|) on the cryptograms with \
    fewer than m spurious keys. With |L| = 2^(RN), |K| = 2^H(K), |C| = 2^(R₀N) and D = R₀ − R \
    this is Hellman's Pr(n_k ≤ m − 1) ≤ m / 2^(H(K) − ND). No adversary or computational bound."

register_result "hellman-spurious-messages" where
  title := "A cryptogram has at most as many spurious messages as spurious keys"
  topic := "cryptography"
  sources := [
    { paper := Hellman1977, theorem := "n_k ≥ n_m (unnumbered)",
      locator := "§I, p. 290; repeated in §II, p. 293" }
  ]
  theorems := [
    Cslib.Crypto.Protocols.PerfectSecrecy.spuriousMessageCount_le,
    Cslib.Crypto.Protocols.PerfectSecrecy.card_consistentMessages_le]
  review := .agentReviewed
  reviewNote := "Agent source check (0 human reviews) by a separate-context Claude Opus 5.5 \
    agent started from the author's session, on 2026-12-23 UTC, against the 1977 journal \
    text, §I, p. 290, and §II, p. 293 (agent review, \
    not human review): PASS with notes; its corrections were applied."
  scope := "For any encryption with every key injective and a finite key type, the meaningful \
    messages of L that some key enciphers as c are no more than the keys that encipher some \
    message of L as c; so the spurious messages (all but one) are no more than the spurious keys. \
    No probability is involved."

register_result "product-message-equivocation" where
  title := "A second encipherment does not decrease the message equivocation"
  topic := "cryptography"
  sources := [
    { paper := Shannon1949Secrecy, theorem := "Theorem 8", locator := "§12, p. 688" }
  ]
  theorems := [Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme.msgEquivocation_le_product]
  review := .externalAgentReviewed
  reviewNote := "Outside-fleet agent source check by codex-edemaine-source-20651 (via @edemaine) \
    on 2026-12-22 UTC, PASS at af1e854a8a06b06730c99d770d5fc63f422738ec, against \
    the 1949 journal text, §6, pp. 670–672, §11, pp. 685–686, and §12, p. 688 \
    (agent review, not human review): \
    https://github.com/cslib-community/cslib-frontier/pull/20651#issuecomment-7942352171 \
    Merged unchanged in commit ed73b5b369."
  scope := "For schemes S from M to C and T from C to D with independent keys, finite M, C and D \
    and any message PMF, the message equivocation H(M | C) under S is at most H(M | D) under the \
    product that applies S and then T. Entropies are in bits. Encryption may be randomized, which \
    includes Shannon's deterministic systems. No adversary or computational bound."

register_result "weighted-sum-equivocation" where
  title := "The equivocation of a weighted sum lies within H(p) of the average"
  topic := "cryptography"
  sources := [
    { paper := Shannon1949Secrecy, theorem := "Theorem 9", locator := "§12, p. 688" }
  ]
  theorems := [
    Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme.sum_mul_msgEquivocation_le_weightedSum,
    Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme.msgEquivocation_weightedSum_le,
    Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme.sum_mul_keyEquivocation_le_weightedSum,
    Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme.keyEquivocation_weightedSum_le]
  review := .externalAgentReviewed
  reviewNote := "Outside-fleet agent source check by codex-edemaine-source-20651 (via @edemaine) \
    on 2026-12-22 UTC, PASS at af1e854a8a06b06730c99d770d5fc63f422738ec, against \
    the 1949 journal text, §6, pp. 670–672, §11, pp. 685–686, and §12, p. 688 \
    (agent review, not human review): \
    https://github.com/cslib-community/cslib-frontier/pull/20651#issuecomment-7942352171 \
    Merged unchanged in commit ed73b5b369."
  scope := "For a finite family of schemes on common finite M and C, with finite key types that \
    may differ, weights p and any message PMF, the equivocation H of the weighted sum satisfies \
    ∑ pᵢ Hᵢ ≤ H ≤ ∑ pᵢ Hᵢ + H(p) in bits, for the message and for the key. The key of the sum \
    includes the choice of scheme. Encryption may be randomized. Theorem 9 also states that these \
    are the best possible limits; that part is not registered."

register_result "shannon-pure-cipher-group" where
  title := "The maps of a pure cipher give a group as large as the number of maps"
  topic := "cryptography"
  sources := [
    { paper := Shannon1949Secrecy, theorem := "Theorem 1", locator := "§7, p. 674" }
  ]
  theorems := [
    Cslib.Crypto.Protocols.PerfectSecrecy.mem_messageGroup,
    Cslib.Crypto.Protocols.PerfectSecrecy.card_messageGroup]
  review := .agentReviewed
  reviewNote := "Agent source check (0 human reviews) by a separate-context Claude Opus 5.5 agent \
    started from the author's session, on 2026-12-22 UTC, PASS at 6983b9667c, against the 1949 \
    journal text (Jiejun Kong's retypeset edition, original pagination), §6, pp. 670–673, and §7, \
    pp. 673–678 (agent review, not human review)."
  scope := "For a nonempty family of bijections T : K → (M ≃ C) such that every TᵢTⱼ⁻¹Tₖ is some \
    Tₛ, the maps Tⱼ⁻¹Tᵢ form a subgroup of the permutations of M whose cardinality is the number \
    of distinct maps Tᵢ. Shannon's m, \"the number of different keys\", is read as the number of \
    distinct maps. Key probabilities play no part. No adversary or computational bound."

register_result "shannon-pure-product" where
  title := "Products of pure ciphers whose maps commute have pure maps; commuting systems need not"
  topic := "cryptography"
  sources := [
    { paper := Shannon1949Secrecy, theorem := "Theorem 2", locator := "§7, p. 674" }
  ]
  theorems := [
    Cslib.Crypto.Protocols.PerfectSecrecy.isPure_prod_of_commute,
    Cslib.Crypto.Protocols.PerfectSecrecy.not_isPureSystem_prod_self]
  review := .agentReviewed
  reviewNote := "Agent source check (0 human reviews) by a separate-context Claude Opus 5.5 agent \
    started from the author's session, on 2026-12-22 UTC, PASS at 6983b9667c, against the 1949 \
    journal text (Jiejun Kong's retypeset edition, original pagination), §6, pp. 670–673, and §7, \
    pp. 673–678 (agent review, not human review)."
  scope := "A correction. Theorem 2 states that the product of two pure ciphers which commute is \
    pure, and its proof assumes only TᵢRⱼ = RₗTₘ. The maps of the product are proved pure when \
    every map of one endomorphic cipher commutes with every map of the other; the equal key \
    probabilities of the product are not proved. For ciphers that commute only as \
    systems the statement is refuted: on three letters, the cipher with the two maps (1 2) and \
    x ↦ x + 1, equally likely, is a pure system, and its square, with a uniform key on pairs and \
    four distinct maps, is not. No adversary or computational bound."

register_result "shannon-pure-residue-classes" where
  title := "The residue classes of a pure cipher"
  topic := "cryptography"
  sources := [
    { paper := Shannon1949Secrecy, theorem := "Theorem 3", locator := "§7, pp. 675–676" }
  ]
  theorems := [
    Cslib.Crypto.Protocols.PerfectSecrecy.mem_cryptogramClass_of_mem_orbit,
    Cslib.Crypto.Protocols.PerfectSecrecy.symm_mem_orbit,
    Cslib.Crypto.Protocols.PerfectSecrecy.cryptogramClass_eq_of_mem_orbit,
    Cslib.Crypto.Protocols.PerfectSecrecy.card_orbit_eq_card_cryptogramClass,
    Cslib.Crypto.Protocols.PerfectSecrecy.card_orbit_dvd,
    Cslib.Crypto.Protocols.PerfectSecrecy.card_maps_mul_card_orbit,
    Cslib.Crypto.Protocols.PerfectSecrecy.cryptogramClass_eq_or_disjoint]
  review := .agentReviewed
  reviewNote := "Agent source check (0 human reviews) by a separate-context Claude Opus 5.5 agent \
    started from the author's session, on 2026-12-22 UTC, PASS with notes (the omissions its scope \
    declares) at 6983b9667c, against the 1949 journal text (Jiejun Kong's retypeset edition, \
    original pagination), §6, pp. 670–673, and §7, pp. 673–678 (agent review, not human review). \
    Delta re-check on 2026-12-23 UTC of part 1 for cryptograms \
    (cryptogramClass_eq_or_disjoint): PASS (agent review, not human review)."
  scope := "For a nonempty pure family of bijections T : K → (M ≃ C), the message residue classes \
    are the orbits of the group of Theorem 1, which partition the messages; the cryptogram class \
    of a message is its set of encipherments. Enciphering a class with any key lands in its \
    cryptogram class and deciphering comes back (part 2); a class and its cryptogram class have \
    the same size, which divides the number of distinct maps (part 3); and a message goes to each \
    cryptogram of its class under the same number of maps (part 4, counted as maps). Two \
    cryptogram classes are equal or disjoint (part 1 for cryptograms). Not registered: the \
    decipherment half of part 4. No adversary or computational bound."

register_result "pure-cipher-leaks-residue-class" where
  title := "A pure cipher with a uniform key leaks exactly the residue class of the message"
  topic := "cryptography"
  original := true
  sources := [
    { paper := Shannon1949Secrecy,
      theorem := "Introduction and summary, Theorem 3 and Theorem 11 (background)",
      locator := "§1, p. 659; §7, pp. 675–676; §12, p. 689" }
  ]
  theorems := [
    Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme.ciphertextDist_ofEquiv_eq_of_mem_orbit,
    Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme.mutualInfo_jointDist_ofEquiv,
    Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme.mutualInfo_jointDist_ofEquiv_le,
    Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme.conditionalEntropy_jointDist_swap_ofEquiv]
  review := .agentReviewed
  reviewNote := "Original result, with Shannon's informal statement, Theorem 3 and Theorem 11 \
    credited as background. Agent source check (0 human reviews) by a separate-context Claude \
    Opus 5.5 agent started from the author's session, on 2026-12-23 UTC: FAIL on attribution \
    (p. 659 and Theorem 11 uncredited), fixed in wording only; delta re-check PASS with notes, \
    against the 1949 journal text (Jiejun Kong's retypeset edition, original pagination), §1, \
    p. 659, §7, pp. 675–676, and §12, p. 689 (agent review, not human review)."
  scope := "For a pure family of distinct bijections T : K → (M ≃ C) on finite types with a \
    uniform key, and any prior on messages: messages of one residue class have the same \
    cryptogram law, a cryptogram determines the class of its message, and so I(M; C) equals the \
    entropy of the class of M, at most log₂ of the number of classes, and H(M | C) = H(M) - \
    H(class of M). The information step is the general lemma \
    Cslib.Probability.PMF.mutualInfo_bind_eq_entropy_map: a channel that depends on its input \
    only through a statistic its output determines carries exactly that statistic. Shannon \
    says informally that all the enemy learns from a cryptogram is its residue class (§1, p. \
    659), and Theorem 11 (§12, p. 689) gives H_E(K) for a pure cipher by computing H(E) over the \
    classes, from which this identity follows with Theorem 3 (4); he does not state I(M; C) = \
    H(class of M) or H(M | C) = H(M) - H(class of M). No adversary or computational bound."

register_result "shannon-pure-posterior-messages" where
  title := "In a pure system the posterior probabilities of the messages do not depend on the key"
  topic := "cryptography"
  sources := [
    { paper := Shannon1949Secrecy, theorem := "Theorem 4, first sentence",
      locator := "§7, p. 676" }
  ]
  theorems := [Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme.posteriorMsgDist_ofEquiv_eq]
  review := .agentReviewed
  reviewNote := "Agent source check (0 human reviews) by a separate-context Claude Opus 5.5 agent \
    started from the author's session, on 2026-12-22 UTC, PASS at 6983b9667c, against the 1949 \
    journal text (Jiejun Kong's retypeset edition, original pagination), §6, pp. 670–673, and §7, \
    pp. 673–678 (agent review, not human review)."
  scope := "For a finite nonempty key type, a pure family of distinct bijections T : K → (M ≃ C) \
    with a uniform key, as a deterministic EncScheme, and any message PMF: a message enciphered \
    with any two keys gives two cryptograms with equal posterior message PMFs, whenever both \
    cryptograms have positive probability. The theorem's second sentence, on the posterior \
    probabilities of the keys, is not registered. No adversary or computational bound."

register_result "shannon-pure-alternative-definition" where
  title := "A system is pure exactly when T_i T_j⁻¹ T = T"
  topic := "cryptography"
  sources := [
    { paper := Shannon1949Secrecy, theorem := "Theorem 5", locator := "§7, p. 678" }
  ]
  theorems := [
    Cslib.Crypto.Protocols.PerfectSecrecy.isPureSystem_iff_map,
    Cslib.Crypto.Protocols.PerfectSecrecy.isPure_iff_range]
  review := .agentReviewed
  reviewNote := "Agent source check (0 human reviews) by a separate-context Claude Opus 5.5 agent \
    started from the author's session, on 2026-12-22 UTC, PASS at 6983b9667c, against the 1949 \
    journal text (Jiejun Kong's retypeset edition, original pagination), §6, pp. 670–673, and §7, \
    pp. 673–678 (agent review, not human review)."
  scope := "For a finite nonempty key type, any key PMF and distinct bijections T : K → (M ≃ C): \
    the key is uniform and the maps are pure exactly when, for all keys i and j, composing the \
    random map T (the image of the key PMF) with TᵢTⱼ⁻¹ leaves its PMF unchanged; T is Shannon's \
    weighted sum of the maps. The second theorem states the condition for the maps alone, without \
    probabilities. No adversary or computational bound."

register_result "vigenere-perfect-secrecy" where
  title := "The Vigenère cipher is perfectly secret exactly when its keyword is as long as the \
    message"
  topic := "cryptography"
  sources := [
    { paper := StinsonPaterson2019,
      theorem := "Remark that the Vigenère Cipher is unconditionally secure on one block",
      locator := "4th edition, §3.1, p. 62" }
  ]
  theorems := [
    Cslib.Crypto.Protocols.PerfectSecrecy.vigenereScheme_ciphertextIndist,
    Cslib.Crypto.Protocols.PerfectSecrecy.vigenereScheme_perfectlySecret_iff]
  review := .agentReviewed
  reviewNote := "Agent source check (0 human reviews) by a separate-context Claude Opus 5.5 agent \
    started from the author's session, on 2026-12-23 UTC, PASS with notes, against the 4th \
    edition, §2.1.4 (p. 26), §3.1 (p. 62) and §3.3 (pp. 66–70) (agent review, not human review). \
    Its wording corrections to the scope and the module docstring were applied."
  scope := "For a finite additive commutative group G, messages Fin L → G and a uniformly random \
    keyword Fin p → G with p > 0, enciphering cᵢ = mᵢ + k (i mod p): every message has the same \
    ciphertext law when L ≤ p, and for nontrivial G the scheme is perfectly secret exactly when \
    L ≤ p. The book's remark is the case L = p over ℤ₂₆, with m for the keyword length. It gives \
    no proof, though the remark follows from Theorem 3.4 (pp. 68–69) with |K| = |P| = |C| = 26^m. \
    The converse, that perfect secrecy fails for p < L, is not stated in the book; it says in §3.1 \
    that the Vigenère, like the Shift and Substitution Ciphers, is not computationally secure \
    against a ciphertext-only attack given enough ciphertext. No adversary or computational \
    bound."

register_result "pure-cipher-leakage-maximum" where
  title := "The most a pure cipher can leak is reached, and it is perfectly secret exactly when it \
    has one residue class"
  topic := "cryptography"
  original := true
  sources := [
    { paper := Shannon1949Secrecy,
      theorem := "Residue classes, Theorem 3 and Theorem 11 (background)",
      locator := "§1, p. 659; §7, pp. 675–676; §12, p. 689" }
  ]
  theorems := [
    Cslib.Crypto.Protocols.PerfectSecrecy.exists_mutualInfo_jointDist_ofEquiv_eq,
    Cslib.Crypto.Protocols.PerfectSecrecy.perfectlySecret_ofEquiv_iff]
  scope := "For a pure family of distinct bijections T : K → (M ≃ C) on finite types with a \
    uniform key: some prior on messages makes I(M; C) equal log₂ of the number of residue \
    classes, the bound of EncScheme.mutualInfo_jointDist_ofEquiv_le; and the scheme is perfectly \
    secret exactly when there is one residue class. Shannon defines the classes and says a \
    cryptogram specifies only its class (p. 659), which gives the direction from one class to \
    perfect secrecy informally; he states neither result. Messages are a nonempty finite type. \
    No adversary or computational bound."
  review := .agentReviewed
  reviewNote := "Agent source check (0 human reviews) by a separate-context Claude Opus 5.5 \
    agent started from the author's session, on 2026-12-23 UTC, against Shannon 1949, §1, p. \
    659, §7, pp. 675–676 and §12, p. 689 (agent review, not human review): PASS with notes; the \
    informal direction from p. 659 and Theorem 11 were added to the entry."

register_result "vigenere-leakage" where
  title := "The Vigenère cipher leaks exactly the differences mᵢ₊ₚ - mᵢ"
  topic := "cryptography"
  original := true
  sources := [
    { paper := Shannon1949Secrecy,
      theorem := "Residue classes of the Caesar and Vigenère ciphers (background)",
      locator := "§1, p. 659; §7, p. 677" }
  ]
  theorems := [
    Cslib.Crypto.Protocols.PerfectSecrecy.vigenereScheme_mutualInfo,
    Cslib.Crypto.Protocols.PerfectSecrecy.vigenereScheme_mutualInfo_le,
    Cslib.Crypto.Protocols.PerfectSecrecy.vigenereScheme_mutualInfo_uniform,
    Cslib.Crypto.Protocols.PerfectSecrecy.caesar_mutualInfo,
    Cslib.Crypto.Protocols.PerfectSecrecy.caesar_mutualInfo_uniform]
  scope := "For a finite additive commutative group G, words Fin L → G, a uniformly random \
    keyword of length p > 0 and any prior on words: I(M; C) is the entropy of the differences \
    mᵢ₊ₚ - mᵢ (i < L - p), at most (L - p) log₂ |G| bits (L - p truncated at 0), with equality \
    for uniform words. For \
    L ≤ p there are no differences and it leaks nothing, which with \
    perfectlySecret_iff_mutualInfo_eq_zero gives the perfect secrecy of vigenereScheme. The \
    Caesar cipher is the case p = 1. Shannon says the residue class of the Vigenère of period d \
    with random key is the set of messages with the same differences of letters d apart, and for \
    the Caesar the first differences (p. 677), and that a cryptogram reveals only its class \
    (p. 659); he does not state the information identity or the bound. No adversary or \
    computational bound."
  review := .agentReviewed
  reviewNote := "Agent source check (0 human reviews) by a separate-context Claude Opus 5.5 \
    agent started from the author's session, on 2026-12-23 UTC, against Shannon 1949, §1, p. 659 \
    and §7, p. 677 (agent review, not human review): FAIL on attribution, since Shannon gives \
    these residue classes on p. 677; after he was credited, a delta re-check passed."

register_result "substitution-leaks-pattern" where
  title := "A uniformly random simple substitution leaks exactly the pattern of the message"
  topic := "cryptography"
  original := true
  sources := [
    { paper := Shannon1949Secrecy,
      theorem := "Residue class of simple substitution (background)",
      locator := "§1, p. 659; §7, p. 677" }
  ]
  theorems := [
    Cslib.Crypto.Protocols.PerfectSecrecy.substitutionCipher_mutualInfo,
    Cslib.Crypto.Protocols.PerfectSecrecy.substitutionCipher_mutualInfo_le,
    Cslib.Crypto.Protocols.PerfectSecrecy.exists_substitutionCipher_mutualInfo_eq]
  scope := "For substitutionCipher on words Fin L → α over a finite alphabet, with a uniformly \
    random permutation of α and any prior on words: I(M; C) is the entropy of the pattern of the \
    word (which positions carry the same letter), at most log₂ of the number of patterns that \
    words Fin L → α realize, and \
    for a nonempty alphabet some prior reaches that. Shannon says the residue class of simple \
    substitution with random key is the set of messages with the same pattern of letter \
    repetitions (p. 659), and that the pattern leaves precisely the information which is \
    cryptanalytically pertinent (p. 677); he does not state the information identity or the \
    bound. No adversary or computational bound."
  review := .agentReviewed
  reviewNote := "Agent source check (0 human reviews) by a separate-context Claude Opus 5.5 \
    agent started from the author's session, on 2026-12-23 UTC, against Shannon 1949, §1, p. 659 \
    and §7, p. 677 (agent review, not human review): PASS with notes; the p. 677 passage was \
    added and an unchecked attribution dropped, and a delta re-check passed."

register_result "permutation-cipher-leaks-letter-counts" where
  title := "A uniformly random Permutation Cipher leaks exactly the letter counts of the message"
  topic := "cryptography"
  original := true
  sources := [
    { paper := StinsonPaterson2019, theorem := "Cryptosystem 2.6 (background)",
      locator := "4th edition, §2.1.6, p. 33" },
    { paper := Shannon1949Secrecy,
      theorem := "Residue class of transposition; letter frequencies under transposition \
        (background)",
      locator := "§7, pp. 677–678; §15, p. 694; §23, p. 708" }
  ]
  theorems := [
    Cslib.Crypto.Protocols.PerfectSecrecy.transpositionScheme_mutualInfo,
    Cslib.Crypto.Protocols.PerfectSecrecy.transpositionScheme_mutualInfo_le,
    Cslib.Crypto.Protocols.PerfectSecrecy.transpositionScheme_mutualInfo_le_card,
    Cslib.Crypto.Protocols.PerfectSecrecy.exists_transpositionScheme_mutualInfo_eq]
  scope := "For words Fin L → α over a finite alphabet α : Type, with a uniformly random \
    permutation of the positions (the book's Permutation Cipher on one block of m = L letters \
    over ℤ₂₆, whose key law the book does not specify) and any prior on words: I(M; C) is the \
    entropy of the letter counts, at most |α| log₂ (L + 1) bits and at most log₂ of the number \
    of letter-count vectors that words Fin L → α realize, which some prior reaches for a nonempty \
    alphabet. Shannon says the \
    residue class of transposition of period d with random key is the arrangements that keep \
    each letter in its block and letters d apart at distance d, which on one block (L = d) are \
    all its rearrangements (p. 677), that a cryptogram leaves only its class (p. 678), and that \
    transposition keeps letter frequencies, which give no information about the key (pp. 694, \
    708). Neither source states the information identity or the bounds. No adversary or \
    computational bound."
  review := .agentReviewed
  reviewNote := "Agent source check (0 human reviews) by a separate-context Claude Opus 5.5 \
    agent started from the author's session, on 2026-12-23 UTC, against Stinson-Paterson, 4th \
    edition, §2.1.6, p. 33, and Shannon 1949, §7, pp. 677–678, §15, p. 694 and §23, p. 708 \
    (agent review, not human review): FAIL on attribution, since Shannon gives the residue class \
    and the frequency facts; after he was credited, two delta re-checks passed."

register_result "substituted-transposition-leaks-count-profile" where
  title := "A uniformly random substitution followed by a transposition leaks exactly the count \
    profile of the message"
  topic := "cryptography"
  original := true
  sources := [
    { paper := Shannon1949Secrecy,
      theorem := "Substitution followed by transposition as a product; substitution and \
        transposition commute; Theorem 2 (background)",
      locator := "§6, pp. 671–672; §7, p. 674" }
  ]
  theorems := [
    Cslib.Crypto.Protocols.PerfectSecrecy.substTranspositionScheme_mutualInfo,
    Cslib.Crypto.Protocols.PerfectSecrecy.substTranspositionScheme_mutualInfo_le,
    Cslib.Crypto.Protocols.PerfectSecrecy.exists_substTranspositionScheme_mutualInfo_eq]
  scope := "For words Fin L → α over a finite alphabet α : Type, enciphered as k ∘ m ∘ σ with k a \
    uniformly random permutation of α and σ an independent uniformly random permutation of the \
    positions, and any prior on words: I(M; C) is the entropy of the count profile (for each \
    n ≤ L, how many letters occur n times), at most log₂ of the number of count profiles that \
    words Fin L → α realize, which some prior reaches for a nonempty alphabet. Shannon gives a \
    substitution followed by a transposition as an example of product encipherment, which is \
    often used (p. 671), says substitution and transposition commute (p. 672) and that the \
    product of two commuting pure ciphers is pure (Theorem 2, p. 674), but does not give its \
    residue class, the information identity or the bound. No adversary or computational bound."
  review := .agentReviewed
  reviewNote := "Agent source check (0 human reviews) by a separate-context Claude Opus 5.5 \
    agent started from the author's session, on 2026-12-23 UTC, against Shannon 1949, §6, \
    pp. 671–672 and §7, p. 674 (agent review, not human review): PASS with notes; the background \
    passages were added and a paraphrase reworded, and a delta re-check passed."

register_result "periodic-cipher-leaks-column-pattern" where
  title := "A periodic cipher with independent uniformly random alphabets leaks exactly the column \
    pattern of the message"
  topic := "cryptography"
  original := true
  sources := [
    { paper := Shannon1949Secrecy,
      theorem := "Multiple mixed alphabet substitution; mixed alphabet Vigenère (background)",
      locator := "§4, item 8, p. 668; §7, p. 673; §15, p. 698" }
  ]
  theorems := [
    Cslib.Crypto.Protocols.PerfectSecrecy.periodicScheme_mutualInfo,
    Cslib.Crypto.Protocols.PerfectSecrecy.periodicScheme_mutualInfo_le,
    Cslib.Crypto.Protocols.PerfectSecrecy.exists_periodicScheme_mutualInfo_eq]
  scope := "For words Fin L → α over a finite alphabet, a period p > 0 and a key of p independent \
    uniformly random permutations of α, position i enciphered by the permutation of column \
    i mod p, and any prior on words: I(M; C) is the entropy of the column pattern (which \
    positions in the same column carry the same letter), at most log₂ of the number of column \
    patterns that words Fin L → α realize, which some prior reaches for a nonempty alphabet. \
    Shannon describes this cipher as a set of simple substitutions used in sequence (p. 668), \
    lists the mixed alphabet Vigenère with each key equally likely among the ciphers homogeneous \
    in the key (p. 673), and describes it as d alphabets mixed independently and used \
    sequentially (p. 698), but does not give its residue class, the information identity or the \
    bound. No adversary or computational bound."
  review := .agentReviewed
  reviewNote := "Agent source check (0 human reviews) by a separate-context Claude Opus 5.5 \
    agent started from the author's session, on 2026-12-23 UTC, against Shannon 1949, §4, \
    p. 668, §7, p. 673 and §15, p. 698 (agent review, not human review): PASS with notes; the \
    background passages were added and a paraphrase reworded, and a delta re-check passed."

register_result "key-equivocation-at-least-message-equivocation" where
  title := "Key equivocation is at least message equivocation: H(M | C) ≤ H(K | C)"
  topic := "cryptography"
  sources := [
    { paper := StinsonPaterson2019, theorem := "Exercise 3.14",
      locator := "4th edition, p. 81" }
  ]
  theorems := [
    Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme.msgEquivocation_le_keyEquivocation]
  review := .agentReviewed
  reviewNote := "Agent source check (0 human reviews) by a separate-context Claude Opus 5.5 \
    agent started from the author's session, on 2026-12-23 UTC, against the 4th edition, \
    Exercise 3.14, p. 81, with Definition 2.1 (p. 15), §3.3 (p. 64) and §3.5 (pp. 74–75) \
    (agent review, not human review): PASS with notes; the disclosure of decryption correct only \
    on the key support was added at its request."
  scope := "For any finite encryption scheme, with message, key and ciphertext sets finite, any \
    prior on messages independent of the key, encryption that may use fresh randomness, and \
    decryption correct only for keys of positive probability, the conditional entropy of the \
    message given the ciphertext is at most that of the key given the ciphertext. The exercise \
    states it for any cryptosystem in the book's sense, which encrypts deterministically and \
    requires every key to decrypt correctly. The difference is H(K | M, C) \
    (keyEquivocation_eq_add). No adversary or computational bound."
