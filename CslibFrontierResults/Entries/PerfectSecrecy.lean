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

/-!
# Perfect secrecy, and equivocation of encryption schemes, their products and weighted sums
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
