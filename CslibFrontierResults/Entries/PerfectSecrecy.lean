/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.PerfectSecrecy.Equivocation

/-!
# Key equivocation for deterministic encryption
-/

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
