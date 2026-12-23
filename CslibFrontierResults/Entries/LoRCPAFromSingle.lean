/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Computational.Encryption.LoRCPA.FromSingle

/-!
# Collected results: Multi-query left-or-right CPA security from single-challenge semantic security
-/

register_result "boneh-shoup-pke-lor-cpa-from-single" where
  title := "Single-challenge semantic security implies adaptive multi-query left-or-right CPA \
    security for public-key encryption"
  topic := "cryptography"
  sources := [
    { paper := BonehShoup2023,
      theorem := "Theorem 11.1",
      locator := "Version 0.6, Section 11.3.2, printed pp. 439–440; Attack Game 11.2 and \
        Definition 11.4, p. 439; cf. Attack Game 11.1 and Definition 11.2, Section 11.2, \
        pp. 436–437" }
  ]
  theorems := [
    Cslib.Crypto.Encryption.INDCPAOn.lorINDCPAOn,
    Cslib.Crypto.Encryption.INDCPAOf.lorINDCPAOf,
    Cslib.Crypto.Encryption.INDCPA.lorINDCPA,
    Cslib.Crypto.Encryption.WordINDCPA.wordLoRINDCPA,
    Cslib.Crypto.Encryption.advantage_lorGameOn_eq,
    Cslib.Crypto.Encryption.advantage_lorGameOn_eq_uniform
  ]
  scope := "For any public-key encryption algorithms (keyGen, encrypt) over message encoding \
    encMsg : Msg ↪ List Bool, polynomial-time challenge-pair admissibility predicate valid \
    (specialized to always-true in INDCPAOf.lorINDCPAOf and INDCPA.lorINDCPA, and to \
    m₀.length == m₁.length in WordINDCPA.wordLoRINDCPA), and unary polynomial-time query schedule \
    Q : ℕ → ℕ: if encrypt is uniform strict PPT (IsPPTOn (encKeyedInput encMsg) encBits) and \
    (keyGen, encrypt) satisfies single-challenge INDCPAOn valid encMsg against uniform strict-PPT \
    two-stage AdversaryOf programs, then it satisfies Q-query adaptive left-or-right security \
    LoRINDCPAOn valid encMsg ... Q against uniform strict-PPT stateful LoRAdversaryOf programs \
    (LoRAdversaryOf.IsPPT encMsg: uniform strict-PPT start, query, and guess stages with \
    bounded-prefix polynomial per-step state_growth in (n, transcriptPrefix k transcript) and \
    bounded-prefix polynomial msg_length_le in (n, state.length, transcriptPrefix k transcript)). \
    Key-generation efficiency and decryption correctness \
    remain separate properties, and no global ciphertext-length cap is assumed. In both games, \
    the challenger draws its randomness from keyGen and encrypt themselves while the adversary \
    uses its program's own coins (choose and guess in gameOn; start, query, and guess in \
    lorGameOn); both games use the two-world advantage \
    |Pr[W_0] - Pr[W_1]| (|Pr[game false = true] - Pr[game true = true]|, matching Boneh–Shoup's \
    SSadv and CPAadv directly); lorGameOn runs exactly Q n adaptive queries per execution (rather \
    than stopping early after at most Q n queries), and inadmissible queries are answered without \
    calling encrypt (returning false in gameOn and [] in lorStepOn). Quantitative \
    identities: lorToSingle samples its hybrid cut from Fin (dyadicSize (Q n)) via strict \
    fair-coin ProbComp.sampleDyadicIndex (Q n) (Q n < dyadicSize (Q n) ≤ 2 * (Q n + 1)), is \
    certified uniform strict PPT (isPPT_lorToSingle), and satisfies advantage_lorGameOn_eq with \
    exact factor dyadicSize (Q n); separately, for [NeZero (Q n)], advantage_lorGameOn_eq_uniform \
    gives the printed factor Q n against the uncertified uniform mixture of lorToSingleAt over \
    Fin (Q n)."
