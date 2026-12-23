/-
Copyright (c) 2026 Erik Demaine, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, Abdulrahman Diaa
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.MPC.CleveLowerBound
import CslibFrontier.Crypto.Protocols.MPC.CleveMultiparty
import CslibFrontier.Crypto.Protocols.MPC.CleveComputational

/-!
# Collected results: Cleve's coin-flipping lower bound (two-party, multiparty, and computational)
-/

register_result "cleve-two-party-coin-flip-lower-bound" where
  title := "Cleve's two-party finite-round fail-stop coin-flipping bias lower bound with \
    approximate honest agreement"
  topic := "cryptography"
  sources := [
    { paper := Cleve1986,
      theorem := "Section 2.2 quantitative bias lower bound (approximate honest agreement)",
      locator := "STOC '86 PDF (cleve1986.pdf, SHA-256 \
        a315426d7886853d204595a97028aa86b5e8d07c253401fcc083bbb8631ba3a4), Sections 2.1–2.2 \
        (pp. 364–367)" }
  ]
  theorems := [
    Cslib.Crypto.Protocols.MPC.CleveLowerBound.cleve_exists_biasing_abort,
    Cslib.Crypto.Protocols.MPC.CleveLowerBound.cleve_exists_half_biasing_abort,
    Cslib.Crypto.Protocols.MPC.CleveLowerBound.mpc_cleve_exists_biasing_abort,
    Cslib.Crypto.Protocols.MPC.CleveLowerBound.mpc_cleve_exists_half_biasing_abort
  ]
  corollaries := [
    Cslib.Crypto.Protocols.MPC.CleveLowerBound.cleve_zero_round_bound,
    Cslib.Crypto.Protocols.MPC.CleveLowerBound.not_exists_perfectly_fair_twoParty_coinFlip
  ]
  scope := "Information-theoretic finite-round two-party fail-stop coin-flipping lower bound \
    over TwoPartyCoinFlip r (with approximate honest agreement disagreeProb ≤ δ): proves an \
    explicit (1/2 - disagreeProb)/(2r + 1) bias against 1/2 (cleve_exists_half_biasing_abort) \
    and (min(p, 1 - p) - disagreeProb)/(2r + 1) bias relative to honestProb \
    (cleve_exists_biasing_abort), bridged to Cslib.Crypto.Protocols.MPC.Protocol 2 noOracleSpec \
    via causal PrefixBackup. For Cleve's computational PPT strategy certificates and asymptotic \
    impossibility, see cleve-computational-coin-flip-impossibility."

register_result "cleve-multiparty-coin-flip-lower-bound" where
  title := "Cleve's multiparty coalition reduction for fail-stop coin flipping (⌈m/2⌉ and n = 2t \
    corruptions)"
  topic := "cryptography"
  sources := [
    { paper := Cleve1986,
      theorem := "Section 3.2 coalition-partitioning reduction for ⌈s/2⌉ faulty processors",
      locator := "STOC '86 PDF (cleve1986.pdf, SHA-256 \
        a315426d7886853d204595a97028aa86b5e8d07c253401fcc083bbb8631ba3a4), Sections 3.1–3.2 \
        (pp. 367–368)" }
  ]
  theorems := [
    Cslib.Crypto.Protocols.MPC.CleveLowerBound.mpc_cleve_half_corrupt_bias,
    Cslib.Crypto.Protocols.MPC.CleveLowerBound.mpc_cleve_two_t_bias
  ]
  corollaries := [
    Cslib.Crypto.Protocols.MPC.CleveLowerBound.mpc_cleve_partition_bias,
    Cslib.Crypto.Protocols.MPC.CleveLowerBound.mpc_cleve_partition_half_bias
  ]
  scope := "Information-theoretic multiparty coalition-partitioning reduction over \
    Cslib.Crypto.Protocols.MPC.Protocol m noOracleSpec with QuitMsgs: partitions m ≥ 2 parties \
    into two balanced coalitions of size at most ⌈m/2⌉ (and specializes to n = 2t with t \
    corruptions) to lift the two-party fail-stop bias bound to multiparty schedules."

register_result "cleve-computational-coin-flip-impossibility" where
  title := "Cleve's computational impossibility of two-party and multiparty coin flipping against \
    PPT faulty processors"
  topic := "cryptography"
  sources := [
    { paper := Cleve1986,
      theorem := "Section 2.2 Theorem (two-party ε/(4r(n)+1) fail-stop bias and impossibility) and \
        Section 3.2 Theorem (multiparty ⌈s/2⌉-corruption impossibility)",
      locator := "STOC '86 PDF (cleve1986.pdf, SHA-256 \
        a315426d7886853d204595a97028aa86b5e8d07c253401fcc083bbb8631ba3a4), Sections 2.1–2.2 \
        (pp. 364–367) and Sections 3.1–3.2 (pp. 367–368)" }
  ]
  theorems := [
    Cslib.Crypto.Protocols.MPC.CleveLowerBound.cleve_twoParty_bias_lower_bound,
    Cslib.Crypto.Protocols.MPC.CleveLowerBound.cleve_twoParty_impossibility,
    Cslib.Crypto.Protocols.MPC.CleveLowerBound.isPPT_twoPartyOfMulti,
    Cslib.Crypto.Protocols.MPC.CleveLowerBound.cleve_multiparty_partition_bias,
    Cslib.Crypto.Protocols.MPC.CleveLowerBound.cleve_multiparty_half_impossibility,
    Cslib.Crypto.Protocols.MPC.CleveLowerBound.cleve_multiparty_two_t_impossibility
  ]
  scope := "Formalizes Cleve's computational interactive coin-flipping model (BitSelectionScheme \
    in CleveComputational/Basic.lean and MultiBitSelectionScheme m in CleveComputational.lean), \
    explicit uniform strict PPT aborting strategies cleveFaultyA and cleveFaultyB certified \
    directly from S.IsPPT (isPPT_cleveFaultyA, isPPT_cleveFaultyB in Basic.lean), quantitative \
    bias bounds (cleve_twoParty_bias_lower_bound, cleve_multiparty_partition_bias), and \
    asymptotic impossibility (cleve_twoParty_impossibility, cleve_multiparty_half_impossibility, \
    cleve_multiparty_two_t_impossibility). Security (BitSelectionScheme.IsSecure, \
    MultiBitSelectionScheme.IsCoalitionSecure) quantifies over all uniform strict PPT faulty \
    parties with polynomial-length advice, matching Cleve's security against arbitrary \
    polynomial-time faulty processors (Sections 2.1 and 3.1); the impossibility is witnessed by \
    the explicit fail-stop strategies cleveFaultyA and cleveFaultyB. Simplifications relative to \
    Cleve (STOC '86, cleve1986.pdf, pp. 364–369): (a) honest parties (BitSelectionScheme.IsPPT, \
    MultiBitSelectionScheme.IsPPT) and faulty parties are uniform strict PPT interactive \
    machines satisfying polynomially bounded per-round state growth and outgoing message lengths \
    across all incoming messages (state_growth: send state growth and message length ≤ g(n), \
    and recv state growth ≤ C·|msg| + g(n), certifying polynomial multi-round state via \
    execRounds_encState_length_le), and faulty parties receive \
    polynomial-length non-uniform advice (realizing the non-uniform step/trigger choice of \
    Cleve's proof via AbortAdvice of encoded length 2·target + 5), whereas Cleve models both \
    honest and faulty processors as non-uniform poly(n)-size circuit families (pp. 365, 367); \
    (b) in MultiBitSelectionScheme m, the party count m and per-round schedule roundSteps are \
    fixed across security parameters rather than growing polynomially as s(n) and c(n), yielding \
    denominator 4·r(n)·|roundSteps| + 1 instead of 4·r(n)·s(n)·c(n) + 1."
