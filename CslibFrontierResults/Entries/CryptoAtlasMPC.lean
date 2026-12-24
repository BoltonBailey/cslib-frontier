/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Computational.BellareMicaliOT.Concrete
import CslibFrontier.Crypto.Computational.ChouOrlandiOT.Security
import CslibFrontier.Crypto.Primitives.Garbling.FreeXOR.PrvSim
import CslibFrontier.Crypto.Protocols.CircuitPSI.Hybrid
import CslibFrontier.Crypto.Protocols.FNPPSI.Security
import CslibFrontier.Crypto.Protocols.MPC.BeaverSquaring
import CslibFrontier.Crypto.Protocols.MPC.Composition
import CslibFrontier.Crypto.Protocols.MPC.IKNP.Family
import CslibFrontier.Crypto.Protocols.MPC.PSM
import CslibFrontier.Crypto.Protocols.MPC.Replicated3PC.BatchVerify
import CslibFrontier.Crypto.Protocols.OPPRF.OKVS
import CslibFrontier.Crypto.Protocols.OPRF.Security
import CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Linear
import CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Robust
import CslibFrontier.Crypto.Protocols.VOLE.HigherDegreeCheck

/-!
# Collected results: Multi-party computation, OT, garbling, secret sharing, and VOLE atlas

Result registry entries covering semi-honest and active MPC protocols (composition, Beaver
squaring, replicated 3PC, PSM), oblivious transfer and IKNP OT extension, Free-XOR garbling,
Shamir secret sharing, arbitrary-degree QuickSilver VOLE checks, PSI, and OPRF/OPPRF.
-/

section
open Cslib.Crypto.Protocols.MPC

register_result "mpc-semi-honest-composition-and-ot14-completeness" where
  title := "Multi-party exact-PMF perfect semi-honest composition, proper-coalition randomized \
    wrapper, and proper-coalition OT₁⁴ completeness (unrestricted simulators)"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    PerfectSemiHonestPrivate.compose,
    PerfectSemiHonestPrivateProper.compose,
    perfectSemiHonestPrivate_randomizedWrapper,
    perfectSemiHonestPrivate_gmwOT14,
    perfectSemiHonestPrivateProper_gmwOT14Randomized
  ]
  scope := "Library-original formalization (motivated by Goldreich 2004 Sections 7.3.1, 7.3.4, \
    7.5.2.1, and 7.5.2.4, Theorems 7.3.3, 7.3.11, 7.5.7, and 7.5.12, Proposition 7.3.4, and \
    Equation 7.48, printed pp. 636-640, 648, 701-703, and 707 as background references, claiming \
    no source-endpoint coverage): proves k-ary subprotocol composition for m-party perfectly \
    semi-honest private protocols over exact PMF equality with unrestricted ProbComp simulators \
    (no PPT simulator certification; fixed-schedule PPT composition lives separately in \
    MPC.Composition.HybridPPT without full-coalition randomized reduction), reduces deterministic \
    m-party Boolean circuits to ideal 1-out-of-4 OT for all static coalitions \
    (perfectSemiHonestPrivate_gmwOT14), and reduces randomized functionalities and randomized \
    m-party Boolean circuits to deterministic ones and ideal 1-out-of-4 OT via shared coin \
    tossing for proper static coalitions I ≠ Finset.univ only (PerfectSemiHonestPrivateProper, \
    narrower than Goldreich Def. 7.5.1 and Thms. 7.5.7 / 7.5.12)."
  review := .recorded

register_result "beaver-squaring-triples-spdz-lifting-and-randbits" where
  title := "Beaver squaring triples, one-opening online squaring, and odd-prime random bits"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    BeaverSquaring.sum_beaverSquareShare_eq_sq,
    BeaverSquaring.perfectSemiHonestPrivateProper_beaverSquare,
    BeaverSquaring.secret_authSquareOnline_eq_sq,
    BeaverSquaring.probability_squareSacrificePairGame_le,
    BeaverSquaring.eval_randBitOfSquare_uniform
  ]
  scope := "Library-original formalization (motivated by Beaver 1991, Damgård–Pastro–Smart–\
    Zakarias 2012, and Damgård et al. 2013 as background references) of Beaver squaring pairs \
    (r, r²) over ZMod p: one-opening online squaring correctness and exact-PMF perfect \
    semi-honest privacy for proper coalitions (I ≠ Finset.univ) in the ideal-preprocessing \
    hybrid model with an unrestricted ProbComp simulator (no PPT certificate), SPDZ \
    authenticated squaring and standalone non-interactive algebraic-game pair-sacrifice \
    soundness (≤ 2 / q over prime ZMod q, without MACCheck composition or opening privacy), and \
    uniform random-bit generation from random nonzero squares (r ≠ 0) over odd prime fields \
    ZMod q (omitting the r = 0 abort/restart step)."
  review := .agentReviewed
  reviewNote := "Reviewed by reviewer-assure-d05 (Gemini separate-context agent check; 0 human \
    reviews; not human review) on 2026-12-23 at commit aac324fae6 of library-original (original := \
    true; no external source locators claimed) Beaver squaring, authenticated online squaring, \
    pair-sacrifice soundness (≤ 2 / q), and odd-prime random-bit theorems (all five registered \
    theorems) in CslibFrontier.Crypto.Protocols.MPC.BeaverSquaring. Title and scope accurately \
    disclose proper coalitions (I ≠ Finset.univ), unrestricted ProbComp simulation, and omitted r \
    = 0 restart."

register_result "replicated-3pc-active-opening-and-batch-mul-verify" where
  title := "Active 2-out-of-3 replicated secret-sharing opening and batched multiplication verify"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Replicated3PC.rss3OpenVerifyActive_sound,
    Replicated3PC.rss3OpenVerifyActive_detect,
    Replicated3PC.mulErr_rss3MulActive,
    Replicated3PC.dotErr_rss3DotProdActive,
    Replicated3PC.batchMulVerify_complete,
    Replicated3PC.batchMulVerifyActive_sound_le,
    Replicated3PC.batchMulVerify_private
  ]
  scope := "Library-original standalone algebraic and exact-PMF active-security primitives for \
    3-party 2-out-of-3 replicated secret sharing (motivated by Furukawa et al. 2017, Araki et \
    al. 2017, and Chida et al. 2018): deterministic aborting share-opening detection against \
    any single actively corrupted party, exact additive-error extraction for 1-round \
    multiplication and dot products, and post-execution batched multiplication verification \
    over a finite field F ([Field F] [Fintype F]) with explicit random challenge vector \
    r : Fin M → F (not derived from coin-flipping or a PRG), achieving perfect completeness, \
    active-opening soundness ≤ 1 / |F|, and perfect transcript privacy. Standalone 1-corrupted \
    active simulation with abort lives in Replicated3PC.Malicious."
  review := .agentReviewed
  reviewNote := "Reviewed by reviewer-assure-d05 (Gemini separate-context agent check; 0 human \
    reviews; not human review) on 2026-12-23 at commit aac324fae6 of library-original (original := \
    true; no external source locators claimed) 2-out-of-3 replicated secret-sharing active opening \
    detection, error extraction, and batched multiplication verification theorems (all seven \
    registered theorems) in CslibFrontier.Crypto.Protocols.MPC.Replicated3PC.BatchVerify. Title \
    and scope accurately disclose explicit uniform challenge vector r and ≤ 1 / |F| active-opening \
    soundness."

register_result "fkn-private-simultaneous-messages-and-barrington-nc1" where
  title := "Feige–Kilian–Naor private simultaneous messages and Kilian-randomized NC¹ PSM"
  topic := "cryptography"
  sources := [
    { paper := FeigeKilianNaor1994, theorem := unverified, locator := unverified },
    { paper := Barrington1989, theorem := unverified, locator := unverified },
    { paper := IshaiKushilevitz1997, theorem := unverified, locator := unverified }
  ]
  theorems := [
    fknAddPSM_correct,
    fknAddPSM_private,
    fknEqPSM_correct,
    fknEqPSM_private,
    fknTruthTablePSM_correct,
    fknTruthTablePSM_private,
    kilianMonoidPSM_correct,
    kilianMonoidPSM_private,
    barrington_nc1_psm
  ]
  scope := "Formalizes the non-interactive multiparty PSM model, exact correctness and perfect \
    privacy of FKN additive, equality, and truth-table PSM protocols, Kilian group randomization \
    of MonoidPrograms, and polynomial-length PSM protocols for NC 1 via Barrington's S₅ \
    theorem. General deterministic BranchingProgram DAGs from Ishai–Kushilevitz (1997) are not \
    formalized here (only MonoidProgram / S₅ via Barrington)."
  review := .recorded

register_result "iknp-oblivious-transfer-extension-semi-honest" where
  title := "Semi-honest IKNP oblivious-transfer extension from correlation robustness"
  topic := "cryptography"
  sources := [
    { paper := IshaiKilianNissimPetrank2003,
      theorem := "Section 3.1 Claims and Section 5 (semi-honest ideal-batchOTSpec extension)",
      locator := "CRYPTO 2003 (LNCS 2729), Sections 3.1 & 5, pp. 152–154 & 157" }
  ]
  theorems := [
    isPPT_iknpSenderSim,
    isPPT_iknpReceiverSim,
    isPPT_iknpReceiverToCR,
    Cslib.Crypto.CorrelationRobust.iknpSemiHonestSecure
  ]
  scope := "Asymptotic uniform strict-PPT semi-honest security (ProtocolFamily.SemiHonestSecure \
    against corrupted sender {0} and corrupted receiver {1}) of the IKNP bit-transfer extension \
    family iknpFamily hash m in the ideal batchOTSpec hybrid model (n base transfers of \
    (m n)-bit strings extending to m n bit transfers, ℓ = 1, for any PolynomiallyBounded m) \
    under standard CorrelationRobust hash, with certified PPT simulators and reduction \
    (perfect sender simulation; exact game equality to CorrelationRobust against receiver). \
    Static single-party semi-honest corruption only; malicious security (Theorems 2–3) and \
    OT-hybrid composition remain open."
  review := .recorded

end

section
open Cslib.Crypto.BellareMicaliOT

register_result "bellare-micali-ot-concrete-finite-control-bounds" where
  title := "Concrete finite-control security bounds and refutations for Bellare–Micali OT"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    bmOTSemiHonestSender_indistinguishableWithin_of_ddh,
    bmOTSemiHonestSender_indistinguishableWithinUpTo_of_ddh,
    bmOTSemiHonestSenderSecure_of_ddhControlWithin,
    bmOTMaliciousBothMessages_succWithin_of_wordCDH,
    bmOTMaliciousBothMessages_succWithin_of_cdh,
    bmOTMaliciousBothMessages_succWithinUpTo_of_wordCDH,
    bmOTMaliciousBothMessages_succWithinUpTo_of_cdh,
    bmOTMaliciousBothMessagesSecure_of_wordCDHControlWithin,
    bmOTMaliciousBothMessagesSecure_of_cdhControlWithin,
    not_bmOTMaliciousBothMessages_succWithin_const,
    not_bmOTSemiHonestSender_indistinguishableWithin_const
  ]
  corollaries := [
    exists_withinDDHControl_bmOTSemiHonestToDDHDistinguisher,
    exists_withinWordCDHControl_bmOTMaliciousToWordCDHAdversary,
    exists_withinCDHControl_bmOTMalicious
  ]
  scope := "Library-original standalone concrete finite-control (ControlProfile / \
    StageControlBudgets) security reductions with explicit wrapper resource formulas and F-only \
    existential glue constants in Prop (hoisted before setup, maxLen, and ε), asymptotic \
    recoveries, and fixed-group zero-key/zero-CRS tightness refutations for word-level CRS \
    Bellare–Micali 1-out-of-2 OT with independent per-branch sender exponents (r₀, r₁) (inspired \
    by Bellare–Micali CRYPTO 1989): semi-honest sender privacy from DDH (with 5 / 2 ^ n fair-coin \
    slack) and malicious-receiver simultaneous-recovery security for independent uniform random \
    group-element messages from CDH/WordCDH (with expected inverse-order slack plus 8 / 2 ^ n \
    fair-coin slack; full malicious-receiver simulation for arbitrary chosen messages is not \
    proved). Primary asymptotic security theorems live in BellareMicaliOT.Security \
    (DDH.bmOTSemiHonestSenderSecure and CDH.bmOTMaliciousBothRandomMessagesSecure)."
  review := .agentReviewed
  reviewNote := "Reviewed by reviewer-assure-d05 (Gemini separate-context agent check; 0 human \
    reviews; not human review) on 2026-12-23 at commit aac324fae6 of library-original (original := \
    true; no external source locators claimed) concrete finite-control Bellare–Micali 1-out-of-2 \
    OT security reductions and fixed-group tightness refutations (all eleven registered theorems) \
    in CslibFrontier.Crypto.Computational.BellareMicaliOT.Concrete. Title and scope accurately \
    disclose finite-control resource profiles, fair-coin slacks, and random-message scope."

end

section
open Cslib.Crypto.DecodablePrimeOrderGroupFamily

register_result "chou-orlandi-ot-rom-sender-privacy-from-cdh" where
  title := "Single-instance, Bool-output, PPT-sampled-input ROM sender privacy for Chou–Orlandi \
    OT from CDH and DDH"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    advantage_coSenderReal_coSenderIdeal_le,
    CDH.coSenderPrivacy,
    DDH.coSenderPrivacy
  ]
  corollaries := [
    isOraclePPTOn_coSim,
    isPPTOn_coToSqDH
  ]
  scope := "Library-original standalone word-level ROM sender-privacy formalization (inspired \
    by Chou–Orlandi 2015, without cited-paper locator claims): proves single-instance, \
    Bool-output, PPT-sampled-input static non-UC ROM sender privacy (COSenderPrivacy) under \
    uniform CDH and under uniform DDH (additionally assuming negligible 1 / m n with \
    0 < m n ≤ F.order d), certifying both coSim and coToSqDH. Explicit scope restrictions in \
    COSenderPrivacy: (1) malicious receiver R outputs a single Bool with no auxiliary input z \
    and no separate joint (m₀, m₁) post-distinguisher D, so folding any distinguisher D into R \
    places ∃ sim after D (rather than ∀ R, ∃ sim, ∀ D over a List Bool view, even though coSim \
    is a universal black-box simulator); (2) message-pair samplers gen are restricted to uniform \
    strict-PPT samplers (IsPPTOn (encProd encUnary F.encDesc) (encProd encBits encBits)), used \
    by isPPTOn_coToSqDH for the uniform CDH reduction; (3) coSenderEncOracle hashes k_i alone \
    rather than (A, B, k_i). Both asymptotic theorems assume a polynomially bounded descBound \
    bounding (F.encDesc d).length on setup support and unary-polytime msgLen \
    (ComputableInPolyTime msgLen encUnary encUnary)."
  review := .recorded

end

register_result "freexor-garbling-prv-sim-from-ccr" where
  title := "Free-XOR circuit garbling achieves prv.sim privacy from circular correlation robustness"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.CircularCorrelationRobust.negligible_prvSimAdvantage_freeXOR,
    Cslib.Crypto.CircularCorrelationRobust.prvSim_freeXOR
  ]
  scope := "Library-original asymptotic simulation-privacy theorem under standard \
    CircularCorrelationRobust (Zahur–Rosulek–Evans 2015 Definition 1) and standard \
    Garbling.Scheme.PrvSimSecure (Bellare–Hoang–Rogaway 2012 §3.4 / Fig. 5): proves that \
    FreeXOR.scheme hash achieves uniform strict-PPT prv.sim security over side-information \
    phiXor (with explicit universal PPT simulator simWord hash), distinct from \
    Choi–Katz–Kumaresan–Zhou (2012) Theorem 3 (dual-key Definition 4 with 2PC) and \
    Kolesnikov–Schneider (2008) in the ROM (obliviousness and validity are not treated here)."
  review := .agentReviewed
  reviewNote := "Reviewed by reviewer-assure-d05 (Gemini separate-context agent check; 0 human \
    reviews; not human review) on 2026-12-23 at commit aac324fae6 of library-original (original := \
    true; no external source locators claimed) Free-XOR circuit-garbling prv.sim \
    simulation-privacy theorems (negligible_prvSimAdvantage_freeXOR, prvSim_freeXOR) in \
    CslibFrontier.Crypto.Primitives.Garbling.FreeXOR.PrvSim. Title and scope accurately state \
    uniform strict-PPT prv.sim security over phiXor from CircularCorrelationRobust."

section
open Cslib.Crypto.Protocols.SecretSharing.Shamir

register_result "shamir-secret-sharing-homomorphisms-and-marginal-uniformity" where
  title := "Shamir secret-sharing linear/multiplicative homomorphisms and marginal uniformity"
  topic := "cryptography"
  sources := [
    { paper := Shamir1979, theorem := unverified, locator := unverified },
    { paper := BenOrGoldwasserWigderson1988, theorem := unverified, locator := unverified },
    { paper := AsharovLindell2017, theorem := "Claim 3.2", locator := "Section 3.2" }
  ]
  theorems := [
    reconstruct_share_add,
    reconstruct_share_smul,
    reconstruct_share_sum,
    reconstruct_mul_share_eq_mul,
    uniformOfFintype_map_restrict_share
  ]
  scope := "Extends Shamir (t, n) secret sharing over finite fields with linear reconstruction \
    homomorphisms, the degree-2t multiplicative property reconstruct_mul_share_eq_mul (under \
    the threshold hypothesis 2 * params.threshold < Fintype.card Party, i.e., 2 * t < n), and \
    exact marginal uniformity of share vectors restricted to any unauthorized coalition \
    (|I| ≤ t)."
  review := .recorded

register_result "shamir-robust-reconstruction-and-welch-berlekamp" where
  title := "Robust Shamir secret reconstruction via noncomputable Reed-Solomon Welch-Berlekamp \
    key-equation decoding"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    mem_reedSolomon_iff_exists_share,
    hammingDist_share_ge,
    robustReconstruct_share_eq_some,
    robustReconstruct_eq_some_iff,
    keyEquation_div_eq
  ]
  scope := "Library-original formalization (motivated by Shamir 1979, Reed-Solomon 1960, \
    Welch-Berlekamp 1986, and Ben-Or-Goldwasser-Wigderson 1988 as background references, claiming \
    no source-endpoint or polynomial-time runtime coverage): identifies Shamir (t, n) sharings \
    with Reed-Solomon codewords of minimum Hamming distance n - t, proves the Welch-Berlekamp \
    key-equation division identity (keyEquation_div_eq) for arbitrary nonzero error locators \
    (E, Q), and proves exact secret recovery and iff characterization of the noncomputable \
    decoder robustReconstruct (wrapping Cslib.Code.berlekampWelch, which selects a key-equation \
    solution via Classical.choose with no executable solver or runtime bound) under up to e \
    active corruptions whenever 2 * e + t < n (specializing to the BGW threshold n ≥ 3t + 1 \
    at e = t)."
  review := .recorded

end

section
open Cslib.Crypto.Protocols.VOLE

register_result "quicksilver-higher-degree-vole-checks" where
  title := "Arbitrary-degree QuickSilver VOLE polynomial checks, full-view simulation, and \
    batching soundness"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    qsMaskedCheck_complete,
    qsMaskedCheckView_eq_simulate,
    qsMaskedCheckReceiverView_eq_simulate,
    toOuterMeasure_qsCheck_le,
    toOuterMeasure_qsHomogScalarBatch_le,
    toOuterMeasure_qsHomogLinearBatch_le
  ]
  scope := "Library-original finite-field / commutative-ring formalization (motivated by \
    Yang–Sarkar–Weng–Wang 2021 §§3.2 & 5 Fig. 6 / Theorem 3, Baum et al. 2023 ePrint Appendix \
    B.1 p. 46, and Baum et al. 2023 FAEST §2.3.2) of degree-d QuickSilver VOLE polynomial \
    constraint checks for arbitrary d ≥ 1: completeness, single-execution cached ideal-world \
    exact full-view simulation equalities for honest and role-local adaptive receivers using \
    (d - 1) VOLE masks (straight-line witness-free simulator with uncertified efficiency; no \
    reset, concurrent, VOLE-in-the-head, plain-model, or malicious-verifier ZK claim), and \
    unconditional soundness bounds d / |F|, t / |F| + d / |C| (scalar-power batching), and \
    1 / |F| + (1 - 1 / |F|) * (d / |C|) (independent linear batching). Conditional ACT V1 / \
    Fiat–Shamir ROM steps are excluded."
  review := .recorded

end

register_result "fnp-psi-word-level-client-privacy-from-paillier" where
  title := "Certified word-level client-message privacy for FNP PSI under Paillier IND-CPA/DCR"
  topic := "cryptography"
  sources := [
    { paper := FreedmanNissimPinkas2004, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Crypto.Protocols.FNPPSI.isPPTOn_fnpWordClientMsg,
    Cslib.Crypto.Protocols.FNPPSI.isPPT_fnpWordHybridAdversary,
    Cslib.Crypto.Protocols.FNPPSI.advantage_fnpWordClientGame_eq,
    Cslib.Crypto.Protocols.FNPPSI.INDCPAOn.fnpWordClientPrivate,
    Cslib.Crypto.Protocols.FNPPSI.DCR.fnpWordClientPrivate
  ]
  scope := "Certifies strict-PPT word-level Paillier encryption (Katz–Lindell Construction 15.11 \
    and Theorem 15.13) of root-polynomial coefficients for Freedman–Nissim–Pinkas PSI and \
    proves a tight zero-approximation-error dyadic-slot hybrid reduction yielding \
    client-message privacy only (IND-CPA game of Boneh–Shoup §11.2, pp. 436–437, for a unary \
    polytime client set-size schedule nX; server privacy, malicious security, and full \
    two-party protocol security remain open) under Paillier IND-CPA and DCR (with \
    DCR.fnpWordClientPrivate inheriting the prime-size hypothesis hsize on gen)."
  review := .recorded

register_result "circuit-psi-semi-honest-opprf-eq-hybrid" where
  title := "Concrete semi-honest Circuit-PSI correctness and simulation bounds in the \
    seed-leaking (F_OPPRF, F_EQ)-hybrid model (unrestricted simulators)"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.Protocols.CircuitPSI.circuitPSIHybrid_sender_closeTo_sim,
    Cslib.Crypto.Protocols.CircuitPSI.circuitPSIHybrid_correct_closeTo,
    Cslib.Crypto.Protocols.CircuitPSI.circuitPSIHybrid_receiver_closeTo_sim
  ]
  scope := "Library-original formalization (motivated by Rindal–Schoppmann 2021, claiming no \
    correspondence to a numbered theorem) of two-party Circuit-PSI with stash-0 Cuckoo hashing \
    and simple-hash sender expansion in the ideal (F_OPPRF, F_EQ)-hybrid model, proving \
    statistical CloseTo correctness, sender privacy, and receiver privacy bounds against \
    arbitrary computationally unbounded distinguishers via non-PPT PMF simulators. Both parties \
    receive explicit shared-seed leakage seed : CSeed; bounds assume recvIn.Nodup, \
    recvIn.length ≤ S.maxItems, and seed-level query-key injectivity error keyCollErr, and \
    idealOpprfDist models independent uniform unprogrammed answers across bins (consistent on \
    repeated unprogrammed queries only when receiver bin query keys are injective)."
  review := .recorded

register_result "dh-oprf-rom-pseudorandomness-from-cdh" where
  title := "Standalone non-interactive ROM PRF security of 2HashDH F'(k, x) = H'(x, k • H(x)) \
    (with and without public key, underlying OPRF1/OPRF2) from CDH and OPRF2 deviating-sender \
    bound"
  topic := "cryptography"
  sources := [
    { paper := BonehShoup2023, theorem := "Equation (11.21) and Exercise 11.3",
      locator := "Section 11.6.3, printed pp. 454-456 & 458" }
  ]
  theorems := [
    Cslib.Crypto.Protocols.OPRF.isPPTOn_oprfToCDHWord,
    Cslib.Crypto.Protocols.OPRF.WordCDH.oprfWordPRF,
    Cslib.Crypto.Protocols.OPRF.CDH.oprfWordPRF,
    Cslib.Crypto.Protocols.OPRF.closeTo_oprf2_deviating_sender_rom_eval
  ]
  scope := "Certifies a uniform strict-PPT ROM reduction for standalone non-interactive PRF \
    security (OPRFWordPRF) of F'(k, x) = H'(x, k • H(x)) to standard WordCDH (over any \
    PrimeOrderGroupFamily) and CDH (over a DecodablePrimeOrderGroupFamily), both without public \
    key (includePK = false, still keyed by kp.secretKey, for OPRF1) and with public key \
    pk = k • g (includePK = true, for OPRF2), assuming unary-polytime outLen \
    (ComputableInPolyTime outLen encUnary encUnary) and polynomially bounded (F.encDesc d).length \
    on setup support. OPRFOp exposes only .hashIn (H), .hashOut (H'), and .eval (returning \
    H'(x, k • H(x)) in real vs. independent R(x) in ideal): there is no interactive OPRF1/OPRF2 \
    protocol execution, no blind-evaluation oracle v ↦ k • v, no exposed intermediate unblinded \
    element k • H(x), and no receiver privacy or malicious-receiver OPRF security (interactive \
    blinding/evaluation/unblinding and receiver blindness live separately in OPRF/Scheme.lean, \
    and algebraic/PMF blinding laws are registered in oprf-dh-blinding-laws). Both real and ideal \
    handlers sample H via oprfSampleGroupWord using approximate fair-coin F.sampleExp n d \
    (within 1 / 2 ^ n of uniform). Also proves closeTo_oprf2_deviating_sender_rom_eval: assuming \
    a deterministic deviation dev : F.Carrier d → F.Carrier d with everywhere-nonzero \
    hdev : ∀ v, dev v ≠ 0 and a pre-v fixed H' cache (non-adaptive; no post-v adaptive queries), \
    bounds only the marginal output H'(x, uWord) (dropping v and the updated RO state) within \
    cache.length / (F.order d - 1) + 2 / 2 ^ n of BitString.uniformList outLen."
  review := .recorded

register_result "okvs-opprf-table-layer-ideal-oprf-hybrid" where
  title := "Concrete programmed-query OKVS-based OPPRF table-layer correctness and key-leaking \
    simulation in the ideal-OPRF hybrid model (unrestricted simulator)"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.Protocols.OPPRF.idealOPRFTableDist_eval_correct_le,
    Cslib.Crypto.Protocols.OPPRF.idealOPRFTableDist_programmed_sender_privacy_closeTo_sim,
    Cslib.Crypto.Protocols.OPPRF.idealOPRFTableDist_unqueried_closeTo_uniform
  ]
  scope := "Library-original formalization (motivated by Garimella et al. 2021 and \
    Rindal–Schoppmann 2021, claiming no correspondence to a numbered statement) of the static \
    programmed-query multi-column OKVS table layer of an OPPRF over any seeded fallible linear \
    OKVS O in the ideal-OPRF hybrid model (aborting on encoder failure). Assumes \
    Function.Injective keys and fixed padQ on queried programmed keys Q, proving evaluation \
    correctness within failure probability O.failBound, O.failBound-close simulated sender \
    privacy via noncomputable idealOPRFReceiverSim (receiving |Q| and keys '' Q), and \
    O.failBound-close uniformity of the encoded table when Q = ∅ (unprogrammed-key output \
    uniformity and mixed-query privacy are out of scope)."
  review := .recorded
