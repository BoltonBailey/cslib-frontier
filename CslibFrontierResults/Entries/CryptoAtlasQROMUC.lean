/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.Quantum.KeyLowerBound
import CslibFrontier.Crypto.Protocols.Quantum.OneTimePad
import CslibFrontier.Crypto.Protocols.UC.AdaptiveComposition
import CslibFrontier.Crypto.Protocols.UC.AdaptiveToStatic
import CslibFrontier.Crypto.Protocols.UC.AdaptiveToStaticSeparation
import CslibFrontier.Crypto.Protocols.UC.Constructions.CRSCommitment.Realize
import CslibFrontier.Crypto.Protocols.UC.Constructions.DolevStrong.Realize
import CslibFrontier.Crypto.Protocols.UC.Constructions.JointStateSignature.Realize
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.Compose
import CslibFrontier.Crypto.Protocols.UC.Constructions.ROCommitment
import CslibFrontier.Crypto.Protocols.UC.Constructions.StringOT.Realize
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCObliviousTransfer.Realize
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCPKE.Realize
import CslibFrontier.Crypto.Quantum.QROM.AdaptiveReprogram
import CslibFrontier.Crypto.Quantum.QROM.BcsQrom
import CslibFrontier.Crypto.Quantum.QROM.CollisionQrom
import CslibFrontier.Crypto.Quantum.QROM.CompressedOracle
import CslibFrontier.Crypto.Quantum.QROM.CompressedOracleMulti
import CslibFrontier.Crypto.Quantum.QROM.FiatShamirQrom
import CslibFrontier.Crypto.Quantum.QROM.MerkleQrom
import CslibFrontier.Crypto.Quantum.QROM.PreimageQrom

/-!
# Collected results: QROM, quantum cryptography, and Universal Composability atlas

Result registry entries covering Zhandry's compressed standard oracle, QROM collision, preimage,
Fiat–Shamir, and BCS soundness bounds, library-original QROM Merkle-binding and online
non-query-adaptive two-stage / proof-reply-adaptive multi-proof reprogramming bounds, quantum
one-time pad and private-quantum-channel key-entropy lower bounds, and library-original Universal
Composability call-bounded snapshot-model composition, adaptive/static relations, and static
protocol realizations and emulations.
-/

section
open Cslib.Crypto.QROM

register_result "zhandry-compressed-standard-oracle-equivalence" where
  title := "Zhandry's compressed standard oracle equivalence, support bound, and transition norm"
  topic := "cryptography"
  sources := [
    { paper := CFHL2021,
      theorem := "Sections 4.1 & 4.3, Lemma 5.6, Remark 5.8, and Theorem 5.17 (k = 1)",
      locator := "arXiv:2010.11658v4, Sections 4.1, 4.3, 5.1, and 5.2.1, printed pp. 9, 11, \
        14–15, 17 (PDF pp. 9, 11, 14–15, 17)" }
  ]
  theorems := [
    stdJointRun_eq_decompAll_compJointRun,
    measureProb_compJointRun_adv_eq_expect,
    compJointRun_support_card_le,
    compJointOracle_transition_norm_le,
    norm_projDB_compJointRun_le
  ]
  scope := "Proves exact unitary equivalence between purified standard and compressed oracle \
    executions for finite additive ranges equipped with a symmetric orthonormal character basis \
    (`QromRange Y`, e.g., `BitString` or `ZMod`), adversary output-distribution invariance, \
    database support size `≤ t`, and per-query transition and bad-database projection norm bounds. \
    Originating compressed-oracle framework: Zhandry CRYPTO 2019 (ePrint 2018/276, Section 3 \
    Lemma 4, pp. 12–16, and Section 4.3 Theorem 3, p. 19, for `{0,1}^m → {0,1}^n` XOR oracles; \
    kept in `scope` as historical credit). Specializes `CFHL2021` Theorem 5.17 to \
    sequential single-query (`k = 1`) `QuantumOracleAlg` adversaries (purely unitary with fixed \
    query count, table-independent step isometries, and a single final computational-basis \
    measurement; no intermediate measurements, parallel queries, or oracle-dependent quantum \
    advice), uses an explicit `QromRange Y` witness rather than invoking Pontryagin duality, and \
    obtains tighter single-slot transition constant `6` vs. `CFHL2021` eq. (8)'s `10` (p. 12)."
  review := .agentReviewed
  reviewNote := "Independent non-author agent audit at commit ae3f2055fa on 2026-12-23 by \
    Gemini (separate-context audit, reviewer-gemini-pr21495, @SamuelSchlesinger; 0 human \
    reviews, not human review; 6-point check on \
    https://github.com/cslib-community/cslib-frontier/pull/21495) against CFHL2021 \
    (https://arxiv.org/pdf/2010.11658v4.pdf, 33 pp., SHA-256 \
    56d61bc03606feec8d76ec0ee65f1ea3d63e975a1ef4007cf8daeff23efa3fb1: Section 4.1 p. 9, \
    Section 4.3 p. 11, Section 5.1 Lemma 5.6 & Remark 5.8 pp. 14–15, Section 5.2.1 Theorem \
    5.17 p. 17; printed = PDF pp.). Checked all five CompressedOracle theorems and sequential \
    k = 1 QuantumOracleAlg scope."

register_result "zhandry-compressed-oracle-multi-slot-recording-lemma" where
  title := "Multi-slot purified oracle decompression unitaries and Zhandry's recording lemma"
  topic := "cryptography"
  sources := [
    { paper := CFHL2021,
      theorem := "Lemma 4.1, Corollary 4.2 (ℓ = 1), and Section 4.3 (Comp unitary extension)",
      locator := "arXiv:2010.11658v4, Sections 4.2–4.3, printed pp. 10–11 (PDF pp. 10–11)" }
  ]
  theorems := [
    decompAll_involutive,
    decompAll_comm_projAdv,
    norm_proj_eq_some_decompSlot_le,
    norm_mismatch_decompAll_le,
    liftAdv_decompAll_comm
  ]
  scope := "Lifts the single-slot compression involution `localDecomp` on `Option Y` directly to \
    the multi-slot database register `OracleDB ι Y = ι → Option Y` (unitarily equivalent to \
    `CFHL2021` Section 4.3's `Comp` on `ℂ[Ȳ]`; originating framework: Zhandry CRYPTO 2019, \
    ePrint 2018/276 Section 3 pp. 13–15 and Section 3.1 Lemma 5 p. 16 / Appendix B.3 pp. 33–35, \
    kept in `scope` as historical credit), proving involutivity and commutativity of `decompAll` \
    with adversary operators and adversary-register projections, the dual single-slot recording \
    lemma, and the single-slot (`ℓ = 1`) mismatch recording bound \
    `‖P_{D (slotOf a) ≠ some (valOf a)} (decompAll φ)‖ ≤ √(2 / |Y|) * ‖φ‖` (direct mismatch \
    amplitude bound on `{D (slotOf a) = some (valOf a)}`-supported states rather than `CFHL2021` \
    Lemma 4.1's `ℓ`-slot projection-difference bound `√(ℓ / |Y|)`)."
  review := .agentReviewed
  reviewNote := "Independent non-author agent audit at commit ae3f2055fa on 2026-12-23 by \
    Gemini (separate-context audit, reviewer-gemini-pr21495, @SamuelSchlesinger; 0 human \
    reviews, not human review; 6-point check on \
    https://github.com/cslib-community/cslib-frontier/pull/21495) against CFHL2021 \
    (https://arxiv.org/pdf/2010.11658v4.pdf, 33 pp., SHA-256 \
    56d61bc03606feec8d76ec0ee65f1ea3d63e975a1ef4007cf8daeff23efa3fb1: Section 4.2 Lemma 4.1 & \
    Corollary 4.2 p. 10, Section 4.3 Comp extension p. 11; printed = PDF pp.). Checked all five \
    CompressedOracleMulti theorems and single-slot ℓ = 1 mismatch scope."

register_result "qrom-collision-resistance-cubic-bound" where
  title := "QROM O(q³/N) collision-resistance bound via Zhandry's compressed oracle"
  topic := "cryptography"
  sources := [
    { paper := CFHL2021,
      theorem := "Example 5.28 and Theorem 5.29 (k = 1)",
      locator := "arXiv:2010.11658v4, Section 5.2.3, printed pp. 20–21 (PDF pp. 20–21)" }
  ]
  theorems := [
    qrom_collision_bound,
    qrom_collision_bound_cubic
  ]
  scope := "Proves that any `q`-query `QuantumOracleAlg` (purely unitary sequential single-query \
    algorithm with `k = 1`, fixed query count `q`, additive oracle `addStep`, finite domain `ι`, \
    finite `[AddCommGroup Y]` equipped with explicit character-basis witness `(R : QromRange Y)`, \
    `‖A.init‖ ≤ 1`, and a single final measurement) finds a collision `x₁ ≠ x₂`, `H x₁ = H x₂` \
    with probability at most `6 * (q * √q + 2)² / |Y| ≤ (12 * q³ + 48) / |Y|`. Avoids the `+1` \
    readout query and achieves tighter explicit constants than `CFHL2021` Theorem 5.29 (`k = 1`, \
    `(2(q + 1)e √(10(q + 1)/|Y|) + √(2/|Y|))²`); originating compressed-oracle bound: Zhandry \
    CRYPTO 2019 (ePrint 2018/276, Section 4.2 Theorem 2 and Corollary 2, pp. 18–19; kept in \
    `scope` as historical credit); matching `O(|Y|^{1/3})` quantum collision-finding algorithm: \
    Brassard–Høyer–Tapp 1998."
  review := .agentReviewed
  reviewNote := "Independent non-author agent audit at commit ae3f2055fa on 2026-12-23 by \
    Gemini (separate-context audit, reviewer-gemini-pr21495, @SamuelSchlesinger; 0 human \
    reviews, not human review; 6-point check on \
    https://github.com/cslib-community/cslib-frontier/pull/21495) against CFHL2021 \
    (https://arxiv.org/pdf/2010.11658v4.pdf, 33 pp., SHA-256 \
    56d61bc03606feec8d76ec0ee65f1ea3d63e975a1ef4007cf8daeff23efa3fb1: Section 5.2.3 Example \
    5.28 p. 20 and Theorem 5.29 p. 21; printed = PDF pp.). Checked qrom_collision_bound and \
    qrom_collision_bound_cubic for sequential k = 1 QuantumOracleAlg adversaries."

register_result "qrom-multi-target-preimage-quadratic-bound" where
  title := "QROM multi-target preimage bound and bad/good database splitting reduction"
  topic := "cryptography"
  sources := [
    { paper := CFHL2021,
      theorem := "Section 2.3 and Example 5.18 (k = 1, |T| = 1)",
      locator := "arXiv:2010.11658v4, Section 2.3 (printed pp. 4–5 / PDF pp. 4–5) and Section \
        5.2.1 (printed p. 17 / PDF p. 17)" }
  ]
  theorems := [
    qrom_bad_good_split_bound,
    qrom_preimage_bound,
    qrom_preimage_bound_quad
  ]
  scope := "Proves the shared bad/good compressed-database splitting lemma and shows that any \
    `q`-query `QuantumOracleAlg` (purely unitary sequential single-query algorithm with `k = 1`, \
    additive oracle `addStep`, finite domain `ι`, finite `[AddCommGroup Y]` with explicit \
    character-basis witness `(R : QromRange Y)` on `qrom_preimage_bound[_quad]`, `‖A.init‖ ≤ 1`, \
    and a single final measurement) finds a preimage in an arbitrary finite target set `T ⊆ Y` \
    with probability at most `(q * √(6 * |T|) + √(2 * |T|))² / |Y| ≤ (12 * q² + 4) * |T| / |Y|`. \
    Specializes `CFHL2021` Example 5.18 (`(q √(10 k / |Y|) + 1 / √|Y|)²`) to sequential `k = 1` \
    queries while generalizing from single-target `|T| = 1` to arbitrary finite `T : Finset Y` \
    with tighter explicit constants; originating bound: Zhandry CRYPTO 2019 (ePrint 2018/276, \
    Section 4.1 Theorem 1 and Corollary 1, pp. 17–18, single-target `0^n` with `+1` final query; \
    kept in `scope` as historical credit)."
  review := .agentReviewed
  reviewNote := "Independent non-author agent audit at commit ae3f2055fa on 2026-12-23 by \
    Gemini (separate-context audit, reviewer-gemini-pr21495, @SamuelSchlesinger; 0 human \
    reviews, not human review; 6-point check on \
    https://github.com/cslib-community/cslib-frontier/pull/21495) against CFHL2021 \
    (https://arxiv.org/pdf/2010.11658v4.pdf, 33 pp., SHA-256 \
    56d61bc03606feec8d76ec0ee65f1ea3d63e975a1ef4007cf8daeff23efa3fb1: Section 2.3 pp. 4–5 and \
    Section 5.2.1 Example 5.18 p. 17; printed = PDF pp.). Checked qrom_bad_good_split_bound, \
    qrom_preimage_bound, and qrom_preimage_bound_quad for sequential k = 1 adversaries and \
    arbitrary finite target sets T."

register_result "qrom-merkle-tree-position-binding-bound" where
  title := "Coherent QROM Merkle tree position-binding bound via sequential query augmentation"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    qrom_merkle_binding_bound,
    qrom_merkle_binding_run_bound
  ]
  scope := "Library-original QROM composition (background: Zhandry CRYPTO 2019 and \
    Chung–Fehr–Huang–Liao EUROCRYPT 2021 / arXiv:2010.11658v4 for the underlying compressed-\
    oracle collision bound—note Zhandry 2019 proves Merkle–Damgård indifferentiability rather than \
    `2 * d` coherent Merkle-tree position binding—plus Boneh–Shoup 2023 Section 8.9.1 for \
    classical Merkle binding and Brassard–Høyer–Tapp 1998 for the collision-finding exponent). \
    Coherently augments any `q`-query `QuantumOracleAlg` (`‖A.init‖ ≤ 1`, purely unitary \
    sequential single-query algorithm with a single final measurement, no intermediate \
    measurements, parallel queries, or quantum advice) outputting two conflicting depth-`d` Merkle \
    openings at the same root and position with `2 * d` verification queries, under finite-domain \
    partial left-inverse encodings (`hmt_leaf₁`, `hmt_leaf₂`, `hmt_node`), yielding the QROM \
    position-binding bound `6 * ((q + 2 * d) * √(q + 2 * d) + 2)² / 2 ^ lam`."
  review := .agentReviewed
  reviewNote := "Independent non-author agent audit at commit ae3f2055fa on 2026-12-23 by \
    Gemini (separate-context audit, reviewer-gemini-pr21495, @SamuelSchlesinger; 0 human \
    reviews, not human review; audit record on \
    https://github.com/cslib-community/cslib-frontier/pull/21495) of library-original \
    (original := true; no external source locators claimed) coherent QROM Merkle-tree \
    position-binding bounds (qrom_merkle_binding_bound, qrom_merkle_binding_run_bound) in \
    CslibFrontier.Crypto.Quantum.QROM.MerkleQrom. Title and scope accurately state sequential \
    query augmentation and partial left-inverse encoding hypotheses."

register_result "qrom-fiat-shamir-rbr-multi-round-soundness" where
  title := "Single-channel multi-round Fiat–Shamir QROM soundness from RBR soundness"
  topic := "cryptography"
  sources := [
    { paper := CMS2019,
      theorem :=
        "Lemmas 5.7, 5.9, and 5.10 (lifting lemma) and Theorem 8.6(1) (IP special case)",
      locator := "ePrint 2019/834 (Jan 14, 2020), Section 1.2 (p. 3), Section 5.1 (pp. 22–23), \
        and Sections 8.3–8.5.1 (pp. 39–40, 42–43)" }
  ]
  theorems := [
    norm_projDB_ipFsBadDB_le,
    ip_decide_false_of_not_ipFsBadDB,
    fiat_shamir_rbr_qrom_soundness
  ]
  scope := "Proves adaptive single-channel QROM soundness (`6 * (q + r)² * ε + 2 * r / |Chal|`) \
    for the transcript-chained Fiat–Shamir transform of message-carrying `r`-round public-coin \
    interactive proofs satisfying round-by-round soundness with a single uniform per-round escape \
    bound `ε : ℝ≥0` (matching `CMS2019` Definitions 8.3–8.4, pp. 39–40, and Section 5.1 Lemmas \
    5.7, 5.9, and 5.10, pp. 22–23, constant `6`; RBR definition background: Canetti–Chen–\
    Holmgren–Lombardi–Rothblum–Rothblum–Wichs 2019; underlying compressed-oracle technique: \
    Zhandry 2019, ePrint 2018/276, Lemma 4 pp. 15–16 and Lemma 5 p. 16), given an explicit \
    character-basis witness `(R_FS : QromRange Chal)` and finite-domain left-inverse query \
    encoding `hfs_inv`, against purely unitary sequential fixed-query `QuantumOracleAlg` \
    adversaries (`‖A.init‖ ≤ 1`, `A.queries ≤ q`, matching `CMS2019` §3.2 p. 14) with a single \
    final measurement (no intermediate measurements, parallel queries, or oracle-dependent \
    quantum advice). Verified deviations from `CMS2019` (`ePrint 2019/834`; paywalled TCC 2019 \
    LNCS 11892 PDF not directly inspected): proves stronger adaptive soundness (`stmt a ∉ lang`) \
    vs. `CMS2019` §3.3 & Theorem 8.6(1)'s non-adaptive fixed `x ∉ L(R)`; hashes full transcript \
    prefixes `(stmt, msgPrefix msgs j, prevChals chals j)` directly under `fsEnc`/`fsDecode` \
    rather than fixed-width `2λ → λ` BCS hash chaining, eliminating Merkle trees and `t³ / 2^λ` \
    collision terms; allows arbitrary finite additive `Chal` with `QromRange Chal` instead of \
    `{0,1}^λ`; bounds the `r` verifier readout mismatches additively (`+ 2 * r / |Chal|`) rather \
    than `CMS2019` Lemma 4.9's square-root sum; and `PublicCoinIP` carries only `decide` (no \
    separate honest prover / completeness theorem)."
  review := .recorded

register_result "qrom-bcs-transform-soundness" where
  title := "Adaptive two-channel QROM soundness of the BCS transform from RBR soundness"
  topic := "cryptography"
  sources := [
    { paper := CMS2019,
      theorem := "Theorem 8.6(1) (Soundness)",
      locator := "ePrint 2019/834 (Jan 14, 2020), Sections 8.2–8.5.1 (pp. 38–40, 42–43) and \
        Section 5 (Lemmas 5.9, 5.10, and 5.13, pp. 22–25)" }
  ]
  theorems := [
    bcs_qrom_soundness,
    bcs_qrom_soundness_expanded
  ]
  scope := "Lifts standard `IOPRoundByRoundSoundness` (with uniform per-round escape rate `ε`, \
    matching `CMS2019` Definitions 8.3–8.4, pp. 39–40) of an `r`-round, depth-`d` \
    `PublicCoinIOP` to adaptive two-channel QROM soundness of `bcsVerify` (classical BCS \
    background: Ben-Sasson–Chiesa–Spooner 2016; underlying compressed-oracle technique: Zhandry \
    2019, ePrint 2018/276, Lemma 4 pp. 15–16 and Lemma 5 p. 16), where `chainedFS` hashes \
    `(x, rootPrefix, prefixChallenges)` including prior challenges (matching `CMS2019` §8.2 and \
    avoiding the strong RBR soundness requirement of Remark 8.2 & §8.6, pp. 39, 45–46), against \
    `TwoChannelQromAlg` adversaries (`‖A.init‖ ≤ 1`) with fixed deterministic channel schedules \
    `A.sched` (single final measurement, no intermediate measurements or parallel queries), \
    given explicit `(R_FS : QromRange Chal)`, partial left-inverses (`hdec`, `hmt_leaf`, \
    `hmt_node`, `hfs_inv`), and verifier query cap `hK` (`q_V = K * (d + 1)`, matching `CMS2019` \
    Proposition 8.11's `O(q log ℓ)` overhead; `Q_MT' = Q_MT + q_V`, `Q_FS' = Q_FS + r`). Proves \
    `(Q_MT' * √(6 * (3 * Q_MT' + r * Q_FS') / 2^σ) + Q_FS' * √(6 * ε))² + 2 * r / |Chal| + \
    2 * q_V / 2^σ` and its expanded polynomial form `12 * Q_FS'² * ε + 12 * Q_MT'² * \
    (3 * Q_MT' + r * Q_FS') / 2^σ + 2 * r / |Chal| + 2 * q_V / 2^σ`. Verified deviations from \
    `CMS2019` (`ePrint 2019/834`; paywalled TCC 2019 LNCS 11892 PDF not directly inspected): \
    stronger adaptive soundness (`stmt a ∉ lang`) vs. `CMS2019` §3.3 & Theorem 8.6(1)'s \
    non-adaptive fixed `x ∉ L(R)`; two independent channels `(H_MT, H_FS)` with fixed schedule \
    `A.sched` (equivalent to a single `t`-query oracle up to factor `≤ 2` by padding) and \
    arbitrary finite `[AddCommGroup Chal]` + `QromRange Chal` vs. `CMS2019` §8.2's single \
    `2λ → λ` oracle (`|Chal| = 2^λ`); prover-first `r`-round IOP hashing full prefixes vs. \
    `CMS2019` §§8.1–8.2's verifier-first `k`-round IOP (`k + 1` verifier messages) with \
    fixed-width `σ_j = h(m_j, rt_j)` hash chain; explicit bound with `r * Q_FS'` cross-term vs. \
    `CMS2019` Theorem 8.6(1)'s asymptotic `O(t² ε + t³ / 2^λ)` (`6(t² ε + 4 t³ / 2^λ)` in \
    §8.5.1, p. 43); and registers Part 1 (Soundness) only—excluding `CMS2019` Theorem 8.6(2) \
    knowledge soundness and Theorem 8.6(3) zero knowledge (general probabilistic and \
    state-restoration QROM knowledge soundness of BCS remain open in #6042 and #5293, so \
    `bcs_qrom_deterministic_rbr_knowledge_soundness[_expanded]` are excluded here)."
  review := .recorded

register_result "qrom-adaptive-two-stage-and-multi-proof-reprogramming" where
  title := "q₂-independent online non-query-adaptive two-stage and proof-reply-adaptive \
    multi-proof QROM reprogramming bounds"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    qrom_twoStage_reprog_pointwise,
    qrom_twoStage_reprog_le,
    qrom_twoStage_salted_reprog_le,
    qrom_multiProof_fs_reprog_le
  ]
  scope := "Library-original `q₂`-independent online, non-query-adaptive two-stage and \
    proof-reply-adaptive multi-proof QROM reprogramming bounds (background motivation: \
    Grilo-Hövelmanns-Hülsing-Majenz ASIACRYPT 2021, Ambainis-Hamburg-Unruh 2019, and \
    Don-Fehr-Majenz-Schaffner 2019). Proves `2 * q₁ * √δ` online, non-query-adaptive two-stage \
    reprogramming (linear in `q₁` via standard O2H rather than Grilo et al.'s `√q₁` uniform-fresh \
    bound), `2 * q₁ / √|Salt|` salted two-stage reprogramming, and the sequential `Qp`-proof \
    online, proof-reply-adaptive Fiat-Shamir reprogramming bound `Qp * (Qp - 1) / |Salt| + \
    2 * Qp * Qro / √|Salt|` (independent of `m`, for total superposition query budget `Qro`). \
    Inherits the sequential unitary single-query `QuantumOracleAlg` model (`runStage`, which \
    ignores `A.init` and starts from the incoming coherent state; no parallel queries, \
    intermediate measurements, or quantum advice): neither `(ν, π, S, H')` in \
    `qrom_twoStage_reprog_le` / `(π, H')` in `qrom_twoStage_salted_reprog_le` nor the prover \
    request `req` in `MultiStageQromAdv` may depend on mid-circuit measurements of prior QROM \
    queries (`req` adapts only to classical `Option Prf` replies from earlier stages, and is \
    constant at `Qp = 1`), and `QromTwoPhaseSpec` requires a salt-independent abort predicate."
  review := .recorded

end

section
open Cslib.Crypto.Protocols.Quantum

register_result "private-quantum-channel-2n-bit-key-lower-bound" where
  title := "The 2n-bit Shannon key-entropy lower bound for private quantum channels"
  topic := "cryptography"
  sources := [
    { paper := AmbainisMoscaTappdeWolf2000,
      theorem := "Theorems 5.1 and 5.3, Corollaries 5.4 and 5.5",
      locator := "Section 5, author PDF AMTW00.pdf, PDF pp. 4–6 (unnumbered)" }
  ]
  theorems := [
    logb_card_le_entropy_of_basis,
    two_mul_card_le_entropy_of_unentangled,
    four_pow_card_le_of_unentangled,
    two_mul_card_le_entropy_of_pureStates,
    two_mul_card_le_entropy_noAncilla
  ]
  scope := "Proves that any private quantum channel (`IsPrivateQuantumChannel`, AMTW Definition \
    3.1, PDF p. 3 / inferred FOCS p. 549, generalized to arbitrary finite key, register, and \
    ancilla types) hiding all `n`-qubit pure states (even restricted to unentangled product \
    states and allowing an arbitrary finite mixed ancilla `ρa`) requires at least `2n` bits of \
    Shannon key entropy and at least `4^n` keys in its support: `logb_card_le_entropy_of_basis` \
    (Theorem 5.3, statement PDF p. 5 / proof PDF pp. 5–6, inferred FOCS pp. 551–552), \
    `two_mul_card_le_entropy_of_unentangled` and `four_pow_card_le_of_unentangled` (Corollary \
    5.4, PDF p. 6 / inferred FOCS p. 552), `two_mul_card_le_entropy_of_pureStates` (Corollary \
    5.5, PDF p. 6 / inferred FOCS p. 552), and `two_mul_card_le_entropy_noAncilla` (Theorem 5.1, \
    statement PDF p. 4 / proof PDF pp. 4–5, inferred FOCS pp. 550–551, generalized to arbitrary \
    fixed `ρ₀`). FOCS 2000 printed pagination is inferred 1-to-1 from the unnumbered 7-page \
    author-hosted `AMTW00.pdf` (the paywalled IEEE proceedings PDF was not directly inspected)."
  review := .agentReviewed
  reviewNote := "Independent non-author agent audit at commit ae3f2055fa on 2026-12-23 by \
    Gemini (separate-context audit, reviewer-gemini-pr21495, @SamuelSchlesinger; 0 human \
    reviews, not human review; 6-point check on \
    https://github.com/cslib-community/cslib-frontier/pull/21495) against \
    AmbainisMoscaTappdeWolf2000 (https://homepages.cwi.nl/~rdewolf/publ/qc/AMTW00.pdf, 7 \
    unnumbered PDF pp., SHA-256 \
    d9b9626de1c7f3d9396d9696ce15b5a47b9b1ee95c17ce613591d9ceb00412c9: Definition 3.1 PDF p. 3; \
    Section 5 Theorem 5.1 statement PDF p. 4 / proof PDF pp. 4–5, Theorem 5.3 statement PDF \
    p. 5 / proof PDF pp. 5–6, Corollaries 5.4 and 5.5 PDF p. 6; visually verified and reconciled \
    with manual/sources.md; paywalled FOCS 2000 IEEE proceedings PDF not directly inspected). \
    Checked all five KeyLowerBound theorems and IsPrivateQuantumChannel."

register_result "quantum-one-time-pad-pauli-twirl-secrecy" where
  title := "Correctness and entanglement-preserving secrecy of the 2n-bit quantum one-time pad"
  topic := "cryptography"
  sources := [
    { paper := AmbainisMoscaTappdeWolf2000,
      theorem := "Theorem 4.1 (without ancilla)",
      locator := "Section 4, author PDF AMTW00.pdf, PDF p. 3 (unnumbered)" },
    { paper := deWolf2019,
      theorem := "Exercise 5(a)–(b) (single-qubit case)",
      locator := "arXiv:1907.09415v6, Chapter 18 Exercises, Exercise 5(a)–(b), printed \
        pp. 161–162 (PDF pp. 173–174)" }
  ]
  theorems := [
    OneTimePad.decrypt_encrypt,
    OneTimePad.averageCiphertext_eq,
    OneTimePad.averageCiphertext_eq_averageCiphertext,
    OneTimePad.averageCiphertextWith_eq,
    OneTimePad.averageCiphertextWith_eq_of_partialTraceLeft_eq
  ]
  scope := "Proves exact decryption correctness, key-averaged maximal mixing (`1 / 2^n`) via the \
    Pauli twirl over `2n`-bit keys `(a, b)` using `X^a Z^b` (equivalent to `{I, X, Y, Z}` up to \
    cancelled global phase under conjugation) for arbitrary density matrices (following from AMTW \
    Definition 3.1, PDF p. 3 / inferred FOCS p. 549, pure-state secrecy by linearity), and full \
    entanglement-preserving product decoupling `1 / 2^n ⊗ Tr_A ρ` against a reference system held \
    by an eavesdropper (strengthening the proof remark in Theorem 4.1, PDF p. 3 / inferred FOCS \
    p. 549). FOCS 2000 printed pagination is inferred 1-to-1 from the unnumbered 7-page \
    author-hosted `AMTW00.pdf` (the paywalled IEEE proceedings PDF was not directly inspected)."
  review := .agentReviewed
  reviewNote := "Independent non-author agent audit at commit ae3f2055fa on 2026-12-23 by \
    Gemini (separate-context audit, reviewer-gemini-pr21495, @SamuelSchlesinger; 0 human \
    reviews, not human review; 6-point check on \
    https://github.com/cslib-community/cslib-frontier/pull/21495) against \
    AmbainisMoscaTappdeWolf2000 (https://homepages.cwi.nl/~rdewolf/publ/qc/AMTW00.pdf, 7 \
    unnumbered PDF pp., SHA-256 \
    d9b9626de1c7f3d9396d9696ce15b5a47b9b1ee95c17ce613591d9ceb00412c9: Definition 3.1 and \
    Section 4 Theorem 4.1 both on PDF p. 3; visually verified and reconciled with \
    manual/sources.md; paywalled FOCS 2000 IEEE proceedings PDF not directly inspected) and \
    deWolf2019 (https://arxiv.org/pdf/1907.09415v6.pdf, 239 pp., SHA-256 \
    b797f4165555d28180438586412e7629fecadb94a7ea81c761de8bdfd37a1fc1: Chapter 18 Exercise \
    5(a)–(b), printed pp. 161–162 / PDF pp. 173–174). Checked all five OneTimePad theorems."

end

section
open Cslib.Crypto.Protocols.UC

register_result "uc-single-session-adaptive-snapshot-composition" where
  title := "Single-session call-bounded adaptive UC composition infrastructure in the snapshot \
    corruption model"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    adaptiveAdvantage_compose_dummy_le_at,
    adaptiveAdvantage_compose_of_corruptSync,
    AdaptiveEmulatesDummyWithin.compose,
    AdaptiveEmulatesWithin.compose,
    AdaptiveEmulates.compose
  ]
  scope := "Library-original single-subroutine composition infrastructure in this library's \
    call-bounded, fixed-`n`-party, snapshot adaptive-corruption port model (#6043; background \
    inspiration: Canetti 2020 Section 2.3 Theorem 3, Section 6.1 Theorem 22, and Section 7.1.1, \
    not a formalization of those ITM theorems). Participants are bounded only by oracle call \
    counts per activation (unbounded local computation, not PPT ITMs; `absorbAdaptiveHybrid` is \
    call-bounded without an `IsPPT` certificate), sessions are fixed to one subroutine instance, \
    and `.nonErasing` histories record caller-supplied `view` snapshots rather than enforcing \
    write-once storage, coin exposure, or per-party activation granularity. Only \
    `adaptiveAdvantage_compose_of_corruptSync` assumes `CorruptSync`; the three composition \
    theorems (`AdaptiveEmulatesDummyWithin.compose`, `AdaptiveEmulatesWithin.compose`, \
    `AdaptiveEmulates.compose`) avoid `CorruptSync` via status-checked absorption and require \
    `ViewStableOnCorrupt` on `ρ, π, φ` (vacuous for `.erasing`)."
  review := .recorded

register_result "uc-static-emulation-from-adaptive-snapshot-emulation" where
  title := "Static call-bounded UC emulation from adaptive emulation in the snapshot corruption \
    router"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    adaptiveExec_static_eq_adaptive_clampStatic,
    AdaptiveEmulatesWithin.static_of_adaptive,
    AdaptiveEmulates.static_of_adaptive
  ]
  scope := "Library-original consistency bridge in the call-bounded snapshot corruption model \
    (background context: Canetti 2020; not a theorem of Canetti 2020; unbounded local \
    computation): derives snapshot `.static`-mode emulation (which is distinct from ordinary \
    static `UC.Emulates` and still returns corruption reports for `i ∈ A.initial κ` and allows \
    `.status` queries) from `.adaptive`-mode emulation by clamping adversaries \
    (`AdaptiveAdversary.clampStatic`) and checking post-execution corruption sets via `.status` \
    (shifting environment query budgets from `pZ` to `pZ + 1`)."
  review := .recorded

register_result "uc-static-vs-adaptive-erasing-separation" where
  title := "Static-vs-adaptive call-bounded UC emulation separation for erasing protocols"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    adaptiveEmulatesWithin_static_sep,
    adaptiveEmulates_static_sep,
    adaptiveAdvantage_sepAdapt_eq_half,
    not_adaptiveEmulatesWithin_sepAdapt,
    not_adaptiveEmulates_sepAdapt
  ]
  scope := "Library-original separation in the call-bounded snapshot UC model (background context: \
    Canetti 2020; not a theorem of Canetti 2020; unbounded local computation, budgets count oracle \
    calls and private samples): constructs a 1-party `.erasing` protocol pair \
    (`staticVsAdaptReal`, `staticVsAdaptIdeal`) that achieves `0`-error static emulation yet \
    suffers exact adaptive distinguishing advantage `1 / 2` against a 3-call environment \
    (`sepAdaptEnv`) for every simulator `S`."
  review := .recorded

register_result "uc-crs-dual-mode-ddh-commitment-realization" where
  title := "Static admissible-tester word-port UC emulation of dual-mode DDH commitment in F_crs \
    under deterministic setup"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    isPPT_fixedCRSRun,
    crsCommitDummyWitness_of_ddh,
    crsCommitWitness_of_ddh,
    crsCommit_emulatesOn_admissible_of_ddh
  ]
  scope := "Library-original computational UC realization (#8377, #5293; background context: \
    Canetti–Fischlin 2001, Canetti 2020, and Boneh–Shoup 2023 Section 10.5 Attack Game 10.6 for \
    DDH). Certifies the uniform strict-PPT DDH distinguisher `fixedCRSRun` and proves \
    `Computational.EmulatesOn` for the two-party, single-session `fcrs`-hybrid dual-mode DDH \
    commitment `crsCommitProtocol F d` against `fcom` across all four static corruption sets in \
    this library's pull-based, uniform strict-PPT word-port UC model (no ITM UC equivalence \
    claimed). Assumes polynomial-time deterministic setup `fun n => PMF.pure (d n)` \
    (`ComputableInPolyTime d encUnary F.encDesc`) and `PrimeOrderGroupFamily.DDH` for that setup, \
    an authenticated `0 → 1` channel, and approximate exponent sampling (`sampleExp`). For \
    arbitrary strict-PPT adversaries `crsCommitSource` restricts testers via \
    `Computational.AdversaryCap` (unrestricted—every strict-PPT environment—only for \
    `dummyAdversary` via `crsCommitSource_tests_dummy`). No `Protocol.IsPPT` certificate is proved \
    for `crsCommitProtocol` itself (strict-PPT certificates cover `crsCommitSim`, `compSim`, and \
    `fixedCRSRun`)."
  review := .recorded

register_result "uc-local-ro-bit-commitment-realization" where
  title := "Static call-bounded statistical UC realization of bit commitment in the local RO hybrid"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    advantage_roCommitSim_le,
    emulatesDummyWithin_roCommit,
    realizesWithin_roCommit,
    realizes_roCommit
  ]
  scope := "Library-original call-bounded statistical UC realization (#8377; background context: \
    Canetti 2020 and Canetti–Fischlin 2001; the global-setup setting of \
    Canetti–Dodis–Pass–Walfish 2007 is explicitly NOT modeled here, because `froDyadic` is a local \
    subroutine whose cache `roCommitSim` owns and programs internally). Assembles all four static \
    corruption cases to realize single-session `fcom` by `h = H(b, r)` (`roCommitProtocol`) over \
    an authenticated `0 → 1` channel (`deliverCommit`/`deliverOpen` accept only exact messages \
    posted by honest committer `0`), with simulator call budget `3` (`compSimPoly 3` black-box \
    overhead). Asymptotic `realizes_roCommit` requires `∀ᶠ κ in Filter.atTop, κ ≤ saltBits κ` and \
    `∀ᶠ κ in Filter.atTop, κ ≤ outBits κ`. Proved in this library's call-bounded static-corruption \
    pull-port model (`EmulatesWithin`/`Emulates`/`Realizes` bound oracle calls and private coins \
    only, leaving local computation unbounded; no PPT ITM claim)."
  review := .agentReviewed
  reviewNote := "Independent non-author agent audit at commit ae3f2055fa on 2026-12-23 by \
    Gemini (separate-context audit, reviewer-gemini-pr21495, @SamuelSchlesinger; 0 human \
    reviews, not human review; audit record on \
    https://github.com/cslib-community/cslib-frontier/pull/21495) of library-original \
    (original := true; no external source locators claimed) call-bounded statistical local-RO \
    bit-commitment UC theorems (advantage_roCommitSim_le, emulatesDummyWithin_roCommit, \
    realizesWithin_roCommit, realizes_roCommit) in \
    CslibFrontier.Crypto.Protocols.UC.Constructions.ROCommitment. Title and scope explicitly \
    state call-bounded statistical model and local subroutine froDyadic."

register_result "uc-pvw-dual-mode-ddh-ot-realization" where
  title := "Static admissible-tester word-port UC emulation of dual-mode DDH 1-out-of-2 bit OT in \
    F_crs under deterministic setup"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    isPPT_pvwDDHDistinguisherSampled,
    pvwOTDummyWitness_of_ddh,
    pvwOTWitness_of_ddh,
    pvwOT_emulatesOn_admissible_of_ddh
  ]
  scope := "Library-original computational UC realization (#8377, #5293; background context: \
    Peikert–Vaikuntanathan–Waters 2008 Sections 3–5, Canetti 2020, and Boneh–Shoup 2023 Sections \
    10.5 and 23.5.7). Certifies the fair-coin DDH distinguisher `pvwDDHDistinguisherSampled` and \
    proves `Computational.EmulatesOn` for the shifted-key single-session `fcrs`-hybrid dual-mode \
    DDH 1-out-of-2 OT protocol `pvwOTProtocol F d` against `fot Bool` across all four static \
    corruption sets in this library's pull-based, uniform strict-PPT word-port UC model (no ITM UC \
    equivalence claimed). Runs over a `DecodablePrimeOrderGroupFamily` `F` with deterministic \
    polytime setup `fun n => PMF.pure (d n)` (`ComputableInPolyTime d encUnary F.encDesc`), DDH \
    for that setup, an authenticated `0 ↔ 1` channel, `F.isElem` validation on corrupt receiver \
    keys, total decryption (`pvwDecrypt`), explicit abort (`OTOutput.aborted`), and approximate \
    exponent sampling (`sampleExp`). For arbitrary strict-PPT adversaries `pvwOTSource` restricts \
    testers via `Computational.AdversaryCap` (unrestricted—every strict-PPT environment—only for \
    `dummyAdversary` via `pvwOTSource_tests_dummy`). No `Protocol.IsPPT` certificate is proved for \
    `pvwOTProtocol` (strict-PPT certificates cover `pvwOTSim`, `compSim`, and \
    `pvwDDHDistinguisherSampled`)."
  review := .recorded

register_result "uc-unconditional-string-ot-from-bit-ot" where
  title := "Static call-bounded statistical UC realization of fixed-length string OT from bit OT \
    (unbounded-computation simulator)"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    eval_exec_stringOT_dummy_eq_of_not_corruptReceiver,
    advantage_stringOT_dummy_le,
    realizesWithin_stringOT,
    realizes_stringOT,
    eval_exec_stringOTHonestEnv
  ]
  scope := "Library-original unconditional statistical UC realization (background motivation: \
    Brassard–Crépeau–Robert 1987, Crépeau 1988, and Canetti 2020) of `fotFixedLen len` by \
    `stringOTProtocol len` in the dynamic-SID `fot Bool` hybrid (`composeDyn`), with sender `0`'s \
    authenticated `0 → 1` ciphertext channel modeled inline on `StringOTNetQ` via separate \
    `readCipher` (leak) and `deliverCipher` (deliver) activations (not factored over \
    `Channel.fauth`). Proves exact `0`-error simulation for `C ≠ {1}`, `2^{-(κ + 1)}` statistical \
    simulation for corrupted receiver `C = {1}`, honest-run completeness \
    (`eval_exec_stringOTHonestEnv`), concrete realization (`compSimPoly 8`), and unconditional \
    asymptotic realization in this library's call-bounded static-corruption pull-port UC model, \
    with unbounded local computation and `noncomputable` simulator `stringOTSim len` (constant \
    call budget `8`; no PPT ITM claim)."
  review := .recorded

register_result "uc-pke-realization-from-ind-cca2-and-cramer-shoup" where
  title := "Static, sealed-coin two-party word-port UC emulation and BoundedEmulation of fpke \
    from IND-CCA2 and deterministic-setup Cramer-Shoup"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    witness_pkeProtocol,
    witness_pkeProtocol_wordINDCCA2,
    witness_cramerShoup,
    emulatesOn_pkeProtocol_admissibleTesters,
    emulatesOn_pkeProtocol_wordINDCCA2_admissibleTesters,
    emulatesOn_cramerShoup_admissibleTesters,
    boundedEmulation_pkeProtocol_of_outputBounded,
    boundedEmulation_cramerShoup
  ]
  scope := "Library-original computational UC emulation and `Computational.BoundedEmulation` \
    result (not a Byzantine key/coin-exposing UC realization of `F_pke`; tracked in #5293, #8377, \
    and #10521) in this library's fixed two-party (`Fin 2`: decryptor `0`, encryptor `1`), \
    pull-based, static-corruption, uniform strict-PPT word-port model (no unrestricted ITM UC \
    theorem is claimed; background context: Canetti 2020 Section 7.2, Canetti-Herzog 2011 \
    Appendix B.2 Figure 14, Boneh-Shoup 2023 Sections 12.1 and 12.5 and Exercise 12.27, and \
    Cramer-Shoup 1998/2003; non-UC Cramer-Shoup IND-CCA2 is separately registered as \
    `cramer-shoup-ddh-cca`). Observable deviations of single-session pull-port `fpke` from \
    Canetti-Herzog 2011 Appendix B.2 Figure 14 include (1) first-write-wins ciphertext collisions \
    (`insertTableIfAbsent`), (2) recording only honest-owner encryptions under the registered \
    key, (3) per-request backdoor delivery where `pkeSim E` serves unrecorded decryption misses \
    with its saved secret key `sk`, (4) corrupt-encryptor (`C = {1}`) masking via `dummy` and \
    recording under the registered key, plus a single pending slot per role, non-consuming `poll` \
    with overwriting deliveries, and silently ignored invalid messages (`validMsg κ m = false`). \
    Proves uniform strict-PPT certificates `pkeProtocol_isPPT` and `fpke_isPPT`, simulator-\
    independent source-profile `Computational.EmulatesOn` (and designated `Witness` theorems) \
    from a perfectly correct strict-PPT IND-CCA2 `WordPKEScheme` with `LeakagePPT` (`INDCCA2On` / \
    `WordINDCCA2`), and full matched-`Profile.execCut` `Computational.BoundedEmulation` for \
    `WordPKEScheme.OutputBounded` schemes (including multiplicative Cramer-Shoup over \
    `schnorrDecodableGroups` with deterministic poly-time group selector `d`, unary-poly-time \
    `keyLen`, `isElem` message validity, generator-encoding leakage `dummy`, DDH for \
    `fun n => PMF.pure (d n)`, and collision resistance `hCR` on well-formed inputs of the \
    mod-`order` reduced hash). Uses sealed-coin black-box port corruption for both `0 ∈ C` and \
    `C = {1}`: `pkeProtocol E` ignores `C`, seals `(pk, sk)` inside `RealPKEState`, and discards \
    key-generation and encryption coins without exposing them on any port (giving `0` advantage \
    for `0 ∈ C` via `eval_exec_pkeProtocol_of_mem` without `E.Correct` or `INDCCA2On`). For \
    `0 ∉ C`, `pkeSourceProfile` depends only on source-side `Computational.ExecCap` on \
    `pkeProtocol E` (no dependency on `pkeSim E`; ideal-side reply truncation is bounded via an \
    IND-CCA2 overflow-event reduction). Generic `emulatesOn_*` targets uncapped \
    `pkeTargetProfile := Profile.all` (which does not enforce ideal-side `ExecCap`, does not \
    exclude `#10521` self-echo simulators on `C = {1}`/`{0}`, and does not by itself supply \
    `Witness.isPPT_ideal_exec`); `boundedEmulation_pkeProtocol_of_outputBounded` and \
    `boundedEmulation_cramerShoup` target matched `Profile.execCut` profiles (excluding self-echo \
    simulators and certifying `BoundedEmulation.exists_efficient_exec`), and \
    `pkeSourceProfile_tests_dummy_cramerShoup` admits every strict-PPT environment paired with \
    `dummyAdversary` across all `C ⊆ Fin 2` (witnessed with positive, `C = {1}` sealed-coin, \
    `idPKEWord` separation, and `C = {1}` echo-doubling negative tests in \
    `CslibFrontierTests/Crypto/UCPKEHybrid.lean` and `UCPKERealize.lean`)."
  review := .recorded

register_result "uc-unconditional-homomorphic-commitment-and-and-from-bit-ot" where
  title := "Static call-bounded statistical UC realizations of fHCom, fHCom2, and fHComAnd from \
    bit OT (unbounded-computation simulator)"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    realizes_hCom_of_fotFixedLen,
    realizes_hCom2_of_fotFixedLen,
    realizes_hCom_of_fot,
    realizes_hCom2_of_fot,
    realizes_hComAnd_of_fot
  ]
  scope := "Library-original unconditional statistical UC realizations (background motivation: \
    Canetti 2020, Canetti–Fischlin 2001, Brassard–Crépeau–Robert 1987, and Crépeau 1988) \
    composing unidirectional string-OT homomorphic commitment, party-swap symmetry, two-session \
    routing, dynamic-SID `fot Bool`-hybrid string OT, and committed-AND to realize `fHCom`, \
    `fHCom2`, and `fHComAnd` with zero computational assumptions in this library's call-bounded \
    static-corruption pull-port UC model (unbounded local computation; no PPT ITM claim). Bit-OT \
    realizations require `PolynomiallyBounded cap`, pairwise bidirectional dynamic-SID `fot Bool` \
    hybrids (no unidirectional OT reversal), and authenticated-channel outer wire guards."
  review := .recorded

register_result "uc-joint-state-signatures-computational-emulation" where
  title := "Static fixed-session admissible-adversary word-port UC emulation of multi-session \
    signatures via joint state"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    isPPT_compSim_jucSigSim,
    jucSig_dummy_witness,
    jucSig_admissible_witness,
    jucSig_emulatesOn_admissible,
    fsig_multiSession_isPPT,
    jucSig_execCut_dummy_witness,
    jucSig_execCut_admissible_witness,
    jucSig_emulatesOn_execCut_admissible,
    isPPT_ideal_exec_jucSig_execCut,
    isPPT_real_exec_jucSig_execCut
  ]
  scope := "Library-original construction in this library's static-corruption, pull-based, \
    untagged-output, uniform strict-PPT word-port UC model (#8377, #5293, #10521; motivated by \
    Canetti-Rabin 2003 and Canetti 2020, not the cited ITM UC theorem). For a fixed session count \
    `m ≥ 1` (`[NeZero m]`), certifies strict polynomial-time composition of `jucSigSim m` with \
    adversaries satisfying `JucSigAdversaryAdmissible` and proves zero-assumption, identical-\
    distribution `Computational.EmulatesOn` emulation of `fsig.multiSession (Fin m)` by \
    `jucSigProtocol m`. `JucSigAdversaryAdmissible` (satisfied by `dummyAdversary`) restricts \
    adversaries to those admitting a strict-PPT certificate whose state-growth bound does not \
    depend on the reply bound and whose per-activation sent network request length is polynomially \
    bounded in `(κ, req)` (excluding unbounded state-doubling adversaries against uncut simulator \
    replies; removing this admissibility restriction is tracked in #5293). Because the uncapped \
    target profile `jucSigTarget := Computational.Profile.all (jucIdealNetPort m)` enforces no \
    `Computational.ExecCap` on untruncated `exec` against echoing `fsig.multiSession (Fin m)`, \
    `jucSig_dummy_witness`, `jucSig_admissible_witness`, and `jucSig_emulatesOn_admissible` do \
    not exclude `#10521` self-echoing simulators and do not supply `Witness.isPPT_ideal_exec` or \
    `Computational.BoundedEmulation` (matching \
    `CslibFrontier/Crypto/Protocols/UC/Constructions/JointStateSignature/Composed/Realize.lean`). \
    To harden the ideal target side, `fsig_multiSession_isPPT` certifies uniform strict PPT for \
    `fsig.multiSession (Fin m)`, and `jucSig_execCut_dummy_witness`, \
    `jucSig_execCut_admissible_witness`, and `jucSig_emulatesOn_execCut_admissible` target \
    `jucSigExecCutTarget := Computational.Profile.execCut (jucPartyPort m) (jucBackPort m) \
    control (fsig.multiSession (Fin m)).toProtocol` from the simulator-independent source profile \
    `jucSigExecCutSource` (requiring `JucSigAdversaryAdmissible` and a polynomial-time bound on \
    the environment's total `WordInterface.requestCost`), supplying \
    uniform strict-PPT untruncated ideal and real execution laws `isPPT_ideal_exec_jucSig_execCut` \
    (via `Witness.isPPT_ideal_exec`) and `isPPT_real_exec_jucSig_execCut` (witnessed with positive \
    multi-session and `C = {0, 1}` self-echoing negative tests in \
    `CslibFrontierTests/Crypto/UCJointStateComposed.lean`). Full `Computational.BoundedEmulation` \
    without `JucSigAdversaryAdmissible` or the environment request-cost bound remains open under \
    #5293 and #10521."
  review := .recorded

register_result "uc-dolev-strong-exact-zero-error-broadcast-realization" where
  title := "Exact 0-error static-corruption call-bounded UC realization of broadcast by \
    fsyncSig-hybrid Dolev–Strong"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    DolevStrong.dsSim_polyBounded,
    DolevStrong.eval_exec_dolevStrong_eq_ideal,
    DolevStrong.emulatesDummyWithin_dolevStrong,
    DolevStrong.realizesWithin_dolevStrong,
    DolevStrong.realizes_dolevStrong
  ]
  scope := "Library-original fixed-`n`-party, static-corruption, pull-port, call-bounded \
    statistical UC realization (#8377, #6043; background motivation: Dolev–Strong 1983 Section 4 \
    Theorem 3, printed pp. 662–663, and Canetti 2020; faithful non-UC Theorem 3 with its \
    two-value relay cap and `O(n²)` communication bound is separately registered as \
    `dolev-strong-authenticated-broadcast`). For any fixed static corruption set \
    `C : Finset (Fin n)`, proves exact `0`-error execution equality \
    (`C.card ≤ t ∨ C = Finset.univ`) and unrestricted dishonest-majority (`t = n - 1`, \
    dummy-adversary simulator call budget `2`, concrete simulator overhead `compSimPoly 2` in \
    `realizesWithin_dolevStrong`) static-corruption call-bounded statistical UC realization of \
    `fbc n sender M` by the uncapped `dsProtocol` over the library-novel `fsyncSig` hybrid, \
    omitting Theorem 3's two-value relay cap, message deduplication, and `O(n²)` communication \
    bound, and leaving local computation unbounded (no PPT ITM claim)."
  review := .recorded

end
