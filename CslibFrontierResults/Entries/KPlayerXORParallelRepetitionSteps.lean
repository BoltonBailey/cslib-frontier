/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.PCP.KPlayerXOR.CommutingEmbedding
import CslibFrontier.Computability.PCP.KPlayerXOR.Gluing
import CslibFrontier.Computability.PCP.KPlayerXOR.ParallelRepetition

/-!
# Collected results: Parallel repetition for `k`-player XOR games over `𝔽_p`
-/

register_result "kplayer-xor-parallel-repetition" where
  title := "Braverman–Minzer parallel repetition theorem for k-player XOR games over prime fields"
  topic := "nonlocal games"
  sources := [
    { paper := BravermanMinzer2026,
      theorem := "Theorem 1.3, Abstract, Section 2.2 Lemma 2.3, Section 3.3 Lemma 3.5, and \
        Section 4 Claim 4.1",
      locator := "arXiv:2610.30455v1 (2026-10-21), Abstract p. 1, §1.2 Thm. 1.3 p. 4, \
        §2.2 Lem. 2.3 pp. 9–10, §3.3 Lem. 3.5 p. 13, §4 Claim 4.1 p. 14" }
  ]
  theorems := [
    Cslib.PCP.KPlayerXORGame.exists_powValue_le_pow_of_value_lt_one,
    Cslib.PCP.KPlayerXORGame.exists_powValue_le_two_rpow_neg_of_value_lt_one,
    Cslib.PCP.GeneralizedXORGame.exists_powValue_le_pow_of_value_lt_one
  ]
  corollaries := [
    Cslib.PCP.GeneralizedXORGame.exists_powValue_le_two_rpow_neg_of_value_lt_one,
    Cslib.PCP.GeneralizedXORGame.no_commutingEmbedding_iff_exists_orderedContradiction,
    Cslib.PCP.GeneralizedXORGame.exists_tensorBias_le_pow_of_orderedContradiction,
    Cslib.PCP.GeneralizedXORGame.powValue_le_of_tensorBias_decay,
    Cslib.PCP.GeneralizedXORGame.exists_powValue_le_pow_of_orderedContradiction,
    Cslib.PCP.GeneralizedXORGame.tendsto_powValue_zero_of_value_lt_one,
    Cslib.PCP.KPlayerXORGame.tendsto_powValue_zero_of_value_lt_one,
    Cslib.PCP.KPlayerXORGame.exists_pow_value_le_pow_of_xorGame_value_lt_one
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet primary-source check (codex-source-18384) passed at \
    f6f80a01ff9cd8cd8041bf6cf1cf89e60c6aca18 \
    (https://github.com/cslib-community/cslib-frontier/pull/18384#issuecomment-7865733921), \
    verifying opened definitions and theorems against the pinned open-access BravermanMinzer2026 \
    arXiv v1 PDF (https://arxiv.org/pdf/2610.30455v1.pdf, dated 2026-10-21, SHA-256 \
    a4654cf7f839690670ce7675fa3fe730b5d220697df14cde227412b3287817f4; Abstract p. 1, §1.2 Thm. \
    1.3 p. 4, §2.2 Lem. 2.3 pp. 9–10, §3.3 Lem. 3.5 p. 13, §4 Claim 4.1 p. 14) and noting that \
    direct ECCC TR26-285 mirror access reset (no independent ECCC pagination/version \
    confirmation). Earlier independent primary-source checks: psc-18384 \
    (https://github.com/cslib-community/cslib-frontier/pull/18384#issuecomment-7865632590) at \
    f6f80a01ff9cd8cd8041bf6cf1cf89e60c6aca18, and agy-results-1219 on 2026-12-19 (PR #18384, \
    checking opened definitions KPlayerXORGame, GeneralizedXORGame, CommutingEmbedding, \
    OrderedContradiction, blr, glue, tensorBias, TwoProverGame.xorGame and theorems against \
    arXiv:2610.30455v1 pp. 1–18 and confirming ECCC TR26-285 existence). Separate independent code \
    review: rev-delta-18384-r3 \
    (https://github.com/cslib-community/cslib-frontier/pull/18384#issuecomment-7865509106) at \
    f6f80a01ff9cd8cd8041bf6cf1cf89e60c6aca18; agent review is not human review."
  scope := "Unconditionally proves exponential parallel repetition for all finite k-player XOR \
    games and generalized XOR games over prime fields 𝔽_p ([Fact p.Prime]) with value < 1 \
    (BravermanMinzer2026, Theorem 1.3 and Abstract): val(Ψ^{⊗n}) ≤ (1 - ε)^n for some ε ∈ (0, 1] \
    depending only on Ψ, base-2 decay ≤ 2^{-c n}, and Tendsto → 0 as n → ∞. Whereas the auxiliary \
    Lemma 3.5 tensor-bias decay corollary exists_tensorBias_le_pow_of_orderedContradiction \
    requires a nonempty player set [Nonempty P] (necessary since k = 0 admits a length-1 ordered \
    contradiction with constant unit tensor bias), the headline parallel repetition theorems \
    (and exists_powValue_le_pow_of_orderedContradiction) cover all finite player sets by handling \
    k ≥ 1 via the BLR-trick, Lemma 2.3, Lemma 3.5, and Claim 4.1 and handling the k = 0 boundary \
    (IsEmpty P) separately via exact repetition multiplication Φ.powValue n = Φ.value ^ n. \
    Classical value and powValue maximize over deterministic strategies (standard equivalence \
    with randomized strategies by convexity). CommutingEmbedding quantifies over invertible linear \
    operators V ≃ₗ[ℂ] V on arbitrary complex vector spaces V rather than Hilbert-space unitaries \
    (Def. 1.6 of arXiv:2610.30455v1), strengthening the converse of Lemma 2.3 and \
    no_commutingEmbedding_blr_of_value_lt_one (leaving Theorem 1.3 unaffected) while \
    strengthening the non-existence hypothesis in the forward direction of Lemma 2.3. Remark 1.4 \
    (arbitrary finite Abelian groups) is not formalized, and ε(Ψ) > 0 is existential as in \
    Theorem 1.3."

register_result "kplayer-xor-commuting-embedding-step" where
  title := "Braverman–Minzer intermediate step: BLR-trick, absence of commuting embeddings, and \
    existence of free-group ordered contradictions for k-player XOR games"
  topic := "nonlocal games"
  sources := [
    { paper := BravermanMinzer2026,
      theorem := "Section 1.3.3 Lemma 1.7, Section 2.2 Lemma 2.3 (forward direction), and \
        Section 4 Claim 4.2",
      locator := "arXiv:2610.30455v1 (2026-10-21), §1.3.3 p. 7, §2.1 pp. 7–9, §2.2 pp. 9–10, \
        §4 p. 14" }
  ]
  theorems := [
    Cslib.PCP.GeneralizedXORGame.no_commutingEmbedding_blr_of_value_lt_one
  ]
  corollaries := [
    Cslib.PCP.GeneralizedXORGame.powValue_le_powValue_blr,
    Cslib.PCP.GeneralizedXORGame.exists_orderedContradiction_of_no_commutingEmbedding
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author audit by reviewer-t1-1c-shard6 on 2026-12-11. Checked \
    opened definitions (GeneralizedXORGame, CommutingEmbedding, OrderedContradiction, blr) and \
    all 3 registered theorems across KPlayerXOR/CommutingEmbedding.lean and \
    KPlayerXOR/CommutingEmbedding/{OrderedContradiction,BLR}.lean against open-access \
    BravermanMinzer2026 arXiv:2610.30455v1 (https://arxiv.org/pdf/2610.30455v1.pdf, SHA-256 \
    a4654cf7f8396906, pp. 7–10 & 14); accepted algebraic generalization from Hilbert-space \
    unitaries (Def. 1.6) to invertible complex linear operators; agent review is not human review."
  scope := "Intermediate commuting-embedding step for parallel repetition of k-player XOR games \
    over prime fields 𝔽_p (BravermanMinzer2026, using Defs. 1.6 & 2.1–2.2), now assembled into \
    the full parallel-repetition decay theorem registered in kplayer-xor-parallel-repetition. \
    Formalizes the k → 2k BLR-trick game transformation Φ ↦ Φ.blr, repetition monotonicity \
    Φ.powValue n ≤ Φ.blr.powValue n, the absence of complex commuting-operator embeddings for \
    Φ.blr whenever Φ.value < 1, and the passage from no commuting embedding to a finite-length \
    free-group OrderedContradiction via an induced monomial representation (forward implication \
    of Lemma 2.3). CommutingEmbedding quantifies over invertible linear operators on arbitrary \
    complex vector spaces V rather than Hilbert-space unitaries (Def. 1.6 of arXiv:2610.30455v1), \
    strengthening no_commutingEmbedding_blr_of_value_lt_one algebraically."

register_result "kplayer-xor-gluing-decay-step" where
  title := "Braverman–Minzer intermediate step: game gluing, tensorized Cauchy–Schwarz, and \
    exponential tensor-bias decay from ordered contradictions"
  topic := "nonlocal games"
  sources := [
    { paper := BravermanMinzer2026,
      theorem := "Section 3.1 Lemma 3.1 and Section 3.3 Lemma 3.5 (all-nonzero character core)",
      locator := "arXiv:2610.30455v1 (2026-10-21), §3.1 pp. 10–11 (Lem. 3.1 p. 11), §3.3 p. 13" }
  ]
  theorems := [
    Cslib.PCP.GeneralizedXORGame.exists_tensorBias_decay_of_orderedContradiction
  ]
  corollaries := [
    Cslib.PCP.GeneralizedXORGame.norm_tensorBias_sq_le_glue,
    Cslib.PCP.GeneralizedXORGame.mem_support_glue_iff,
    Cslib.PCP.GeneralizedXORGame.norm_tensorBias_le_of_isEmpty
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author audit by reviewer-t1-1c-shard6 on 2026-12-11. Checked \
    opened definitions (GeneralizedXORGame, glue, tensorBias, OrderedContradiction) and all 4 \
    registered theorems across KPlayerXOR/Gluing.lean and KPlayerXOR/Gluing/Operation.lean (with \
    KPlayerXOR/Gluing/ReadingSequence.lean used internally) against open-access \
    BravermanMinzer2026 arXiv:2610.30455v1 (https://arxiv.org/pdf/2610.30455v1.pdf, SHA-256 \
    a4654cf7f8396906, §3.1 pp. 10–11 & §3.3 p. 13; §3.2 Def. 3.2 & Lems. 3.3–3.4 pp. 11–13 \
    used internally); agent review is not human review."
  scope := "Intermediate gluing and tensor-bias decay step for parallel repetition of k-player \
    XOR games over prime fields 𝔽_p (BravermanMinzer2026), now assembled into the full \
    parallel-repetition decay theorem registered in kplayer-xor-parallel-repetition. Defines \
    the gluing operation Φ ↦ Φ.glue I on 2(k - |I|) players, proves the tensorized Cauchy–Schwarz \
    inequality ‖Φ.tensorBias a F‖ ^ 2 ≤ ‖(Φ.glue I).tensorBias a (glueStrat I F)‖, and proves via \
    well-founded induction on lexicographic reading sequences (BravermanMinzer2026 §3.2 Def. 3.2 \
    & Lems. 3.3–3.4 internally) that every OrderedContradiction for Φ on a nonempty player set \
    yields ρ ∈ [0, 1) with ‖Φ.tensorBias a F‖ ≤ ρ ^ Fintype.card α for every finite index set α, \
    all-nonzero character vector (∀ r : α, a r ≠ 0), and 1-bounded F (the all-nonzero-coordinates \
    core of Lemma 3.5, from which mixed zero/nonzero vectors with ≥ d nonzero coordinates follow \
    by conditioning on zero coordinates)."
