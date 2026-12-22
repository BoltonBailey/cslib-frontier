/-
Copyright (c) 2026 Karn Seth, Davide Paglieri, Phillipp Schoppmann, Abdulrahman Diaa.
All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Davide Paglieri, Phillipp Schoppmann, Abdulrahman Diaa
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Algorithms.Quantum.GentleShadowTomography
import CslibFrontier.Foundations.Quantum.ClassicalShadows
import CslibFrontier.Foundations.Quantum.ClassicalShadows.General
import CslibFrontier.Foundations.Quantum.ClassicalShadows.Stabilizer
import CslibFrontier.Foundations.Quantum.DensityMatrix.GentleMeasurement

/-!
# Classical shadow sample complexity and gentle shadow tomography
-/

register_result "huang-kueng-preskill-classical-shadows" where
  title := "Simultaneous classical shadow sample complexity for Pauli and k-local observables"
  topic := "quantum information"
  sources := [
    { paper := HuangKuengPreskill2020,
      theorem := "Theorem 1, Lemma 3, and Proposition 3",
      locator := "arXiv:2002.08953v2, Theorem 1 Eqs. (S13)–(S14) (p. 13), Lemma 3 Eq. (S50) \
        (p. 26), and Proposition 3 Eq. (S51) (p. 26; proof pp. 26–27, Eqs. (S53)–(S57))" }
  ]
  theorems := [
    Cslib.Quantum.pauliShadow_sampleComplexity,
    Cslib.Quantum.localShadow_sampleComplexity
  ]
  corollaries := [
    Cslib.Quantum.pauliShadow_sampleComplexity_million_witness
  ]
  review := .agentReviewed
  reviewNote := "6-point primary-source check PASS at commit 649512a8c67b \
    (same-fleet non-author agent check; 0 human reviews) at \
    https://github.com/cslib-community/cslib-frontier/pull/19246#issuecomment-7939853295. \
    Inspected HuangKuengPreskill2020 https://arxiv.org/pdf/2002.08953v2 (40 pp., SHA-256 \
    7d0b0d0896354d6261fa36f3e4b5ed79c5b0334c966310d5d516e53671e0eef5; 150 DPI PNGs p. 11 \
    d2763c23, p. 12 162319c6, p. 13 0cfbcdb8, p. 24 090fd731, p. 25 a5df568d, p. 26 04801846, \
    p. 27 897690c7)."
  scope := "Randomized local single-qubit Pauli classical shadow tomography (pauliShadowPOVM, \
    shadowPMF, shadowSnapshot, shadowEstimator, pauliShadowEstimator) on finite-dimensional \
    multi-qubit states IsDensityMatrix ρ over Matrix (ι → Bool) (ι → Bool) ℂ; the global \
    Clifford ensemble is outside this entry. Uses an explicit oblivious median-of-means \
    schedule r = shadowMedianRounds M δ (2 * r median groups with (8 / 9) ^ r failure decay, \
    guarded by max 1) and K = shadowBatchSize _ ε (guarded by max 1), giving total copy budget \
    2 * r * K ≤ 84 * 3 ^ k * log (M / δ) / ε ^ 2 for weight-≤ k Pauli observables (under \
    0 < ε ≤ 1, 0 < δ, 2 * δ ≤ M) and ≤ 84 * (4 ^ k * B ^ 2) * log (M / δ) / ε ^ 2 for \
    k-local Hermitian observables with spectral norm ≤ B (under 0 < ε ≤ B, 0 < δ, 2 * δ ≤ M), \
    compared to HKP Eq. (S13)'s continuous 68 with log(2M / δ), independent of state ρ, \
    observable family, and qubit count Fintype.card ι."

register_result "classical-shadows-general-ensembles" where
  title := "General unitary classical shadow ensembles, tomographic inversion, and Proposition 1"
  topic := "quantum information"
  sources := [
    { paper := HuangKuengPreskill2020,
      theorem := "Definition 1, Lemma 1, and Proposition 1",
      locator := "arXiv:2002.08953v2, §1.A–1.B Def. 1 & Eqs. (S2)–(S7) (pp. 11–12), and §5.A–5.B \
        Prop. 1 Eqs. (S37)–(S39), (S41), (S43) (p. 24)" }
  ]
  theorems := [
    Cslib.Quantum.ShadowEnsemble.variance_estimator_le_shadowNormSq,
    Cslib.Quantum.ShadowEnsemble.shadowNormSq_depol_bounds
  ]
  corollaries := [
    Cslib.Quantum.ShadowEnsemble.depolShadowChannelInvLinear_comp_channel,
    Cslib.Quantum.Projective3Design.trace_sq_tracelessPart_le_shadowNormSq,
    Cslib.Quantum.Projective3Design.shadowNormSq_tracelessPart_le
  ]
  review := .agentReviewed
  reviewNote := "6-point primary-source check PASS at commit 649512a8c67b \
    (same-fleet non-author agent check; 0 human reviews) at \
    https://github.com/cslib-community/cslib-frontier/pull/19246#issuecomment-7939853295. \
    Inspected HuangKuengPreskill2020 https://arxiv.org/pdf/2002.08953v2 (40 pp., SHA-256 \
    7d0b0d0896354d6261fa36f3e4b5ed79c5b0334c966310d5d516e53671e0eef5; 150 DPI PNGs p. 11 \
    d2763c23, p. 12 162319c6, p. 24 090fd731)."
  scope := "Abstract finite unitary measurement ensembles (ShadowEnsemble) over arbitrary finite \
    register ι and ensemble index ω, tomographic completeness (IsTomographicallyComplete) and \
    linear channel inversion (channelEquiv / channelInv), shadow norm squared shadowNormSq, \
    Lemma 1 variance bound Var(Re Tr(O ρ̂)) ≤ ‖tracelessPart O‖_shadow^2 (generalizing \
    observables O without requiring O.IsHermitian), and Proposition 1 Eq. (S39) depolarizing \
    projective 3-design norm bounds Tr(O₀²) ≤ ‖O₀‖_shadow² ≤ 3 Tr(O₀²) (proved via Eq. (S43)) \
    together with left-inverse identity depolShadowChannelInvLinear_comp_channel for any unitary \
    3-design ShadowEnsemble."

register_result "classical-shadows-tomography" where
  title := "Unitary, projective 3-design, and local Pauli classical shadow sample complexity"
  topic := "quantum information"
  sources := [
    { paper := HuangKuengPreskill2020,
      theorem := "Theorem 1, Proposition 1, Lemma 3, and Proposition 3",
      locator := "arXiv:2002.08953v2, §1.B Theorem 1 Eqs. (S13)–(S14) (p. 13), §5.B Proposition 1 \
        Eq. (S39) (p. 24), and §5.C Prop. 2 Eq. (S46) (p. 25), Lemma 3 Eq. (S50) & Prop. 3 \
        Eq. (S51) (p. 26; Prop. 3 proof pp. 26–27)" }
  ]
  theorems := [
    Cslib.Quantum.unitaryShadow_sampleComplexity,
    Cslib.Quantum.unitaryShadow_sampleComplexity_of_tomographic,
    Cslib.Quantum.projective3Design_sampleComplexity,
    Cslib.Quantum.pauliShadowEnsemble_shadowNormSq_pauliWord_le,
    Cslib.Quantum.pauliShadowEnsemble_shadowNormSq_local_le
  ]
  review := .agentReviewed
  reviewNote := "6-point primary-source check PASS at commit 649512a8c67b \
    (same-fleet non-author agent check; 0 human reviews) at \
    https://github.com/cslib-community/cslib-frontier/pull/19246#issuecomment-7939853295. \
    Inspected HuangKuengPreskill2020 https://arxiv.org/pdf/2002.08953v2 (40 pp., SHA-256 \
    7d0b0d0896354d6261fa36f3e4b5ed79c5b0334c966310d5d516e53671e0eef5; 150 DPI PNGs p. 11 \
    d2763c23, p. 12 162319c6, p. 13 0cfbcdb8, p. 24 090fd731, p. 25 a5df568d, p. 26 04801846, \
    p. 27 897690c7)."
  scope := "Median-of-means simultaneous sample complexity for general unitary ShadowEnsembles \
    (under regime guards 0 < ε, 0 < δ, ε ^ 2 ≤ V, 2 * δ ≤ M; yielding copy bound \
    84 * V * log(M / δ) / ε ^ 2 vs HKP Eq. (S13)'s continuous 68 * V * log(2M / δ) / ε ^ 2), \
    general d-dimensional projective 3-designs (under 0 < ε, 0 < δ, ε ^ 2 ≤ 3 * B, 2 * δ ≤ M; \
    yielding 252 * B * log(M / δ) / ε ^ 2 with 252 = 84 * 3), and the local single-qubit Pauli \
    ShadowEnsemble bridge (pauliShadowEnsemble, pauliShadowInvLinear) matching Lemma 3's 3^k \
    and Proposition 3's 4^k shadow-norm bounds."

register_result "stabilizer-classical-shadows" where
  title := "Qubit-independent sample complexity for n-qubit stabilizer classical shadows"
  topic := "quantum information"
  sources := [
    { paper := HuangKuengPreskill2020,
      theorem := "Theorem 1 and Proposition 1",
      locator := "arXiv:2002.08953v2, §1.B Theorem 1 Eqs. (S13)–(S14) (p. 13) and §5.B \
        Proposition 1 Eq. (S39) (p. 24)" },
    { paper := KuengGross2015,
      theorem := "Corollary 1(2) (qubit stabilizer states form a projective 3-design)",
      locator := "arXiv:1510.02767v1, §I.C Corollary 1(2) (p. 2)" }
  ]
  theorems := [
    Cslib.Quantum.stabilizerShadow_sampleComplexity
  ]
  corollaries := [
    Cslib.Quantum.stabilizerShadow_shadowNormSq_le,
    Cslib.Quantum.stabilizerShadow_var_le
  ]
  review := .agentReviewed
  reviewNote := "6-point primary-source check PASS at commit 649512a8c67b \
    (same-fleet non-author agent check; 0 human reviews) at \
    https://github.com/cslib-community/cslib-frontier/pull/19246#issuecomment-7939853295. \
    Inspected HuangKuengPreskill2020 https://arxiv.org/pdf/2002.08953v2 (40 pp., SHA-256 \
    7d0b0d0896354d6261fa36f3e4b5ed79c5b0334c966310d5d516e53671e0eef5; 150 DPI PNGs p. 13 \
    0cfbcdb8, p. 24 090fd731) and KuengGross2015 https://arxiv.org/pdf/1510.02767v1 (12 pp., \
    SHA-256 c2485a15f778d73ee4b2a326a5cc6a0725b939659a695dcb; 150 DPI PNGs p. 1 e6df95e5, p. 2 \
    fa7c4462)."
  scope := "Instantiates projective3Design_sampleComplexity with the unconditional n-qubit \
    stabilizer projective 3-design stabilizerStatesProjective3Design n over UnitStabilizerLabel n \
    (from KuengGross2015 Corollary 1(2), rather than constructing a ShadowEnsemble directly over \
    the Clifford group Cl(2^n); unitary 3-design ShadowEnsembles are covered by \
    shadowNormSq_depol_bounds). Under regime guards 0 < ε, 0 < δ, ε ^ 2 ≤ 3 * B, 2 * δ ≤ M, \
    obtains copy budget 2 * r * K ≤ 252 * B * log(M / δ) / ε ^ 2 (252 = 84 * 3 vs HKP \
    Eq. (S13)'s continuous 68 with log(2M / δ)), independent of qubit count n."

register_result "aaronson-gentle-shadow-tomography" where
  title := "Sequential gentle measurement and shadow tomography bounds"
  topic := "quantum information"
  sources := [
    { paper := Aaronson2018,
      theorem := "Lemma 12, §5 Main Result (postselection mistake-round bound inside the proof of \
        Theorem 2, pp. 16–18), and Proposition 20",
      locator := "arXiv:1711.01053v2, §3 Lemma 12 (p. 13), §5 Main Result (pp. 16–18; Markov \
        contraction p. 17), and §6.2 Proposition 20 (pp. 24–25)" }
  ]
  theorems := [
    Cslib.Quantum.aaronson_gentleShadowTomography_promise,
    Cslib.Quantum.aaronson_postSelectShadowTomography_rounds_le
  ]
  corollaries := [
    Cslib.Quantum.aaronsonAdaptiveEffects_seqAcceptProb_le,
    Cslib.Quantum.avgMarginalAccept_invCard_smul_one,
    Cslib.Quantum.traceDistance_postMeasureSeq_le_of_uniform_gentle,
    Cslib.Quantum.seqAcceptProb_invCard_smul_one_ge,
    Cslib.Quantum.postSelectSeq_rounds_le
  ]
  review := .agentReviewed
  reviewNote := "6-point primary-source check PASS at commit 649512a8c67b \
    (same-fleet non-author agent check; 0 human reviews) at \
    https://github.com/cslib-community/cslib-frontier/pull/19246#issuecomment-7939853295. \
    Inspected Aaronson2018 https://arxiv.org/pdf/1711.01053v2 (29 pp., SHA-256 \
    dcb7ad22e3ea2a6a0dd138fdcc4e8bb7d7a11c3e30109d1cf2d229e3ae2e7dea; 150 DPI PNGs p. 13 \
    122aba26, p. 16 c8cd0f6f, p. 17 4106aaef, p. 18 46a3a34f, p. 24 26a1d01c, p. 25 62306b60)."
  scope := "Sequential Gentle Measurement composition (postMeasureSeq, seqAcceptProb), \
    maximally-mixed post-selection lower bound, and gentle shadow tomography via \
    product-outcome collective threshold effects (thresholdEffect). Promise version (§6.2 \
    Proposition 20, aaronson_gentleShadowTomography_promise): generalizes thresholds c : Fin M → ℝ \
    under explicit regime guards 0 < ε ≤ 1, 0 < δ, 2 * δ ≤ M (forcing M ≥ 1), giving acceptance \
    ≥ 1 - δ, copy budget ≤ 12 * log(M / δ) / ε ^ 2, and trace-distance disturbance ≤ 2 * δ / √M \
    under δ ≤ 1 (applying traceDistance_postMeasureSeq_le_of_uniform_gentle at per-step failure \
    bound γ = δ ^ 2 / (4 * M ^ 2) with guard 4 * M * γ = δ ^ 2 / M < 1). Conditioned §5 Main \
    Result mistake-round sub-argument (aaronson_postSelectShadowTomography_rounds_le): proves \
    Markov contraction ≤ (1 - ε / 5) ^ T (p. 17) and round cap ≤ 5 * (q * log |ι| + log 2) / ε \
    (pp. 17–18) for any adaptive mistake sequence from (|ι|^q)⁻¹ • 1 under 0 < q, 0 < ε ≤ 1, and \
    explicit concentration premise 16 * steps.length * exp(-q ε² / 8) ≤ 1; does not formalize \
    full Theorem 2, Gentle Search Lemma 15, or unconditional q instantiation via prefix truncation."
