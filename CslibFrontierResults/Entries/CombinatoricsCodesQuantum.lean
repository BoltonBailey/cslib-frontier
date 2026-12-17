/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.BranchingProgram.ReadOnceExtractorLowerBound
import CslibFrontier.Computability.Circuit.Quantum.BGKShallowAdvantage
import CslibFrontier.Foundations.Combinatorics.Additive.DiasDaSilvaHamidouneAndRestrictedSumsets
import CslibFrontier.Foundations.Combinatorics.Additive.EllenbergGijswijtCapSetAndNaslundSawin
import CslibFrontier.Foundations.Combinatorics.Convexity.OrderedFieldTverbergAndZonotopeEhrhart
import CslibFrontier.Foundations.Combinatorics.GaussianMatchingCover
import CslibFrontier.Foundations.Data.Code.Krawtchouk
import CslibFrontier.Foundations.Data.Code.MRRW
import CslibFrontier.Foundations.Probability.Gaussian.Poincare

/-! # Collected results: shallow quantum advantage, additive and convex combinatorics, and codes -/

register_result "bgk-1d-magic-square-shallow-advantage" where
  title := "Unconditional constant-depth quantum advantage via the 1D magic-square relation"
  topic := "quantum complexity"
  sources := [
    { paper := BravyiGossetKonigTomamichel2020,
      theorem := "Definition 1, Theorem 2, Lemma 3, Theorem 4, and Lemmas 6–8 (1D Magic Square \
        shallow quantum advantage)",
      locator := "arXiv:1904.01502v1 (2 Apr 2019, 55 pp., SHA-256 cc631943), Sections II.B–II.C, \
        pp. 9–18 (Def. 1–Lemma 8 on pp. 10–18)" }
  ]
  theorems := [
    Cslib.Quantum.bgkCircuit_measure_accepts_eq_one,
    Cslib.Quantum.bgkCoherentCircuit_measure_accepts_eq_one,
    Cslib.Quantum.bgk_booleanCircuit_depth_lower_bound,
    Cslib.Quantum.bgk_booleanCircuit_avg_win_le,
    Cslib.Quantum.bgk_randomizedBooleanCircuit_avg_win_le
  ]
  corollaries := [
    Cslib.Quantum.bgk_lightCone_avg_win_le,
    Cslib.Quantum.bgk_lightCone_not_exact,
    Cslib.Quantum.bgk_lightCone_mixture_avg_win_le
  ]
  review := .agentReviewed
  reviewNote := "Checked by reviewer-t1-1c-shard1 on 2026-12-11 at commit 6234d7e3c21 (not human \
    review) against BravyiGossetKonigTomamichel2020 https://arxiv.org/pdf/1904.01502v1 (55 pp., \
    SHA-256 cc631943, §II.B–II.C pp. 9–18: Def. 1 pp. 10–11, Thm. 2 p. 11, Lemma 3 pp. 11–13; \
    §II.C Thm. 4 p. 13, Lemma 6 p. 15, Lemma 7 p. 16, Lemma 8 pp. 17–18). BravyiGossetKonig2018 \
    (2D HLF framework, not formalized here) and paywalled Mermin1990 and Peres1990 moved out of \
    sources as background credit. Verified bgkCircuit_measure_accepts_eq_one, \
    bgkCoherentCircuit_measure_accepts_eq_one, bgk_booleanCircuit_depth_lower_bound, \
    bgk_booleanCircuit_avg_win_le, bgk_randomizedBooleanCircuit_avg_win_le, and all 3 lightcone \
    corollaries."
  scope := "Noiseless 1D two-track Magic Square relation on N >= 2 sites (4N - 2 qubits). A \
    depth-4 nearest-neighbor quantum circuit with site-local final measurement and a coherent \
    input-independent depth-6 arity-5 circuit solve the relation with probability 1, whereas \
    any fan-in-2 De Morgan Boolean circuit (or randomized distribution thereof) of depth d has \
    uniform average win probability at most 8/9 + 4 * (2^d)^2 / (9 * (N - 1)), forcing \
    N <= 4 * 4^d + 1 for exact solution. Background credit: Bravyi–Gosset–König (2018; 2D \
    Hidden Linear Function problem not formalized here), Mermin (1990), and Peres (1990) \
    (not in sources)."

register_result "dias-da-silva-hamidoune-restricted-sumsets" where
  title := "Alon-Nathanson-Ruzsa and Dias da Silva-Hamidoune restricted sumset lower bounds"
  topic := "combinatorics"
  sources := [
    { paper := AlonNathansonRuzsa1996,
      theorem := "Theorem 1.3, Theorem 2.1, and Theorem 3.3",
      locator := "Author copy anrf3.pdf (Princeton, 13 pp., SHA-256 aca9b870), §1 p. 2 (Thm. \
        1.3), §2 pp. 2–4 (Thm. 2.1), and §3 p. 7 (Thm. 3.3)" },
    { paper := AlonNathansonRuzsa1995,
      theorem := "Theorem 1 and Theorem 2 (Erdős–Heilbronn polynomial method)",
      locator := "Author copy annr3.pdf (Princeton, 7 pp., SHA-256 828752d1), pp. 3–5 (Thm. 1 \
        pp. 3–4, Thm. 2 p. 5)" }
  ]
  theorems := [
    Cslib.Combinatorics.Additive.card_weightedPolyRestrictedSumset_ge,
    Cslib.Combinatorics.Additive.card_polyRestrictedSumset_ge,
    Cslib.Combinatorics.Additive.card_restrictedKSumset_ge_charP,
    Cslib.Combinatorics.Additive.card_restrictedKSumset_ge_charZero,
    Cslib.Combinatorics.Additive.card_restrictedSumset_self_ge_charP,
    Cslib.Combinatorics.Additive.card_restrictedSumset_self_ge_charZero,
    Cslib.Combinatorics.Additive.card_restrictedSumset_ge_of_card_ne_charP,
    Cslib.Combinatorics.Additive.card_restrictedSumset_ge_of_card_ne_charZero
  ]
  corollaries := [
    Cslib.Combinatorics.Additive.card_weightedRestrictedKSumset_ge_charP,
    Cslib.Combinatorics.Additive.card_weightedRestrictedKSumset_ge_charZero,
    Cslib.Combinatorics.Additive.card_binaryWeightedRestrictedSumset_ge_charP,
    Cslib.Combinatorics.Additive.asymErdosHeilbronn_zmod_iff_prime,
    Cslib.Combinatorics.Additive.diasDaSilvaHamidoune_zmod_iff,
    Cslib.Combinatorics.Additive.erdosHeilbronn_self_zmod_iff
  ]
  review := .agentReviewed
  reviewNote := "Checked by reviewer-t1-1c-shard1 on 2026-12-11 at commit 6234d7e3c21 (not human \
    review) against AlonNathansonRuzsa1996 https://web.math.princeton.edu/~nalon/PDFS/anrf3.pdf \
    (13 pp., SHA-256 aca9b870, §1 Thm. 1.3 p. 2, §2 Thm. 2.1 pp. 2–4, §3 Thm. 3.3 p. 7) and \
    AlonNathansonRuzsa1995 https://web.math.princeton.edu/~nalon/PDFS/annr3.pdf (7 pp., SHA-256 \
    828752d1, Thm. 1 pp. 3–4, Thm. 2 p. 5). Paywalled DiasDaSilvaHamidoune1994 (original \
    exterior-algebra proof) and historical Erdős–Heilbronn credit moved out of sources. \
    Verified all 8 primary theorems and 6 corollaries."
  scope := "Over any field of prime characteristic p or characteristic 0 (generalizing the \
    papers' Z/pZ statements), proves the general Alon-Nathanson-Ruzsa polynomial-restricted \
    sumset bound via Combinatorial Nullstellensatz and deduces the Erdős-Heilbronn and k-fold \
    Dias da Silva-Hamidoune lower bounds min(p, k * |A| - k^2 + 1) together with weighted \
    variants and exact composite ZMod n characterizations. The 2-set case is covered by \
    AlonNathansonRuzsa1995 Theorem 1; the general (k + 1)-set Proposition 1.2 and Theorem 3.2 \
    of AlonNathansonRuzsa1996 are not formalized here. Historical credit: Dias da \
    Silva–Hamidoune (1994, paywalled) and the Erdős–Heilbronn conjecture."

register_result "alon-list-snevily-latin-transversals" where
  title := "Alon list-Snevily additive Latin transversal theorem"
  topic := "combinatorics"
  sources := [
    { paper := Alon2000,
      theorem := "Theorem 1.1, Theorem 1.2, Theorem 3.3 (r_i = 0), and Section 4",
      locator := "Author copy alt2.pdf (Princeton, 5 pp., SHA-256 b4eae062), §1–§2 pp. 1–2 and \
        §3–§4 p. 4" }
  ]
  theorems := [
    Cslib.Combinatorics.Additive.alon_list_snevily,
    Cslib.Combinatorics.Additive.snevily_zmod_odd_prime,
    Cslib.Combinatorics.Additive.not_snevily_zmod_even
  ]
  review := .agentReviewed
  reviewNote := "Checked by reviewer-t1-1c-shard1 on 2026-12-11 at commit 6234d7e3c21 (not human \
    review) against Alon2000 https://web.math.princeton.edu/~nalon/PDFS/alt2.pdf (5 pp., SHA-256 \
    b4eae062, §1 Thms. 1.1–1.2 p. 1, §2 proof p. 2, §3 Thm. 3.3 & §4 p. 4). Verified \
    alon_list_snevily, snevily_zmod_odd_prime, and not_snevily_zmod_even."
  scope := "Over any field K with (k! : K) ≠ 0 (characteristic 0 or prime characteristic p > k, \
    generalizing Alon's Z_p statements), for any tuple a : Fin k → K (repetitions allowed) and \
    k-element lists B i : Finset K, proves existence of pairwise distinct b i ∈ B i with \
    pairwise distinct sums a i + b i via Dyson's squared Vandermonde constant-term coefficient, \
    yielding Snevily's conjecture in ZMod p for odd primes p and its failure in even cyclic \
    groups ZMod (2m)."

register_result "olson-erdos-heilbronn-subset-sums" where
  title := "Erdős-Heilbronn subset-sum lower bound and Olson's all-residue theorem"
  topic := "combinatorics"
  sources := [
    { paper := Olson1968, theorem := unverified, locator := unverified },
    { paper := DiasDaSilvaHamidoune1994, theorem := unverified, locator := unverified },
    { paper := ErdosHeilbronn1964,
      theorem := "Theorem I (k ≥ 3√(6p) completeness) and Appendix Conjectures 1–2 (sharp 2√p \
        and centered-set S_k* subset-sum conjectures)",
      locator := "Acta Arithmetica 9(2):149–159 (IMPAN OA PDF, SHA-256 fddb6ae9), Thm. I \
        p. 149 (PDF p. 1) and Conjectures 1–2 p. 158 (PDF p. 6)" }
  ]
  theorems := [
    Cslib.Combinatorics.Additive.card_finsetSubsetSums_ge_charP,
    Cslib.Combinatorics.Additive.olson_forall_exists_nonempty_subset_sum_eq
  ]
  corollaries := [
    Cslib.Combinatorics.Additive.exists_finsetSubsetSums_card_eq_zmod,
    Cslib.Combinatorics.Additive.exists_zero_sum_free_subset_zmod
  ]
  review := .recorded
  scope := "Over any field of prime characteristic p, any finite subset A satisfies \
    |Σ(A)| >= min(p, floor((|A| + 1)^2 / 4) + 1) when 0 is excluded (proved via \
    AlonNathansonRuzsa1996 Theorem 3.3 applied to insert 0 A), and if 4p <= |A|^2 + 6 then \
    every element of ZMod p is a nonempty subset sum of A, matched by unit-exact extremal \
    subset constructions (matching S_k* in ErdosHeilbronn1964 p. 149 & Conjecture 2 p. 158). \
    Kept at .recorded because ErdosHeilbronn1964 only proves the weaker k ≥ 3√(6p) threshold \
    and conjectures the sharp bound, while paywalled Olson1968 and DiasDaSilvaHamidoune1994 \
    (which establish the sharp subset-sum bound and 4p ≤ |A|^2 + 6 threshold) were not \
    inspected locally."

register_result "tao-diagonal-slice-rank" where
  title := "Tao's diagonal tensor slice-rank theorem over arbitrary fields"
  topic := "combinatorics"
  sources := [
    { paper := Tao2016SliceRank,
      theorem := "Lemma 1 (Rank of diagonal hypermatrices)",
      locator := "Blog post (2016-05-18), Lemma 1 and proof" }
  ]
  theorems := [
    Cslib.Combinatorics.SliceRankMethod.hasOrderSliceRankLe_diagonal_iff,
    Cslib.Combinatorics.SliceRankMethod.exists_ortho_card_support_ge
  ]
  review := .agentReviewed
  reviewNote := "Checked by reviewer-t1-1c-shard1 on 2026-12-11 at commit 6234d7e3c21 (not human \
    review) against Tao2016SliceRank https://terrytao.wordpress.com/2016/05/18/\
    a-symmetric-formulation-of-the-croot-lev-pach-ellenberg-gijswijt-capset-bound/ (2016-05-18, \
    Lemma 1 and proof). Verified hasOrderSliceRankLe_diagonal_iff and \
    exists_ortho_card_support_ge."
  scope := "For every field F, finite type A, and arity k >= 2, a diagonal k-tensor with \
    nonzero diagonal entries has order-k slice rank at most r if and only if |A| <= r, proved \
    via a support-maximizing kernel vector lemma."

register_result "ellenberg-gijswijt-cap-set-bound" where
  title := "Ellenberg-Gijswijt cap-set and tri-colored sum-free exponential upper bounds"
  topic := "combinatorics"
  sources := [
    { paper := EllenbergGijswijt2017,
      theorem := "Theorem 4 (prime-field 3-AP case) and Corollary 5",
      locator := "arXiv:1605.09223v1 (30 May 2016, 4 pp., SHA-256 3cd77dda), pp. 2–3" },
    { paper := BlasiakChurchCohnGrochowNaslundSawinUmans2017,
      theorem := "Definition 3.1, Proposition 4.8, and Theorem A' / Theorem 4.14 (prime-field \
        monomial-count bound)",
      locator := "Discrete Analysis 2017:3 / arXiv:1605.06702v4 (14 Jan 2017, 27 pp., SHA-256 \
        c93f9682), §1 p. 2, §3 p. 5, §4.2 pp. 15–18, and §4.4 pp. 22–23" }
  ]
  theorems := [
    Cslib.Combinatorics.SliceRankMethod.card_tricoloredSumFree_le_lowDeg,
    Cslib.Combinatorics.SliceRankMethod.tricoloredSumFree_pow_mul_le_all_prime,
    Cslib.Combinatorics.SliceRankMethod.card_threeAPFree_le_lowDeg,
    Cslib.Combinatorics.SliceRankMethod.card_threeAPFree_zmod3_cube_le,
    Cslib.Combinatorics.SliceRankMethod.card_threeAPFree_all_odd_prime_le
  ]
  corollaries := [
    Cslib.Combinatorics.SliceRankMethod.threeAPFree_and_card_pellegrinoCap4,
    Cslib.Combinatorics.SliceRankMethod.exists_threeAPFree_zmod3_twenty_pow
  ]
  review := .agentReviewed
  reviewNote := "Checked by reviewer-t1-1c-shard1 on 2026-12-11 at commit 6234d7e3c21 (not human \
    review) against EllenbergGijswijt2017 https://arxiv.org/pdf/1605.09223v1 (4 pp., SHA-256 \
    3cd77dda, Thm. 4 pp. 2–3, Cor. 5 p. 3) and BlasiakChurchCohnGrochowNaslundSawinUmans2017 \
    https://arxiv.org/pdf/1605.06702v4 (27 pp., SHA-256 c93f9682, §1 Thm. A' p. 2, §3 Def. 3.1 \
    p. 5, §4.2 Lemma 4.7 pp. 15–16 & Prop. 4.8 p. 18, §4.4 Thm. 4.14 pp. 22–23). Pellegrino1970 \
    moved out of sources as historical credit for the 20-cap in (ZMod 3)^4. Verified all 5 \
    primary theorems and 2 corollaries."
  scope := "Specialized to prime fields ZMod p (rather than general prime-power fields F_q). \
    Bounds tri-colored sum-free sets for every prime p >= 2 and ThreeAPFree subsets of \
    (ZMod p)^n for every odd prime p by 3 * lowDegMonomialCount p n, giving division-free \
    20^n * m <= 3 * (19p)^n for tri-colored sum-free sets (universal rational-free factor \
    19/20 = 0.95 vs BCCGNU's e^{-δ} ≈ 0.94494 and J(q)^n), 5625^n * |A|^3 <= 27 * 117649^n on \
    (ZMod 3)^n, and 25^n * |A| <= 3 * (23p)^n universally, paired with Pellegrino's 20-cap in \
    (ZMod 3)^4 (historical credit: Pellegrino 1970, not in sources) and 20^m product-cap lower \
    bounds."

register_result "croot-lev-pach-zmod4-three-ap-free" where
  title := "Croot-Lev-Pach exponential 3-AP-free bound in (Z/4Z)^n"
  topic := "combinatorics"
  sources := [
    { paper := CrootLevPach2017,
      theorem := "Theorem 1, Lemma 1, and Proposition 1 (exponential upper bound in (Z/4Z)^n)",
      locator := "arXiv:1605.01506v2 (21 May 2016, 6 pp., SHA-256 52f25ee5), §1 Thm. 1 p. 2 and \
        §2 Lemma 1 pp. 2–3, Prop. 1 pp. 4–5, proof of Thm. 1 p. 5" }
  ]
  theorems := [
    Cslib.Combinatorics.SliceRankMethod.card_zmodFour_threeAPFree_le,
    Cslib.Combinatorics.SliceRankMethod.card_zmodFour_threeAPFree_cube_le
  ]
  corollaries := [
    Cslib.Combinatorics.SliceRankMethod.exists_zmodFour_threeAPFree_six_pow
  ]
  review := .agentReviewed
  reviewNote := "Checked by reviewer-t1-1c-shard1 on 2026-12-11 at commit 6234d7e3c21 (not human \
    review) against CrootLevPach2017 https://arxiv.org/pdf/1605.01506v2 (6 pp., SHA-256 \
    52f25ee5, §1 Thm. 1 p. 2, §2 Lemma 1 pp. 2–3, Prop. 1 pp. 4–5, proof p. 5). Verified \
    IsZModFourThreeAPFree, card_zmodFour_threeAPFree_le, card_zmodFour_threeAPFree_cube_le, and \
    exists_zmodFour_threeAPFree_six_pow (rational-free k = floor(2n/3) base 54^(1/3) vs paper's \
    real-optimized 4^0.926 disclosed in scope)."
  scope := "For subsets A of (ZMod 4)^n with no distinct triple satisfying x + y = 2z \
    (IsZModFourThreeAPFree), proves |A| <= 3 * 2^n * sum_{j <= n/3} choose(n, j) and \
    |A|^3 <= 27 * 54^n (base 54^(1/3) ~ 3.7798 via rational-free degree split k = floor(2n/3), \
    compared with the paper's real-optimized 4^0.926), paired with explicit 6^m constructions \
    in (ZMod 4)^(2m)."

register_result "naslund-sawin-three-sunflower-free" where
  title := "Naslund-Sawin exponential upper bound for 3-sunflower-free set families"
  topic := "combinatorics"
  sources := [
    { paper := NaslundSawin2017,
      theorem := "Theorem 3 (3-sunflower-free set-family upper bound)",
      locator := "arXiv:1606.09575v1 (30 Jun 2016, 5 pp., SHA-256 3ff6de60), §1 p. 2 and §2 \
        pp. 3–4" }
  ]
  theorems := [
    Cslib.Combinatorics.SliceRankMethod.card_uniform_threeSunflowerFree_le,
    Cslib.Combinatorics.SliceRankMethod.card_uniform_threeSunflowerFree_cube_le,
    Cslib.Combinatorics.SliceRankMethod.card_threeSunflowerFree_cube_le
  ]
  corollaries := [
    Cslib.Combinatorics.SliceRankMethod.exists_uniform_threeSunflowerFree_pow,
    Cslib.Combinatorics.SliceRankMethod.exists_threeSunflowerFree_three_pow
  ]
  review := .agentReviewed
  reviewNote := "Checked by reviewer-t1-1c-shard1 on 2026-12-11 at commit 6234d7e3c21 (not human \
    review) against NaslundSawin2017 https://arxiv.org/pdf/1606.09575v1 (5 pp., SHA-256 \
    3ff6de60, §1 Thm. 3 p. 2, §2 pp. 3–4). Verified Cslib.ContainsSunflower, all 3 primary upper \
    bounds, and both lower-bound corollaries."
  scope := "Stated directly on ¬ Cslib.ContainsSunflower 3 F for families of subsets of Fin n: \
    gives 4^n * |F|^3 <= 27 * 27^n on uniform families and \
    4^n * |F|^3 <= 27 * (n + 1)^3 * 27^n on arbitrary families (base 3 / 2^(2/3) ~ 1.8899), \
    paired with explicit 3^m lower-bound families on Fin (3m)."

register_result "ordered-field-tverberg-barany-rado-kirchberger" where
  title := "Ordered-field Wolfe, Kirchberger, Colorful Carathéodory, Tverberg, and Rado theorems"
  topic := "combinatorics"
  sources := [
    { paper := Tverberg1966, theorem := unverified, locator := unverified },
    { paper := Tverberg1981, theorem := unverified, locator := unverified },
    { paper := Sarkaria1992, theorem := unverified, locator := unverified },
    { paper := Barany1982, theorem := unverified, locator := unverified },
    { paper := BaranyOnn1997, theorem := unverified, locator := unverified },
    { paper := Rado1946, theorem := unverified, locator := unverified },
    { paper := Kirchberger1903, theorem := unverified, locator := unverified },
    { paper := Wolfe1976, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Combinatorics.OrderedFieldConvexity.exists_simplex_min_sqDist,
    Cslib.Combinatorics.OrderedFieldConvexity.kirchberger_separation,
    Cslib.Combinatorics.OrderedFieldConvexity.colorful_caratheodory,
    Cslib.Combinatorics.OrderedFieldConvexity.tverberg_partition,
    Cslib.Combinatorics.OrderedFieldConvexity.exists_rado_centerpoint
  ]
  corollaries := [
    Cslib.Combinatorics.OrderedFieldConvexity.exists_not_strictlySeparated_with_all_sub_d_add_one,
    Cslib.Combinatorics.OrderedFieldConvexity.exists_injective_no_tverberg_partition
  ]
  review := .recorded
  scope := "Purely algebraic over every ordered field K (without Real, compactness, or square \
    roots): proves Wolfe's minimum-squared-distance simplex theorem, Kirchberger's strict \
    hyperplane separation theorem (with d + 1 sharpness), Bárány's Colorful Carathéodory \
    theorem, Tverberg's theorem for every r >= 1 and d >= 0 via Sarkaria-Bárány-Onn (with \
    strictly injective (r - 1)(d + 1) sharpness), and Rado's centerpoint theorem."

register_result "shephard-stanley-zonotope-ehrhart-reciprocity-pick" where
  title := "Shephard-Stanley zonotope Ehrhart polynomial, Ehrhart-Macdonald reciprocity, and Pick"
  topic := "combinatorics"
  sources := [
    { paper := Shephard1974, theorem := unverified, locator := unverified },
    { paper := Stanley1991, theorem := unverified, locator := unverified },
    { paper := Macdonald1971, theorem := unverified, locator := unverified },
    { paper := Pick1899, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Combinatorics.OrderedFieldConvexity.card_zonotopeLatticePts_eq_eval,
    Cslib.Combinatorics.OrderedFieldConvexity.card_zonotopeLatticePts_of_isUnimodular,
    Cslib.Combinatorics.OrderedFieldConvexity.card_zonotopeRelIntLatticePts_reciprocity,
    Cslib.Combinatorics.OrderedFieldConvexity.pick_zonogon,
    Cslib.Combinatorics.OrderedFieldConvexity.pick_lattice_triangle
  ]
  review := .recorded
  scope := "For any integer generator family V : Fin m -> Fin d -> Int (including non-unimodular, \
    parallel, zero, and low-rank families), proves |(t * Z(V)) ∩ Z^d| = L_Z(t) for all t : Nat \
    with minor-gcd coefficients, relative-interior reciprocity \
    |(t * Z(V)°) ∩ Z^d| = (-1)^(rank V) L_Z(-t) for all t >= 1, unimodular specialization, and \
    2D Pick's theorem for full-rank integer zonogons and arbitrary nondegenerate lattice \
    triangles."

register_result "strong-extractor-read-once-width-lower-bound" where
  title := "Source-first standard-order ROBP width lower bound for 1-bit strong extractors"
  topic := "pseudorandomness and derandomization"
  original := true
  sources := [
    { paper := Vadhan2012,
      theorem := "Definition 6.16 (strong (k, ε)-extractor definition; background)",
      locator := "Author published PDF pseudorandomness-published-Dec12.pdf (SHA-256 bf2ce542, \
        Foundations and Trends in TCS 7(1–3), 2012), Section 6.2.1, printed p. 178 / PDF p. 181" },
    { paper := HatamiHoza2024,
      theorem := "Definitions 1.5, 3.7, and 3.8 (standard-order ROBP and seeded extractor \
        definitions; background)",
      locator := "Author copy fnt-tcs.pdf (210 pp., SHA-256 be059bfe), Section 1.5 p. 17 and \
        Section 3.4.1 pp. 89–90" }
  ]
  theorems := [
    Cslib.BranchingPrograms.card_div_rpow_lt_card_of_isStrongExtractor_factorization,
    Cslib.BranchingPrograms.rpow_lt_card_state_of_isStrongExtractor_sourceFirst_readOnce
  ]
  review := .recorded
  reviewNote := "Prior HatamiHoza2024 background definition check by reviewer-t1-1c-shard1 on \
    2026-12-11 at commit 6234d7e3c21 (https://williamhoza.com/research/papers/HH/fnt-tcs.pdf, \
    SHA-256 be059bfe, §1.5 Def. 1.5 p. 17, §3.4.1 Defs. 3.7–3.8 pp. 89–90). Author checked \
    Vadhan2012 author published PDF (SHA-256 bf2ce542, §6.2.1 Def. 6.16, printed p. 178 / PDF \
    p. 181) for the strong-extractor definition (replacing NisanZuckerman1996, which defines weak \
    seeded extractors). Generalized one-way factorization theorem, source-first ROBP corollary \
    rename, and updated citation await independent non-author PR delta review; not human review."
  scope := "Factors out the general one-way communication / factorization row-count lower bound \
    (card_div_rpow_lt_card_of_isStrongExtractor_factorization): if a strong (k, eps)-extractor \
    ext : Input -> Seed -> Output over finite nonempty types with eps < 1 - 1 / |Output| factors \
    as ext x s = g (st x) s through a finite state space S, then |Input| / 2^k < |S| (using no \
    read-once constraint within Input or Seed). Specializes to any source-first standard-order \
    ReadOnceProgram (N + r) S Bool reading N source bits before r seed bits (Fin.append x s) and \
    computing a 1-bit (Bool) strong (k, eps)-extractor with eps < 1/2, yielding 2^(N - k) < |S| \
    (rpow_lt_card_state_of_isStrongExtractor_sourceFirst_readOnce; source-first ordering is \
    essential because seed-first ROBPs need only remember the seed). Both statements hold for all \
    k : Real, with non-vacuous regime 0 < k <= log_2 |Input| (0 < k <= N for BitString N) and \
    2 <= |Output| (k > log_2 |Input| makes IsStrongExtractor vacuous; k <= 0 or |Output| = 1 makes \
    IsStrongExtractor and eps < 1 - 1 / |Output| contradictory). Library-original / folklore \
    pigeonhole consequence of the background definitions."

register_result "gaussian-poincare-and-smooth-max-bounds" where
  title := "Gaussian Poincaré inequality and smooth-max Gaussian bounds"
  topic := "probability"
  sources := [
    { paper := Pisier1986, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Probability.Gaussian.integral_sub_mean_sq_le_of_hasFDerivAt_stdGaussian,
    Cslib.Probability.Gaussian.integral_sub_mean_sq_sup'_inner_le,
    Cslib.Probability.Gaussian.integral_sup'_inner_stdGaussian_le
  ]
  review := .recorded
  scope := "Under the standard d-dimensional Gaussian measure stdGaussian, proves the \
    bounded-gradient Gaussian Poincaré inequality Var f <= L^2 via Ornstein-Uhlenbeck \
    interpolation, its log-sum-exp smooth-max corollary Var(max_{w in S} <v_w, g>) <= L^2, \
    and the finite-maximum expectation bound E[max_{w in S} <v_w, g>] <= sqrt(2 R log |S|)."

register_result "arv-lee-gaussian-matching-cover-bound" where
  title := "Arora-Rao-Vazirani / Lee l2^2 Gaussian-width matching-cover lower bound"
  topic := "combinatorics"
  sources := [
    { paper := AroraRaoVazirani2009,
      theorem := "Lemma 7 and Lemma 15 (matching-cover / core-expansion bound)",
      locator := "JACM 56(2) author PDF arvjacm.pdf (UC Berkeley, 37 pp., SHA-256 4eec57a8), \
        §3.4 Lemma 7 pp. 5:14–5:15 (§4 proof pp. 5:15–5:19) and §5 Lemma 15 p. 5:20" },
    { paper := Lee2005,
      theorem := "Lemma 4.1, Theorem 4.1 (Big Core Theorem), and Lemma 4.2",
      locator := "SODA 2005 author PDF soda05.pdf (UW, 10 pp., SHA-256 cf33ddb1), Section 4, \
        PDF pp. 7–9 (Lemma 4.1, Thm. 4.1, Lemma 4.2 on p. 8)" }
  ]
  theorems := [
    Cslib.GaussianMatchingCover.gaussian_matching_cover_sq_dist_ge,
    Cslib.GaussianMatchingCover.card_ge_exp_of_gaussian_matching_cover
  ]
  review := .agentReviewed
  reviewNote := "Checked by reviewer-t1-1c-shard1 on 2026-12-11 at commit 6234d7e3c21 (not human \
    review) against AroraRaoVazirani2009 \
    https://people.eecs.berkeley.edu/~vazirani/pubs/arvjacm.pdf (37 pp., SHA-256 4eec57a8, \
    §3.4 Lemma 7 pp. 5:14–5:15, §5 Lemma 15 p. 5:20) and Lee2005 \
    https://homes.cs.washington.edu/~jrl/papers/pdf/soda05.pdf (10 pp., SHA-256 cf33ddb1, §4 \
    PDF pp. 7–9: defs pp. 7–8, Lemma 4.1, Thm. 4.1, Lemma 4.2 p. 8, proof p. 9). Verified \
    gaussian_matching_cover_sq_dist_ge and card_ge_exp_of_gaussian_matching_cover."
  scope := "Using the Gaussian Poincaré and finite-maximum bounds from \
    Foundations.Probability.Gaussian.Poincare, proves the Arora-Rao-Vazirani / Lee l2^2 \
    matching-cover lower bound \
    eta * sqrt(eta) * sigma^2 / (8 * sqrt(2 * log |V|)) <= Delta and its exponential \
    cardinality corollary exp(eta^3 * sigma^4 / (128 * Delta^2)) <= |V| for |V| >= 3 \
    (deriving eta <= 1/2 and 0 < Delta internally; matching Lee Thm. 4.1's exp(C eps^4 t^2 / \
    log(1/delta)) scaling in sigma^4 / Delta^2 with polynomial eta^3 dependence under the \
    average-cardinality matching hypothesis)."

register_result "delsarte-binary-krawtchouk-lp-bound" where
  title := "Binary Krawtchouk polynomials, MacWilliams-Delsarte inequalities, and Delsarte LP bound"
  topic := "coding theory"
  sources := [
    { paper := Delsarte1972, theorem := unverified, locator := unverified },
    { paper := Delsarte1973, theorem := unverified, locator := unverified },
    { paper := MacWilliamsSloane1977, theorem := unverified, locator := unverified },
    { paper := McElieceRodemichRumseyWelch1977, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Code.delsarte_lp_bound,
    Cslib.Code.delsarte_lp_bound_of_coeffs,
    Cslib.Code.sum_distanceDistribution_mul_krawtchouk_nonneg,
    Cslib.Code.krawtchouk_christoffel_darboux
  ]
  review := .recorded
  scope := "Unrestricted binary codes C in (iota -> Bool): establishes Krawtchouk orthogonality, \
    symmetry, nonnegative linearization, the Christoffel-Darboux identity, MacWilliams-Delsarte \
    inequalities sum_j A_j(C) K_k(j; n) >= 0, and Delsarte's LP bound |C| <= f(0) / f_0 for \
    polynomials with nonnegative Krawtchouk coefficients (f_0 > 0) nonpositive on {d, ..., n}."

register_result "mrrw1-binary-code-rate-bound" where
  title := "First McEliece-Rodemich-Rumsey-Welch (MRRW1) finite and asymptotic code rate bound"
  topic := "coding theory"
  sources := [
    { paper := McElieceRodemichRumseyWelch1977, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Code.mrrw1_card_le,
    Cslib.Code.mrrw1_rate_le,
    Cslib.Code.eventually_rate_le_mrrw1
  ]
  corollaries := [
    Cslib.Code.krawtchouk_rayleigh_bound,
    Cslib.Code.krawtchoukSmallestRoot_le_window
  ]
  review := .recorded
  scope := "Unrestricted binary codes via Delsarte's LP bound and Jacobi Rayleigh-quotient bounds \
    on the smallest root r_1(n, t) of K_t(x; n): for codes of minimum distance at least d, \
    proves finite bounds |C| <= 2(t + 1) choose(n, t + 1) and \
    rate(C) <= H_2((t + 1)/n) + log2(n)/n whenever 1 <= t, 2(t + 1) <= n and r_1(n, t) <= d, \
    and the asymptotic first MRRW bound \
    rate(C_s) <= H_2(1/2 - sqrt(delta (1 - delta))) + eps eventually for families \
    with block length -> infty and relative minimum distance >= delta in [0, 1/2]."
