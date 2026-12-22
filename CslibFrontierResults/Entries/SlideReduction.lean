/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Algorithms.LatticeReduction.SlideReduction

/-!
# Collected results: Blockwise slide reduction and Mordell's inequality
-/

register_result "lattice-slide-reduction" where
  title := "Blockwise slide reduction SVP/HSVP approximation, polynomial swap count, and Mordell's \
    inequality"
  topic := "algorithms"
  sources := [
    { paper := AggarwalLiNguyenStephensDavidowitz2019,
      theorem := "Fact 2.1, Lemma 2.2, Theorem 3.2, Theorem 4.2, Theorem A.1 (Gama–Nguyen \
        Theorem 1), and Mordell's inequality",
      locator := "arXiv:1908.03724v1, §2.3 Fact 2.1 (Eqs. 3–4, p. 8) & Lemma 2.2 (p. 9), §3 \
        Def. 3.1 & Thm 3.2 (pp. 11–12), §4 Def. 4.1, Mordell's inequality, & Thm 4.2 (Eqs. 5–6, \
        p. 14), and Appendix A Thm A.1 (Eqs. 7–9, p. 18)" }
  ]
  theorems := [
    Cslib.Algorithms.LatticeReduction.IsSlideReduced.isHSVPReduced,
    Cslib.Algorithms.LatticeReduction.IsSlideReduced.isSVPReduced,
    Cslib.Algorithms.LatticeReduction.IsSmallSlideReduced.minimum_projBlock_le,
    Cslib.Algorithms.LatticeReduction.IsGenSlideReduced.isHSVPReduced,
    Cslib.Algorithms.LatticeReduction.IsGenSlideReduced.isSVPReduced_of_lt,
    Cslib.Algorithms.LatticeReduction.slideReduce_isSlideReduced_of_integral,
    Cslib.Algorithms.LatticeReduction.mordell_inequality
  ]
  corollaries := [
    Cslib.Algorithms.LatticeReduction.IsTwinReduced.norm_zero_le,
    Cslib.Algorithms.LatticeReduction.IsTwinReduced.latticeDet_rpow_bounds,
    Cslib.Algorithms.LatticeReduction.gluing_svp,
    Cslib.Algorithms.LatticeReduction.gluing_hsvp,
    Cslib.Algorithms.LatticeReduction.norm_gramSchmidt_projBlock_chain,
    Cslib.Algorithms.LatticeReduction.IsSlideReduced.norm_gramSchmidt_chain,
    Cslib.Algorithms.LatticeReduction.IsSlideReduced.blockDet_chain,
    Cslib.Algorithms.LatticeReduction.slideDetPotential_ge_minNormalizedDet,
    Cslib.Algorithms.LatticeReduction.dualSwapStep_of_gramSchmidt_lt,
    Cslib.Algorithms.LatticeReduction.dualSwapStep_of_blockUpdate,
    Cslib.Algorithms.LatticeReduction.IsDualSwapStep.slideDetPotential_lt,
    Cslib.Algorithms.LatticeReduction.slideSwapCount_le,
    Cslib.Algorithms.LatticeReduction.slideReduce_li,
    Cslib.Algorithms.LatticeReduction.slideReduce_span_eq,
    Cslib.Algorithms.LatticeReduction.slideReduce_exists_isSlideReduced
  ]
  review := .agentReviewed
  reviewNote := "Same-fleet non-author agent 6-point primary-source check (0 human reviews) by \
    up-src-19224 on 2026-12-22 at commit 407854f42284, \
    https://github.com/cslib-community/cslib-frontier/pull/19224#issuecomment-7939614244, \
    against arXiv:1908.03724v1 PDF (18 pages, SHA-256 \
    c637a28814e31d7ee3f8ec7d088dde7dd9ff54e3991b4dbbf14cb80c78bbe3dd): §1 pp. 1–2, §2.1–2.3 \
    pp. 7–9 (Fact 2.1 Eqs. 3–4, Lemma 2.2), §3 Def. 3.1 & Thm 3.2 pp. 11–12, §4 Def. 4.1, \
    Mordell's inequality, & Thm 4.2 Eqs. 5–6 p. 14, §4.1 Alg. 3 norm-comparison check p. 15, \
    and Appendix A Thm A.1 Eqs. 7–9 p. 18. Visually inspected 150 DPI page PNGs (SHA-256s: \
    p1=1814bb8a89a8f915ad6643a0762149d18cc7da58bed91d1e17ce9c822901b135, \
    p2=6e33752b0c6bd025f46d95eae11d6127400389ba3751fad6cefc3708e1fa89fd, \
    p3=c998a79fb57eaaeca5e7a6a6eb22392c4b45de7e635081cf21467737832484f3, \
    p4=3a398a7d9f9a8aa464687320a72d2e1339ef8c8e93005bf4d689711633a592b3, \
    p5=2179e25db649d0ea0aadf8edb652fdd92b950e165f5634be54ce7edd13b18f86, \
    p6=c5901807bc415481d103fa8649d425fff3fa042694e40d2e8cf89ab85ecdceb6, \
    p7=58397fdd578856b7269dd4e336485df577a756647de4cc6d2e4f0637fb69d850, \
    p8=c938254574c531ac2d10b02e672d5159d365a740e99626b4e2cbf54cba4b42a8, \
    p9=15d54744f9f39e5a30534aa2b8c01567d00e5a5fa10735799fee5bf6a727e074, \
    p10=23ad552f98e557875f05dc43b0b92e604d35fe77455b03a21b244f590c7cbbc, \
    p11=fb2e88d1cd8d5bb9ec7e7086d59dbe636cf599ebebbdc211e9adbb75db8b1f3e, \
    p12=d308e64f140183163b1b518ee243de99460f2c8a1f803f36e911acde21e196b6, \
    p13=5c226597e587c83e227397f7cbcfb86bdfe1d4b04dab9a31c3d0285ddf15d351, \
    p14=6526dd434267b318d0bce1cef21bc718e20a98883cb65a8c167d53df90bf83fd, \
    p15=d8f1db2d49cdf2e6d9ea308b69861f85af1b8c451ae02f180915abc9f3f82798, \
    p16=fa1f6d18a555a8f81ff1ed8db8bc5ff62ba273408fc73be3413bc50ce8f4e88c, \
    p17=f65ec53e336b09d9e5ebc1078f5241e5c36c780db0f17e422aceb9ec8035e311, \
    p18=0e0a815160119ba50830bbfbb775d881112349e7580f7862c023a4bc60a3b05f). \
    Opened all 7 theorems, 15 corollaries, and named definitions; GamaNguyen2008 (STOC '08, \
    STOC08.pdf unreachable / paywalled) and Mordell (1944) were not inspected directly and are \
    verified via Appendix A Thm A.1 and §4 p. 14."
  scope := "Formalizes blockwise slide reduction over arbitrary real inner product spaces across \
    HermiteConstant, SlideReductionBlocks, SlideReductionLift, and SlideReduction. Covers \
    Hermite's constant (Cslib.ForMathlib.ZLattice.hermiteConstant), orthogonal projected blocks \
    (projBlock), reversed dual bases (revDualFamily), Fact 2.1 (IsTwinReduced.norm_zero_le, \
    IsTwinReduced.latticeDet_rpow_bounds), the gluing lemma (gluing_svp, gluing_hsvp), \
    Gama–Nguyen Theorem 1 / Appendix A Eqs. 7–9 (IsSlideReduced.isHSVPReduced, \
    IsSlideReduced.isSVPReduced, norm_gramSchmidt_projBlock_chain), small-rank sublinear slide \
    reduction (IsSmallSlideReduced.minimum_projBlock_le, Theorem 3.2, specializing Def. 3.1's \
    1 ≤ q ≤ k to 2 ≤ q ≤ k), generalized slide reduction (IsGenSlideReduced.isHSVPReduced and \
    conditional isSVPReduced_of_lt assuming λ₁(B) < λ₁(B_{[0..k+q)}), Theorem 4.2 Eqs. 5–6), \
    the unimodular block-lift operator blockLift and IsBlockUpdate, determinant potential \
    slideDetPotential (product over 1..⌊n/k⌋ including full-lattice det when k ∣ n, rather than \
    Alg. 3's p - 1 product on p. 15) and dual-swap step count slideSwapCount_le on integral-Gram \
    lattices, outer-round bound for slideReduce on integral-Gram lattices \
    (slideReduce_isSlideReduced_of_integral), original/supporting arbitrary-lattice termination \
    via minNormalizedDet (slideReduce_exists_isSlideReduced), exact rank-k oracle existence \
    (exactBlockSVPOracle), and Mordell's inequality (mordell_inequality for all 2 ≤ k ≤ n, §4 \
    p. 14; historical credit Mordell 1944, original paper not inspected directly; GamaNguyen2008 \
    verified via Appendix A Thm A.1 p. 18). Explicitly omits ambient size-reduction \
    (IsSizeReduced, Defs. 3.1/4.1), the 1/3-LLL dual size-reduction clause in DSVP (§2.3 p. 8, \
    weakening IsDualSVPReduced, IsSlideReduced, and slideReduce_isSlideReduced_of_integral \
    relative to full δ-DSVP), DBKZ Algorithm 1 / Theorem 2.3 (pp. 9–10), sublinear round count \
    Theorem 3.3 (p. 12), and the full non-divisible n = pk + q Algorithm 3 DBKZ-head schedule \
    and bit-size bounds (Theorem 4.3, p. 15; slideReduce implements the standard n = pk schedule \
    with the §4.1 Gram–Schmidt norm comparison). Both slideReduce and exactBlockSVPOracle are \
    noncomputable over ℝ with no bit-length representation or Word-RAM/TM runtime bounds."
