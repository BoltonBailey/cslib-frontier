/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.PCP.TwoProverGame.XORGameGrothendieck

/-!
# Collected results: Grothendieck-constant bound on quantum advantage in XOR games
-/

open Cslib.PCP.TwoProverGame in
register_result "chtw-xor-game-grothendieck-bound" where
  title := "Cleve–Høyer–Toner–Watrous: Grothendieck-constant bound on quantum advantage in \
    XOR games"
  topic := "nonlocal games"
  sources := [
    { paper := CleveHoyerTonerWatrous2004,
      theorem := "Proposition 5, Definition 6, Theorem 7",
      locator := "arXiv:quant-ph/0404076v2 (Jan. 11, 2010), Sec. 3.1 p. 5 and \
        Sec. 5.3 pp. 14-17" },
    { paper := Grothendieck1953,
      theorem := "Théorème 1, Corollaire 3",
      locator := "Bol. Soc. Mat. São Paulo 8 (1953) / Resenhas IME-USP 2(4) (1996) facsimile, \
        Sec. 4 No. 2, pp. 59-61" }
  ]
  theorems := [
    quantumValue_sub_trivialWinProb_le_krivineConstant,
    grothendieck_of_xorGame_bound,
    sqrt_two_le_of_xorGame_bound
  ]
  corollaries := [
    xorWeightMatrix_inftyToOneNorm,
    trivialWinProb_le_value,
    quantumValue_sub_trivialWinProb_le_of_grothendieck,
    xorGame_quantumValue_sub_half_le_krivineConstant,
    quantumValue_sub_trivialWinProb_chsh
  ]
  review := .agentReviewed
  reviewNote := "Independent agent primary-source check by up-srccheck-batch-b (not human review); \
    separate from ordinary independent code review. Verified against CleveHoyerTonerWatrous2004 \
    arXiv:quant-ph/0404076v2 (SHA-256 8b3f76df, Sec. 3.1 p. 5, Sec. 5.3 Prop. 5, Def. 6, Thm. 7 \
    pp. 14-17) and Grothendieck1953 Resenhas IME-USP facsimile of Bol. Soc. Mat. São Paulo 8 \
    (SHA-256 0df8f46c, Sec. 4 No. 2 Thm. 1 & Cor. 3 pp. 59-61). Krivine1979 \
    (Adv. Math. 31(1):16-30) is paywalled/unverified; Krivine's explicit bound \
    K_Kriv = pi/(2*log(1+sqrt(2))) was cross-checked in his open 1977-1978 Numdam seminar \
    precursor (SAF_1977-1978____A1_0, SHA-256 43960d5a, Thm. 2 & Cor. pp. I-II.10-11)."
  scope := "For every finite binary XOR game G on nonempty finite question sets X and Y, proves \
    that its signed question-weight matrix satisfies ‖W‖_{∞→1} = 2 * (ω_c(G) - τ(G)) and that \
    ω*(G) - τ(G) ≤ K_Kriv * (ω_c(G) - τ(G)) where K_Kriv = π / (2 * log (1 + √2)) is Krivine's \
    explicit constant (Krivine 1979, Adv. Math. 31(1), paywalled; cross-checked in his 1977–1978 \
    Numdam seminar precursor, SHA-256 43960d5a), using Tsirelson's unit-vector characterization \
    and Cslib.ForMathlib.Matrix.grothendieck_inequality (while \
    quantumValue_sub_trivialWinProb_le_of_grothendieck \
    abstracts over any valid Grothendieck constant K). Also proves the converse (any uniform \
    XOR-game constant K yields a valid real Grothendieck constant for all finite real \
    matrices) and CHSH sharpness √2 ≤ K."
