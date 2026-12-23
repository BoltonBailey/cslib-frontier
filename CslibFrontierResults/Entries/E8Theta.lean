/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Analysis.Lattice.E8Theta

/-! # Collected results: `Θ_{E₈} = E₄` and exact spherical shell counts of `E₈` -/

register_result "e8-theta-shell-counts" where
  title := "Theta series of the E₈ lattice equals E₄ and exact spherical shell counts 240 σ₃(a)"
  topic := "number theory"
  sources := [
    { paper := Zagier2008,
      theorem := "§3.2 (Λ₈ = E₈, Θ_{Λ₈} = E₄, and r_{E₈}(2n) = 240 σ₃(n) for n ≥ 1); \
        with §1.3 Prop. 2 Cor. 1 eq. (7), §2.1 Prop. 4 Cor., §2.2 Prop. 5 eq. (13), and \
        §3.1 eq. (32)",
      locator := "In The 1-2-3 of Modular Forms (2008), author PDF fulltext.pdf (printed = PDF \
        pp. 1–103), §3.2 pp. 31–34 (E₈, Θ_{Λ₈} = E₄, and 240 σ₃(n) on p. 34; zero vector on \
        p. 33); dim M₄(Γ₁) = 1 on pp. 10, 15, 18; E₄ expansion on pp. 16–17; θ₃, θ₄, θ₂ on \
        pp. 27–28" }
  ]
  theorems := [
    Cslib.ForMathlib.ZLattice.e8ThetaForm_eq_E4,
    Cslib.ForMathlib.ZLattice.e8Lattice_shell_ncard_pos,
    Cslib.ForMathlib.ZLattice.e8Lattice_shell_ncard,
    Cslib.ForMathlib.ZLattice.e8Lattice_shell_zero
  ]
  corollaries := [
    Cslib.ForMathlib.ZLattice.dualSubmodule_e8Lattice_eq,
    Cslib.ForMathlib.ZLattice.hasSum_e8ThetaForm,
    Cslib.ForMathlib.ZLattice.e8ThetaForm_hasSum_qExpansion
  ]
  review := .agentReviewed
  reviewNote := "Reviewed by reviewer-assure-d05 (Gemini separate-context primary-source check; 0 \
    human reviews; not human review) on 2026-12-23 at commit aac324fae6 against Zagier2008 \
    (https://people.mpim-bonn.mpg.de/zagier/files/doi/10.1007/978-3-540-74119-0_1/fulltext.pdf, \
    103 pp., printed = PDF pp. 1–103, SHA-256 \
    95a76c0978676f85833317a553aaa0df91f4dd3545139bf89647b272fe83e33b: §1.3 Prop. 2 Cor. 1 eq. (7) \
    p. 10, §2.1 Prop. 4 Cor. p. 15 / p. 18, §2.2 Prop. 5 eq. (13) pp. 16–17, §3.1 eq. (32) pp. \
    27–28, and §3.2 eq. (36) & E₈ shell counts pp. 31–34). Checked e8ThetaForm_eq_E4, \
    e8Lattice_shell_ncard_pos, e8Lattice_shell_ncard, and e8Lattice_shell_zero in \
    CslibFrontier.Foundations.Analysis.Lattice.E8Theta."
  scope := "Covers the concrete even unimodular lattice e8Lattice = D₈⁺ in EuclideanSpace ℝ \
    (Fin 8) (reusing SiegelWeilEisenstein.lean), its self-duality dualSubmodule_e8Lattice_eq, \
    the weight-4 level-1 modular form e8ThetaForm = (θ₃⁸ + θ₄⁸ + θ₂⁸) / 2, its unconditional \
    lattice-sum identity hasSum_e8ThetaForm and shell-grouped q-expansion \
    e8ThetaForm_hasSum_qExpansion, the modular-form identity e8ThetaForm_eq_E4 (Θ_{E₈} = E₄), \
    the singleton zero shell e8Lattice_shell_zero, and exact spherical shell cardinalities \
    e8Lattice_shell_ncard_pos and e8Lattice_shell_ncard giving r_{E₈}(2a) = 240 * σ 3 a for all \
    a ≥ 1 (and 1 at a = 0). Zagier §3.2's uniqueness of E₈ up to isomorphism among rank-8 even \
    unimodular lattices, general rank-8k asymptotics (Proposition 12, p. 33), rank-16 \
    identities (r_{Λ₈⊕Λ₈} = r_{Λ₁₆} = 480 σ₇, p. 34), and rank-24 Niemeier / Leech lattice \
    classification (p. 34) are outside scope."
