/-
Copyright (c) 2026 Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Olivia Daniels
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Classes.Oracle.TwoQueries.SeedTest
import CslibFrontier.Computability.Complexity.Classes.Oracle.TwoQueries.Sigma2Form
import CslibFrontier.Computability.Complexity.Classes.Oracle.TwoQueries.SigmaTwoCollapse

/-! # Collected results: Section 6 assembly step of Fortnow's two-queries collapse (Theorem 1
open) -/

register_result "fortnow-two-queries-collapse" where
  title := "Fortnow: Section 6 assembly step deriving PH = P^{NP[1]} from PNPCollapse, \
    Σ₂ ⊆ ZPP^NP, HardTablePRG, and WinWin (Theorem 1 open)"
  topic := "oracle complexity"
  sources := [
    { paper := Fortnow2026,
      theorem := "Section 6 assembly step of Theorem 1 (not Theorem 1 itself, which remains \
        open)",
      locator := "Preprint of December 2026, revision 0325a7f45061 of fortnow/AI-Papers, \
        Section 6, pp. 8-9 (assembly step of Theorem 1 stated on pp. 1-2; Theorem 2 and \
        Theorem 3 on p. 3, Lemma 8 and Corollary 9 on p. 5 and Lemma 10 on p. 6 are used)" }
  ]
  theorems := [
    Cslib.Complexity.TwoQueries.PH_eq_PNPOne_of_pnpCollapse_of_winWin
  ]
  corollaries := [
    Cslib.Complexity.TwoQueries.sigma_two_subset_PNPOne_of_pnpCollapse_of_winWin,
    Cslib.Complexity.TwoQueries.sigma_two_subset_PNP_of_pnpCollapse_of_winWin,
    Cslib.Complexity.TwoQueries.sigma_two_normal_form,
    Cslib.Complexity.TwoQueries.seedTest_eq_true_iff,
    Cslib.Complexity.TwoQueries.exists_seed_of_fooling
  ]
  review := .recorded
  reviewNote := "Not yet checked against the source by a non-author. The source is an \
    unrefereed preprint of December 2026 (AI-assisted by its own account)."
  scope := "Formalizes only the Section 6 assembly step of Fortnow2026, falling short of \
    Theorem 1 (TwoQueryHypothesis -> PH = P^{NP[1]}). Theorem 1 remains open until \
    TwoQueryHypothesis -> PNPCollapse, TwoQueryHypothesis -> SigmaP 2 encBits ⊆ ZPPNP encBits, \
    HardTablePRG, and WinWin are proved. Specifically, PH_eq_PNPOne_of_pnpCollapse_of_winWin is \
    conditional on four unproved Prop premises: PNPCollapse (P^NP ⊆ P^{NP[1]}, which gives \
    TwoQueryHypothesis by PNPCollapse.twoQueryHypothesis) and an unconditional inclusion \
    Σ₂ ⊆ ZPP^NP (which the paper derives from P^{NP[1]} = P^{NP[2]} via Buhrman-Fortnow and \
    Cai's theorem, not proved here); HardTablePRG (Theorem 3 of the paper, a pseudorandom \
    generator from one hard truth table after Impagliazzo-Wigderson, Kabanets-van Melkebeek, \
    and Umans, not proved here); and WinWin (Section 5, Lemma 10, the main technical lemma of \
    the unrefereed preprint itself, stated only as an unproved Prop definition). Three \
    departures from the paper's auxiliary statements: HardTablePRG is stated with the absolute \
    value of the difference of the acceptance fractions (the PDF text lacks it, and Section 6 \
    needs the lower-bound direction) and only for unit fractions δ = 1/e (Section 6 uses \
    δ = 1/(4d)); and the requests of Lemma 8 and the gap of Lemma 10 are at least as long as \
    the paper's bounds rather than having exact equality. The Section 6 assembly places a Σ₂ \
    language x ∈ A ⇔ ∃ y, f (x, y) ∉ SAT (sigma_two_normal_form) in P^NP via the Lemma 8 \
    predicates T₀, T₁ (sampling), the assumed WinWin oracle algorithm, and one final NP check \
    using gap_decoding or seedTest (seedTest_eq_true_iff, exists_seed_of_fooling), hence in \
    P^{NP[1]} by PNPCollapse (sigma_two_subset_PNPOne_of_pnpCollapse_of_winWin), collapsing \
    PH = Σ₂ = P^{NP[1]} via P^NP ⊆ Σ₂ ∩ Π₂."
