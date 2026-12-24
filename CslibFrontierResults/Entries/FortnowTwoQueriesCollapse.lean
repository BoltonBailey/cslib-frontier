/-
Copyright (c) 2026 Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Olivia Daniels
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Classes.Oracle.TwoQueries.HardTable
import CslibFrontier.Computability.Complexity.Classes.Oracle.TwoQueries.SeedTest
import CslibFrontier.Computability.Complexity.Classes.Oracle.TwoQueries.Sigma2Form
import CslibFrontier.Computability.Complexity.Classes.Oracle.TwoQueries.SigmaTwoCollapse

/-! # Collected results: `P^{NP[1]} = P^{NP[2]}` collapses the hierarchy, given Theorems 2 and 3 and
the win-win lemma -/

register_result "fortnow-two-queries-collapse" where
  title := "Fortnow: P^{NP[1]} = P^{NP[2]} implies PH = P^{NP[1]}, given Theorem 2, the \
    hard-table generator of Theorem 3 and the win-win Lemma 10"
  topic := "oracle complexity"
  sources := [
    { paper := Fortnow2026,
      theorem := "Theorem 1 (P^{NP[1]} = P^{NP[2]} implies PH = P^{NP[1]}) and its proof in \
        Section 6",
      locator := "Preprint of December 2026, revision 0325a7f45061 of fortnow/AI-Papers, \
        Theorem 1 (stated on pp. 1-2) and its proof in Section 6, pp. 8-9; Theorem 2 and \
        Theorem 3 on p. 3, Lemma 8 and Corollary 9 on p. 5 and Lemma 10 on p. 6 are used" }
  ]
  theorems := [
    Cslib.Complexity.TwoQueries.PH_eq_PNPOne
  ]
  corollaries := [
    Cslib.Complexity.TwoQueries.sigma_two_subset_PNPOne,
    Cslib.Complexity.TwoQueries.sigma_two_subset_PNP,
    Cslib.Complexity.TwoQueries.sigma_two_normal_form,
    Cslib.Complexity.TwoQueries.seedTest_eq_true_iff,
    Cslib.Complexity.TwoQueries.exists_seed_of_fooling
  ]
  review := .recorded
  reviewNote := "Not yet checked against the source by a non-author. The source is an \
    unrefereed preprint of December 2026 (AI-assisted by its own account)."
  scope := "This theorem is conditional on four named hypotheses and says nothing about \
    whether any of them holds: PNPCollapse (P^NP ⊆ P^{NP[1]}, which gives the two-queries \
    hypothesis P^{NP[2]} ⊆ P^{NP[1]} by PNPCollapse.twoQueryHypothesis) and Σ₂ ⊆ ZPP^NP, \
    which the paper obtains from P^{NP[1]} = P^{NP[2]} by Theorem 2 of Buhrman and Fortnow \
    and Cai's theorem, cited and not proved here; HardTablePRG, which is Theorem 3 of the paper \
    (a pseudorandom generator from one hard truth table, after Impagliazzo and Wigderson, \
    Kabanets and van Melkebeek, and Umans), also not proved here; and WinWin, which is Lemma 10 \
    of the paper (Section 5, the win-win lemma built on a succinct tableau formula), a result \
    of the unrefereed preprint itself and not of the literature, stated as a hypothesis and not \
    yet formalized. \
    The statements are therefore the paper's Theorem 1 with those theorems as hypotheses, not \
    a proof from P^{NP[1]} = P^{NP[2]} alone, and they are not stand-ins for it. Three \
    departures from the paper's statements: HardTablePRG is stated with the absolute value of \
    the difference of the acceptance fractions (the PDF text lacks it, and Section 6 needs the \
    lower-bound direction) and only for the unit fractions δ = 1/e (the paper's Theorem 3 is \
    for every δ > 0, and Section 6 uses δ = 1/(4d)), which makes the hypothesis weaker; and \
    the requests of Lemma 8 and the gap of Lemma 10 are at least \
    as long as the paper's bounds, where the paper has exactly that length (for the requests, \
    the guarantee of exists_pad that Corollary 9 uses); the exact lengths are not formalized \
    and only the lower bounds are used. The proof follows Section \
    6: for a Σ₂ language x ∈ A ⇔ ∃ y, f (x, y) ∉ SAT (sigma_two_normal_form), the sampling \
    Lemma 8 (sampling) and Corollary 9 (sampling_decode), recorded in the entry for the \
    sampling lemma, give NP predicates T₀ and T₁ that decide A where they hold and, \
    otherwise, requests of which at least 3/8 are gaps; the \
    algorithm of WinWin on x, h = 2^(s a) and a table length 2^(k a) with h^d = 2^(k a) then \
    returns the value of A (x), a gap, or a hard truth table, and one NP question settles each \
    case (for a hard table the verifier is run on the outputs of the generator for every seed, \
    seedTest, whose correctness is seedTest_eq_true_iff and exists_seed_of_fooling). The \
    resulting algorithm is in P^NP, hence in P^{NP[1]} by PNPCollapse \
    (sigma_two_subset_PNPOne), and PH = Σ₂ = P^{NP[1]} follows from Σ₂ ⊆ P^NP ⊆ Σ₂ ∩ Π₂. \
    Lemma 10 itself, the unconditional direction of Theorem 15 and the other results of \
    Section 7 beyond those of the other entries are not part of this entry."
