/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.AbiteboulVianu.Ordered

/-!
# Collected results: ordered `FO(PFP) = PSPACE` and ordered `FO(LFP) = FO(PFP) ↔ P = PSPACE`
-/

register_result "ordered-fo-pfp-captures-pspace" where
  title := "Ordered FO(PFP) = PSPACE and ordered FO(LFP) = FO(PFP) iff P = PSPACE"
  topic := "descriptive complexity"
  sources := [
    { paper := Libkin2004,
      theorem := "Theorem 10.15 and Corollary 11.27 (ordered equivalence LFP+< = PFP+< iff \
        PTIME = PSPACE)",
      locator := "Author PDF fmt.pdf (Feb. 7, 2012), Section 10.4, printed p. 194 / PDF p. 206; \
        Section 11.5, printed p. 231 / PDF p. 243" }
  ]
  theorems := [
    Cslib.Logic.FO.Ordered.PFPDefinable.of_encodedLanguage_mem_PSPACE,
    Cslib.Logic.FO.Ordered.pfpDefinable_iff_encodedLanguage_mem_PSPACE,
    Cslib.Logic.FO.Ordered.forall_lfpDefinable_iff_pfpDefinable_iff_P_eq_PSPACE
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author agent audit by reviewer-t1-1c-shard5 on 2026-12-11 at \
    commit 6234d7e3c2 (not human review). Checked all three theorems and opened PFPDefinable, \
    LFPDefinable, PFP.ModelChecker.eval, modelChecker, and native ComputableInPolySpace \
    certificates against Libkin2004 author PDF fmt.pdf dated Feb. 7, 2012 \
    (https://homepages.inf.ed.ac.uk/libkin/fmt/fmt.pdf, SHA-256 dac2cdd4): Section 10.4 \
    Theorem 10.15 (printed p. 194 / PDF p. 206) and Section 11.5 Corollary 11.27 (printed \
    p. 231 / PDF p. 243). Springer 2004 print pagination and historical references Vardi1982 / \
    Immerman1999 were not inspected."
  scope := "Canonically ordered finite relational structures (size ≥ 2, built-in ≤, BIT, 0, 1, \
    max) and native multi-tape PSPACE encStructure / P encBits. Proves PSPACE ⊆ FO(PFP) by \
    single-configuration simulation over Fin (n ^ k) (freezing on acceptance and oscillating on \
    rejection), combines it with CslibFrontier.Computability.Complexity.Classes.PSPACE.FirstOrder \
    to obtain FO(PFP) = PSPACE on ordered structures (historical credit: Vardi1982 and \
    Immerman1999 Ch. 10 §10.2, paywalled/unverified at item level), and combines with \
    Immerman–Vardi (FO(LFP) = P) to obtain the ordered equivalence (∀ L [L.IsRelational] K, \
    LFPDefinable K ↔ PFPDefinable K) ↔ P encBits = PSPACE encBits. The unordered Abiteboul–Vianu \
    theorem (LFP = PFP ↔ P = PSPACE without built-in order, Libkin Theorem 11.26; \
    AbiteboulVianu1995) is proved separately in \
    CslibFrontier.Computability.Complexity.AbiteboulVianu.Unordered."
