/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Classes.Padding.TallyEquiv

/-!
# Collected results: Hartmanis–Immerman–Sewelson tally equivalence
-/

register_result "tally-np-e-ne" where
  title := "E = NE if and only if every tally language in NP is in P"
  topic := "complexity classes"
  sources := [
    { paper := HartmanisImmermanSewelson1985,
      theorem := "Corollary (unrelativized tally equivalence, collapse form)",
      locator := "Information and Control 65(2–3), 1985, printed p. 162 / PDF p. 5" }
  ]
  theorems := [
    Cslib.Complexity.E_eq_NE_iff_tally,
    Cslib.Complexity.P_encUnary_eq_NP_encUnary_iff_E_eq_NE
  ]
  scope := "Collapse (contrapositive) form of the unrelativized instance of the Corollary on \
    printed p. 162 of Hartmanis–Immerman–Sewelson (1985), where the paper's EXPTIME and NEXPTIME \
    denote single-exponential time ⋃_{c > 0} TIME[2^(c·n)] and ⋃_{c > 0} NTIME[2^(c·n)] (E and NE \
    in Cslib.Complexity). E_eq_NE_iff_tally proves E encBits = NE encBits ↔ ∀ L ∈ TALLY, \
    L ∈ NP encBits → L ∈ P encBits on binary words (TALLY consists of languages of all-true bit \
    strings), and P_encUnary_eq_NP_encUnary_iff_E_eq_NE gives the equivalent unary-encoding form \
    P encUnary = NP encUnary ↔ E encBits = NE encBits. Restricted to the tally equivalence without \
    the sparse-set equivalence (Theorem 1, printed p. 163) or oracle relativization; the separate \
    one-way EXP/NEXP and arbitrary-encoding E/NE implications remain registered as \
    tally-np-exp-nexp."
