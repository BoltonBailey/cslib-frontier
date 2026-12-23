/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Automata.Transducers.Rational

/-! # Collected results: rational relations as morphic images of regular languages -/

register_result "nivat-rational-relations" where
  title := "Nivat's characterization of rational relations: ρ is computed by a rational transducer \
    iff ρ = {(h w, g w) | w ∈ R} for a regular R and morphisms h, g"
  topic := "automata theory"
  sources := [
    { paper := Yu1997,
      theorem := "Theorem 2.15",
      locator := "Vol. 1, Ch. 2, §2.4, p. 68" },
    { paper := MateescuSalomaa1997,
      theorem := "Theorem 3.8",
      locator := "Vol. 1, Ch. 4, §3.2, p. 207 (definitions on pp. 205–206)" }
  ]
  theorems := [
    Cslib.Automata.RationalTransducer.exists_translates_iff_iff
  ]
  corollaries := [
    Cslib.Automata.RationalTransducer.exists_nivat_representation
  ]
  scope := "A relation ρ ⊆ α* × β* over finite alphabets is rational when some \
    Cslib.Automata.RationalTransducer computes exactly ρ (Transducer.Translates T u v ↔ ρ u v). \
    The primary theorem exists_translates_iff_iff formalizes Yu (1997), Vol. 1, Ch. 2, §2.4, \
    Theorem 2.15, p. 68 (unrestricted iff): this holds iff there are a finite alphabet E, a \
    regular language R ⊆ E* and morphisms h : E* → α*, g : E* → β* with \
    ρ u v ↔ ∃ w ∈ R, h w = u ∧ g w = v; Yu's g and h are our h and g. Yu's finite transducers \
    read and write words on each transition, while RationalTransducer moves read and write at \
    most one letter; both define the same unrestricted rational relations, and the theorem is \
    stated for RationalTransducer. The forward direction is exists_nivat_representation, \
    specialized to singleton languages; its exact source is Mateescu–Salomaa (1997), Vol. 1, \
    Ch. 4, §3.2, Theorem 3.8, p. 207, whose a-transducer definition on pp. 205–206 uses \
    single-letter-or-ε moves and whose λ-free predicate on p. 206 is exactly IsStepNonerasing \
    for that model. Mateescu and Salomaa also distinguish the broader word-move model and \
    explain why normalizing word moves to single-letter moves can lose λ-freeness; accordingly, \
    the additional IsStepNonerasing → ε-free g clause applies only to step-nonerasing, \
    non-length-decreasing single-letter transducers, which are strictly narrower than word-move \
    ε-free a-transducers, so the ε-free converse is not covered here. The unrestricted converse \
    composes ofPreimage h, intersection with R (exists_ofInterRegular) and ofHom g."
