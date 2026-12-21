/-
Copyright (c) 2026 Edward Lockhart, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart, Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Circuit.StraightLineProgram

/-! # Collected results: Babai–Szemerédi reachability theorem -/

register_result "babai-szemeredi-reachability" where
  title := "Babai–Szemerédi reachability theorem: (1 + ⌊log₂ |G|⌋)² straight-line programs"
  topic := "algebraic complexity"
  sources := [
    { paper := BabaiSzemeredi1984,
      theorem := unverified,
      locator := unverified },
    { paper := Fleischer2022,
      theorem := "Lemma 4.5 (Reachability Lemma)",
      locator := "Theory of Computing, Vol. 18 (8), 2022, Section 4.2, p. 10" }
  ]
  theorems := [Cslib.Group.StraightLineProgram.babai_szemeredi_reachability]
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet agent source check by coordinator-codex-21e9f5b9 against \
    Fleischer, The Cayley Semigroup Membership Problem, Theory of Computing 18(8), 2022, \
    publisher PDF, Section 4.2, p. 10, Lemma 4.5 (Reachability Lemma) and the preceding \
    straight-line program definition, opening groupSignature, groupInterpretation and the pinned \
    Circuit definition, in \
    https://github.com/cslib-community/cslib-frontier/pull/9383#pullrequestreview-6162617191. \
    In-fleet agent source check of the same passages by source-check-jetski-38f7-9383 in \
    https://github.com/cslib-community/cslib-frontier/pull/9383#issuecomment-7413759093. \
    BabaiSzemeredi1984 was not read by either check and remains unverified."
  scope := "For every finite group G, subset S : Set G, and g ∈ Subgroup.closure S, there exists \
    a group straight-line circuit c : Circuit (groupSignature S) 0 1 of size at most \
    (1 + Nat.log 2 (Nat.card G)) ^ 2 evaluating to g via \
    c.eval (groupInterpretation Subtype.val) Fin.elim0 0 = g. Matches the straight-line length \
    bound (log₂ |G| + 1)² of Fleischer2022 (Theory of Computing, Vol. 18 (8), 2022, Section 4.2, \
    Lemma 4.5, p. 10; credited to BabaiSzemeredi1984), sharpened to the integer floor \
    Nat.log 2 (Nat.card G) and generalized to arbitrary subsets S : Set G and elements \
    g ∈ Subgroup.closure S. Circuit size counts every gate (one, gen, inv, mul) 1-for-1; \
    GroupOp.one handles g = 1 (including 1 ∈ Subgroup.closure ∅ in size 1), while every \
    constructed circuit for g ≠ 1 uses only gen, inv, and mul. Abstract finite-group existence \
    bound without black-box oracle encoding or algorithmic running-time claims. The paywalled \
    FOCS 1984 proceedings PDF of BabaiSzemeredi1984 was not inspected directly and is recorded as \
    unverified."
