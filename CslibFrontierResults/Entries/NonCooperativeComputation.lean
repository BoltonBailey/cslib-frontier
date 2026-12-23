/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.GameTheory.Bayesian.Mediated
import CslibFrontier.GameTheory.RationalCrypto.NonCooperativeComputation

/-!
# Resilient correlated equilibria and Dodis–Rabin non-cooperatively computable functions
-/

namespace CslibFrontierResults.Entries.NonCooperativeComputation

open Cslib.GameTheory.Bayesian in
register_result "resilient-correlated-equilibrium-separations" where
  title := "Library-original separations between strict-all-gain 2-resilient ex-ante and \
    interim correlated equilibria"
  topic := "game theory"
  original := true
  sources := []
  theorems := [
    expectedPayoff_evenParityUniformCoop_parityElectionGame,
    evenParityUniformCoop_isExAnte2ResilientCE,
    not_exists_isInterim2ResilientCE_parityElectionGame,
    none_isInterim2ResilientCE_safeParityElectionGame,
    expectedPayoff_eq_zero_of_isInterim2ResilientCE_safeParityElectionGame,
    evenParityUniformSomeCoop_isExAnte2ResilientCE_safeParityElectionGame
  ]
  review := .agentReviewed
  reviewNote := "Reviewed by reviewer-assure-d05 (Gemini separate-context agent check; 0 human \
    reviews; not human review) on 2026-12-23 at commit aac324fae6 of library-original (original := \
    true; no external source locators claimed) strict-all-gain 2-resilient ex-ante vs. interim \
    correlated-equilibrium separation witnesses (parityElectionGame and safeParityElectionGame, \
    all six registered theorems) in CslibFrontier.GameTheory.Bayesian.Mediated. Preserves prior \
    outside-fleet primary-source check by reviewer-codex-edemaine-17873 on 2026-12-17 at commit \
    9d6fb75500a1 (not human review) confirming Dodis–Rabin (2007, §8.4.1, printed p. 192 and \
    footnote 3) and Abraham–Dolev–Gonen–Halpern (PODC 2006, Definition 1) use the stronger \
    per-member quantifier (∀ i ∈ C, dev i ≤ honest i), tracked as open in #7789; title and scope \
    accurately restrict this entry to the strict-all-gain model."
  scope := "Library-original separations for the strict-all-gain k-resilient correlated \
    equilibrium model (no nonempty coalition of size at most k can strictly improve every member, \
    ¬ ∀ i ∈ C, honest i < dev i) with pre-mediation shared randomness built into both \
    ExAnteCoalitionDev and InterimCoalitionDev (ex-ante deviations sample correlated local \
    switching rules without sharing recommendations; interim deviations observe pooled \
    recommendations). Motivation and comparison: Dodis–Rabin (2007, Section 8.4.1, printed p. 192 \
    and footnote 3) and Abraham–Dolev–Gonen–Halpern (PODC 2006, Definition 1) define the stronger \
    per-member k-resilience quantifier (∀ i ∈ C, dev i ≤ honest i), which Dodis–Rabin footnote 3 \
    expressly distinguishes from strict-all-gain k-resilience; these theorems do not establish a \
    separation for that per-member quantifier, which remains open (tracked in #7789). Supplies \
    library-original three-player complete-information witnesses (8-action parityElectionGame \
    and 9-action opt-out extension safeParityElectionGame) on coalitions of size at most two: \
    in parityElectionGame, the even-parity cooperation distribution evenParityUniformCoop is a \
    strict-all-gain 2-resilient ex-ante CE (evenParityUniformCoop_isExAnte2ResilientCE, proved \
    via an internal pair-sum ≤ 2 bound) paying 1 to every player \
    (expectedPayoff_evenParityUniformCoop_parityElectionGame) while no mediator is a \
    strict-all-gain 2-resilient interim CE \
    (not_exists_isInterim2ResilientCE_parityElectionGame); in the opt-out extension \
    safeParityElectionGame, all-none is a strict-all-gain 2-resilient interim CE \
    (none_isInterim2ResilientCE_safeParityElectionGame), every strict-all-gain 2-resilient \
    interim CE pays 0 to every player \
    (expectedPayoff_eq_zero_of_isInterim2ResilientCE_safeParityElectionGame), and lifting \
    evenParityUniformCoop yields a strict-all-gain 2-resilient ex-ante CE paying 1 > 0 to every \
    player (evenParityUniformSomeCoop_isExAnte2ResilientCE_safeParityElectionGame). Model \
    boundaries: (1) Mediator is a canonical direct action-recommending mediator \
    (∀ i, Option (T i)) → PMF (∀ i, S i); (2) equilibrium inequalities compare ex-ante expected \
    payoffs G.expectedPayoff (rather than per-recommendation conditional payoffs); (3) resilience \
    uses the strict-all-gain quantifier rather than the stronger per-member or Pareto-strong \
    quantifiers; and (4) for general type spaces T, ExAnteCoalitionDev permits pre-mediation \
    pooling of t|_C (which coincides with non-pooling on these complete-information witnesses \
    since T = fun _ => Unit)."

register_result "ce-minmax-payoff-lower-bound" where
  title := "Correlated equilibrium conditional payoff min-max lower bound"
  topic := "game theory"
  sources := [
    { paper := DodisRabin2007, theorem := "Claim 8.4", locator := "Section 8.4.2, p. 195" }
  ]
  theorems := [
    Cslib.GameTheory.PayoffGame.isMinimaxValue_correlatedMinMax,
    Cslib.GameTheory.PayoffGame.exists_correlatedMinMax_punisher,
    Cslib.GameTheory.PayoffGame.correlatedMinMax_le_condPayoff
  ]
  scope := "Finite complete-information strategic payoff games G : PayoffGame ι S with nonempty \
    finite action spaces (∀ j, Nonempty (S j)). Defines player i's correlated min-max value \
    v_i = inf_{z_{-i} ∈ Δ(S_{-i})} max_{a ∈ S i} u_i(a, z_{-i}) (PayoffGame.correlatedMinMax), \
    proves via von Neumann's minimax theorem (exists_isMinimaxValue) that v_i equals the \
    opponent-vs-player zero-sum value and is attained by a correlated punishment profile z_{-i} \
    (exists_correlatedMinMax_punisher), and proves Claim 8.4: for every correlated equilibrium σ \
    of G.toCostGame and every action a in the support of σ's i-th marginal \
    (0 < marginalWeight σ i a), the conditional expected payoff condPayoff G σ i a is at least \
    G.correlatedMinMax i. The cryptographic MPC punishment preamble built on Claim 8.4 in \
    Section 8.4.2 is not formalized here."

register_result "ncc-functions-characterization" where
  title := "Characterization of non-cooperatively computable (NCC) functions"
  topic := "game theory"
  sources := [
    { paper := DodisRabin2007, theorem := "Theorem 8.6 and Footnote 8",
      locator := "Section 8.5.1, pp. 197–199" }
  ]
  theorems := [
    Cslib.GameTheory.RationalCrypto.IsDominated.isReversible,
    Cslib.GameTheory.RationalCrypto.isNCC_iff_not_dominated_and_not_reversible,
    Cslib.GameTheory.RationalCrypto.not_isNCC_parity,
    Cslib.GameTheory.RationalCrypto.not_isNCC_or,
    Cslib.GameTheory.RationalCrypto.not_isNCC_and,
    Cslib.GameTheory.RationalCrypto.isNCC_majority
  ]
  scope := "Single-output deterministic functions f : (∀ i, T i) → O over finite player sets ι \
    with 2 ≤ Fintype.card ι, finite input spaces T i, prior D (IsMixedStrategy D), and \
    correctness/exclusivity utilities u : ι → (ι → Bool) → ℝ satisfying high-correctness priority \
    (HighCorrectnessPriority u D, equivalent by highCorrectnessPriority_iff_minProb to \
    u_i(c) > (1 - ε) u_i(c') + ε u_i(c'') at ε = min_t D t, which together with \
    CorrectnessExclusivity u automatically implies full support ∀ t, 0 < D t via \
    HighCorrectnessPriority.pos; the necessity-only witnesses not_isNCC_parity, not_isNCC_or, and \
    not_isNCC_and assume ∀ t, 0 < D t directly without HighCorrectnessPriority). \
    IsNCC (Definition 8.5) is stated as PayoffGame.IsPureNash (honestProfile fallback) on the \
    mediated game mediatedGame f u D over deterministic (report : T i → Option (T i), \
    interpret : T i → Option O → O) deviations (which by linearity of expectation is equivalent \
    to mixed/behavioral deviations). Non-constancy (∃ t₁ t₂, f t₁ ≠ f t₂) replaces the source's \
    stronger p. 197 standing assumption EveryInputMatters f (proved to imply non-constancy via \
    EveryInputMatters.exists_ne), and Theorem 8.6 holds uniformly in the honest error-fallback \
    rule fallback. The coalitional k-NCC extension (isKNCC_iff_not_kDominated_and_not_kReversible \
    and isKNCC_majority_iff, after 'Collusions' on p. 199) is proved in the same module as a \
    library extension and omitted from this numbered-theorem entry."

end CslibFrontierResults.Entries.NonCooperativeComputation
