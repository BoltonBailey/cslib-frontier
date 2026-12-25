/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Classes.P.CFGEmptiness
import CslibFrontier.Computability.Languages.Emptiness

/-! # Collected results: emptiness of context-free grammars -/

register_result "context-free-emptiness-in-p" where
  title := "Emptiness of context-free grammars is in P"
  topic := "structural complexity"
  original := true
  sources := []
  theorems := [
    Cslib.Complexity.cfgEmptiness_mem_P
  ]
  corollaries := [
    Cslib.Complexity.cfgNonemptiness_mem_P
  ]
  review := .externalAgentReviewed
  reviewNote := "Independent formulation (original := true, sources := []); independent \
    non-author Codex agent primary-source check at commit \
    88e661918dfa673f8958d332d594abc44c391dd0 \
    (https://github.com/cslib-community/cslib-frontier/pull/22289#issuecomment-8056573000; \
    agent review, not human review, 0 human reviews) confirmed that Sipser2013 (3rd ed., §4.1, \
    Theorem 4.8, p. 199) gives the marking procedure and decidability without a polynomial-time \
    bound, making this native multi-tape Turing machine P membership theorem an independent \
    strengthening. All Lean theorem statements and proof bodies in CslibFrontier/ are unchanged \
    since commit 88e661918dfa673f8958d332d594abc44c391dd0."
  scope := "Independent formulation (original := true) strengthening the marking procedure of \
    Sipser2013 (3rd ed., §4.1, Theorem 4.8, p. 199; see context-free-emptiness-decidable) to \
    polynomial time on native deterministic binary multi-tape Turing machines (Theorem 4.8 \
    supplies no resource bound). The grammar is the input (ListGrammar T): an initial Nat \
    nonterminal in binary (encNat) and a framed finite list of rules, with terminals of any type \
    T under any injective binary encoding (encT : T ↪ List Bool); ambient symbol types may be \
    infinite, with only finitely many symbols occurring in a grammar, and ListGrammar.toGrammar \
    deduplicates rules into a Finset. Running generatingNTs synchronously for rules.length rounds \
    keeps every intermediate mark list restricted to rule left-hand sides, yielding polynomial \
    time and space in the length of the encoded grammar without an explicit exponent. Typed-input \
    scope: guarantees apply to encoded ListGrammar T values without a string parser or formal \
    translation for Sipser's §3.3 convention rejecting malformed strings."

register_result "context-free-emptiness-decidable" where
  title := "Emptiness of context-free grammars is decidable"
  topic := "formal languages"
  sources := [
    { paper := Sipser2013,
      theorem := "Theorem 4.8",
      locator := "3rd ed., §4.1, p. 199" }
  ]
  theorems := [
    Cslib.Language.ListGrammar.computablePred_language_eq_zero
  ]
  corollaries := [
    Cslib.ForMathlib.ContextFreeGrammar.mem_generatingNTs_iff,
    Cslib.Language.ListGrammar.computablePred_language_nonempty
  ]
  review := .externalAgentReviewed
  reviewNote := "Independent non-author Codex agent primary-source check at commit \
    88e661918dfa673f8958d332d594abc44c391dd0 \
    (https://github.com/cslib-community/cslib-frontier/pull/22289#issuecomment-8056573000; \
    agent review, not human review, 0 human reviews): checked Sipser2013 (3rd ed., §4.1, \
    Theorem 4.8 and proof, printed p. 199; also Definition 2.2 p. 104 and §3.3 p. 185) against \
    course scan PDF excerpts \
    (https://www.cs.swarthmore.edu/~fontes/cs46/20s/misc/Sipser-ch4.pdf#page=4). \
    All Lean theorem statements and proof bodies in CslibFrontier/ are unchanged since commit \
    88e661918dfa673f8958d332d594abc44c391dd0."
  scope := "Deterministic decidability of emptiness (E_CFG) matching Sipser2013 (3rd ed., §4.1, \
    Theorem 4.8, p. 199) at the typed CFG decision-problem level, with no resource bound. \
    Headline computablePred_language_eq_zero (and corollary computablePred_language_nonempty) \
    states decidability as Mathlib's ComputablePred on ListGrammar T (an initial Nat nonterminal \
    and a finite rule list, deduplicated into a Finset by ListGrammar.toGrammar) over any \
    Primcodable terminal type T (ambient symbol types may be infinite, with finitely many \
    occurring in a grammar). Proof marking characterization mem_generatingNTs_iff holds for every \
    Mathlib ContextFreeGrammar with DecidableEq on nonterminals and a list of its rules: \
    generatingNTs runs generatingRound synchronously for rules.length rounds (rather than \
    scanning until stabilization) and marks a nonterminal iff it derives a word of terminals \
    (including ε). Typed-input scope: operates on typed/encoded ListGrammar T values rather than \
    Sipser's §3.3 string encoding (which rejects malformed strings), with no string parser or \
    formal string-encoding translation."
