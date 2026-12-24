/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Automata.PDA.ContextFree
import CslibFrontier.Computability.Languages.ChomskyNormalForm.Conversion
import CslibFrontier.Computability.Languages.DeterministicContextFree

/-!
# Collected results: Context-free grammars, Chomsky normal form, and pushdown automata
-/

register_result "cfg-pda-equivalence" where
  title := "Equivalence of context-free grammars and pushdown automata across acceptance modes"
  topic := "automata theory"
  sources := [
    { paper := AutebertBerstelBoasson1997,
      theorem := unverified,
      locator := "Section 5.1" },
    { paper := Hopcroft2006,
      theorem := unverified,
      locator := "Sections 6.2–6.4" }
  ]
  theorems := [
    Language.isContextFree_iff_exists_pda,
    Language.isContextFree_iff_exists_pdaFinalState,
    Language.isContextFree_iff_exists_pdaEmptyStack,
    Language.isContextFree_iff_exists_pda_of_finite,
    Language.isContextFree_iff_exists_pdaFinalState_of_finite,
    Language.isContextFree_iff_exists_pdaEmptyStack_of_finite
  ]
  corollaries := [
    ContextFreeGrammar.language_toPDA,
    Cslib.Automata.PDA.language_toCFG,
    Cslib.Language.IsDeterministicContextFree.isContextFree
  ]
  scope := "Characterization of Mathlib's Language.IsContextFree via one-stack nondeterministic \
    pushdown automata with ε-transitions built on Cslib.Automata.MPDA and CSLib's LTS/HasTau \
    machinery under all three acceptance modes: final state and empty stack (PDA), final state \
    with arbitrary stack (PDA.FinalState), and empty stack in any state from an initial stack \
    symbol (PDA.EmptyStack). Over arbitrary alphabets the characterizations include \
    FiniteTransitions; over finite alphabets ([Finite T]) finite state and stack alphabets suffice \
    directly. Also includes language-preserving translation from DPDA (DCFL ⊆ CFL). Greibach \
    normal form and the Chomsky–Schützenberger Dyck representation are out of scope."

register_result "chomsky-normal-form-conversion" where
  title := "Every context-free grammar has an equivalent grammar in Chomsky normal form"
  topic := "automata theory"
  sources := [
    { paper := AutebertBerstelBoasson1997,
      theorem := "Theorem 3.1",
      locator := "Section 3.1 (p. 15 of the authors' preprint; printed page not verified)" },
    { paper := Sipser2013,
      theorem := "Theorem 2.9",
      locator := "Section 2.1, p. 109 (Definition 2.8 and Theorem 2.9)" }
  ]
  theorems := [
    ContextFreeGrammar.language_toChomskyNormalForm,
    Cslib.ForMathlib.ContextFreeGrammar.initial_notMem_output_toChomskyNormalForm,
    ContextFreeGrammar.exists_chomskyNormalFormGrammar,
    Language.isContextFree_iff_exists_chomskyNormalFormGrammar
  ]
  scope := "Effective conversion of every Mathlib ContextFreeGrammar with decidable equality on \
    terminals and nonterminals into a language-equivalent Cslib.ChomskyNormalFormGrammar (rules \
    A → a and A → B C plus nilRule recording S → ε; the structure field initial_notMem_output \
    excludes the start symbol S from every right-hand side when nilRule = true, while \
    toChomskyNormalForm, exists_chomskyNormalFormGrammar, and \
    isContextFree_iff_exists_chomskyNormalFormGrammar ensure S is absent from every right-hand \
    side unconditionally). The conversion matches Sipser2013's production forms and start-symbol \
    restriction (Section 2.1, p. 109, Definition 2.8) with a finite set of nonterminals used by \
    the start symbol and rules, and is stricter than AutebertBerstelBoasson1997's form, which \
    allows ε as the right member of any terminal rule. Representation difference: Sipser2013 \
    Definition 2.2 (p. 104) requires finite alphabets, whereas the ambient converted nonterminal \
    type Option (Cslib.ProperCNFNT g.NT) allows unused labels indexed by arbitrary naturals (and \
    the terminal type need not be finite). Since the rules of a ContextFreeGrammar form a Finset, \
    the conversion takes an enumeration of the rules of the intermediate proper grammar; the CYK \
    recognizer Cslib.Algorithms.Lean.CYK.cykRecognize lifts over the Trunc of such enumerations. \
    Existence over an arbitrary terminal type follows classically."
