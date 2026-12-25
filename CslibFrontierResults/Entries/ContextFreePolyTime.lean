/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Classes.P.ContextFree
import CslibFrontier.Computability.Languages.ChomskyNormalForm.Size

/-! # Collected results: context-free languages in polynomial time -/

register_result "context-free-languages-in-p" where
  title := "Context-free languages are in P"
  topic := "structural complexity"
  sources := [
    { paper := Sipser2013,
      theorem := "Theorem 7.16 (CFL ⊆ P) and Theorem 4.9 (decidability of CFLs)",
      locator := "3rd ed., §7.2, pp. 290–291 (Theorem 7.16); §4.1, p. 200 (Theorem 4.9)" }
  ]
  theorems := [
    Cslib.Complexity.mem_P_of_isContextFree,
    Cslib.Language.IsContextFree.computablePred
  ]
  corollaries := [
    Cslib.Complexity.mem_P_encBits_of_isContextFree
  ]
  review := .externalAgentReviewed
  reviewNote := "Independent non-author Codex agent primary-source check at commit \
    dcc868b8e7a4041dd9913c79b9c1f32a77e9d7b1 \
    (https://github.com/cslib-community/cslib-frontier/pull/22257#issuecomment-8055278419; \
    agent review, not human review, 0 human reviews): checked Sipser2013 (3rd ed.) against \
    course PDF excerpts for Theorem 7.16 (§7.2, pp. 290–291, \
    https://www.cs.swarthmore.edu/courses/CS46/CS46website21/misc/CNF-alg.pdf#page=1) for \
    CFL ⊆ P, Theorem 4.9 (§4.1, p. 200, \
    https://www.cs.swarthmore.edu/~fontes/cs46/20s/misc/Sipser-ch4.pdf#page=5) for \
    decidability of CFLs, and Definition 2.8 / Theorem 2.9 (§2.1, pp. 109–110). All Lean \
    definitions, statements, and proofs in CslibFrontier/ are unchanged since commit \
    dcc868b8e7a4041dd9913c79b9c1f32a77e9d7b1."
  scope := "Every context-free language (Mathlib Language.IsContextFree) over any type of letters \
    with a binary encoding is in P, for words encoded letter by letter (encList encT), and for \
    bit strings also with the string itself as input (encBits). Matches Sipser2013 (3rd ed., \
    §7.2, Theorem 7.16, pp. 290–291 for CFL ⊆ P; §4.1, Theorem 4.9, p. 200 for decidability). \
    The grammar is fixed (finite support comes from the grammar rules); a deterministic \
    multi-tape Turing machine runs CYK on its Chomsky normal form \
    (Cslib.Algorithms.Lean.CYK.computableInPolyTime_cyk) in time polynomial in the encoded input \
    length, without an explicit machine exponent or a uniform grammar-and-word algorithm. \
    Decidability is stated as Mathlib's ComputablePred over any Primcodable type of letters, \
    recoding letters via the injective Primcodable.encode."

register_result "chomsky-normal-form-size" where
  title := "Size of the Chomsky normal form of a context-free grammar"
  topic := "formal languages"
  original := true
  sources := []
  theorems := [
    Cslib.ForMathlib.ContextFreeGrammar.exists_chomskyNormalFormGrammar_size_le,
    Cslib.ForMathlib.ContextFreeGrammar.length_rules_toChomskyNormalForm_le
  ]
  review := .externalAgentReviewed
  reviewNote := "Independent formulation (original := true, sources := []); independent \
    non-author Codex agent primary-source check at commit \
    dcc868b8e7a4041dd9913c79b9c1f32a77e9d7b1 \
    (https://github.com/cslib-community/cslib-frontier/pull/22257#issuecomment-8055278419; \
    agent review, not human review, 0 human reviews) confirmed that neither \
    AutebertBerstelBoasson1997 (§3.1, Theorem 3.1, pp. 125–126, \
    https://www-igm.univ-mlv.fr/~berstel/Articles/1997CFLPDA.pdf#page=15) nor Sipser2013 (3rd \
    ed., §2.1, Definition 2.8 / Theorem 2.9, pp. 109–110) states this quantitative size bound, \
    while chomsky-normal-form-conversion already covers the cited conversion. All Lean \
    definitions, statements, and proofs in CslibFrontier/ are unchanged since commit \
    dcc868b8e7a4041dd9913c79b9c1f32a77e9d7b1."
  scope := "Independent formulation (original := true): for a context-free grammar with p rules \
    and right-hand sides of length at most m, the conversion \
    ContextFreeGrammar.toChomskyNormalForm gives an equivalent grammar in Chomsky normal form \
    with at most B = 2 * (p ^ 2 * 2 ^ m * (2 * m - 1)) rules and 3 * B + 1 nonterminals (and \
    at most 2 * (n * (p * 2 ^ m) * (2 * m - 1)) rules when g has n distinct left-hand sides): \
    polynomial in p and exponential in m, because ε-rules are removed before long \
    right-hand sides are split. Literature background: AutebertBerstelBoasson1997 (Handbook of \
    Formal Languages, Vol. 1, §3.1, Theorem 3.1, pp. 125–126, which allows ε in any terminal \
    rule and removes unit rules last) and Sipser2013 (3rd ed., §2.1, Definition 2.8 / Theorem \
    2.9, pp. 109–110) prove language-equivalent CNF conversion without stating this \
    quantitative size bound; the cited conversion itself is already registered as \
    chomsky-normal-form-conversion. The Lean bound counts explicit nonempty rules and occurring \
    nonterminals, and the empty-word flag nilRule can still represent {ε} when B = 0."
