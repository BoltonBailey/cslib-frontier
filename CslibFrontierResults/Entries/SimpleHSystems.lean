/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.Splicing.SimpleH

/-!
# Collected results: simple H systems
-/

register_result "simple-h-systems-unary-and-word-power-characterizations" where
  title := "Simple H systems: least-fixed-point description, unary languages in SH, and which \
    word powers w⁺ are in SH"
  topic := "formal languages"
  sources := [
    { paper := HeadPaunPixton1997,
      theorem := "Lemma 4.1, Lemma 4.3, Corollary 4.1 (witness), Lemma 4.4, and the witnesses \
        in the proof of Theorem 4.1 (SH is an anti-AFL)",
      locator := "Section 4.1, pp. 326–327" }
  ]
  theorems := [
    Cslib.Language.SimpleHSystem.isLeast_language,
    Cslib.Language.isSimpleH_unary_iff,
    Cslib.Language.not_isSimpleH_replicate_add_two,
    Cslib.Language.spliceClosure_aa_replicate_three,
    Cslib.Language.isSimpleH_wordPlus_iff,
    Cslib.Language.not_isSimpleH_wordPlus_aabb,
    Cslib.Language.not_isSimpleH_union_witness,
    Cslib.Language.not_isSimpleH_mul_witness,
    Cslib.Language.not_isSimpleH_inter_witness,
    Cslib.Language.not_isSimpleH_map_witness,
    Cslib.Language.not_isSimpleH_inverse_witness
  ]
  corollaries := [
    Cslib.Language.markerRule_applies_replicate,
    Cslib.Language.unaryPlus_le_of_closed,
    Cslib.Language.isSimpleH_of_finite,
    Cslib.Language.isSimpleH_unaryPlusApp,
    Cslib.Language.language_unaryPlusApp,
    Cslib.Language.not_isSimpleH_of_escape,
    Cslib.Language.SimpleHSystem.language_le_axiomLanguage
  ]
  review := .recorded
  scope := "A simple H system has finitely many axioms and finitely many markers, each marker \
    a giving the rule a#$a# (Pixton rule ([a],[a];[a])); L(γ) is the iterated splicing \
    closure. Proves Lemma 4.1 as IsLeast, Lemma 4.3 (L ⊆ a* is in SH iff L is finite, a⁺ or \
    a*; the Handbook identifies a* and a⁺), the witness of Corollary 4.1 ({aⁿ | n ≥ 2} is \
    not in SH but is σ*({a³}) for the radius-one rule a#a$a#a), and Lemma 4.4 for w⁺ (w \
    nonempty: w⁺ ∈ SH iff some letter occurs exactly once in w). The Handbook states 4.4 for \
    w* up to ε; its proof uses the axiom set {w²} = {ww} (p. 327), as here. The \
    family H(FIN, 1) itself is not defined, so the Corollary is given through its two halves. \
    For the anti-AFL Theorem 4.1, formalizes the Handbook's witnesses for Kleene + ({aabb} vs \
    (aabb)⁺), union and concatenation (a⁺b, b⁺a ∈ SH; their union and product are not), and \
    intersection with a regular language (a* ∈ SH, but a* ∩ {w | |w| ≥ 2} is not; the \
    length filter is this formalization's instance of the source's remark that V* is in SH \
    for every alphabet V, the source names no explicit filter), and \
    morphisms (a⁺b ∪ c⁺d ∈ SH maps to a⁺b ∪ b⁺a), and inverse morphisms ({a} ∈ SH; erasing \
    all other letters, its inverse image is the set of words with exactly one a, which is not \
    in SH; the Handbook writes b⁺ab⁺ for this set, but over {a, b} it is b*ab*)."
