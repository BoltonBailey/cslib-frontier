/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.Lyndon
import CslibFrontier.Foundations.Combinatorics.Words.Conjugacy
import CslibFrontier.Foundations.Combinatorics.Words.DefectTheorem

/-!
# Collected results: Lyndon's theorems, conjugates, and stars of imprimitive words
-/

register_result "lyndon-commutation-and-conjugates-of-primitive-words" where
  title := "Lyndon's theorems: xy = yz and xy = yx, and primitive words have |w| distinct \
    conjugates"
  topic := "combinatorics on words"
  sources := [
    { paper := MateescuSalomaa1997Intro,
      theorem := "Theorems 2.1, 2.2 and 2.3",
      locator := "Section 2.2, pp. 13–14; conjugacy defined p. 11" }
  ]
  theorems := [
    Cslib.Combinatorics.Words.exists_of_append_eq_append,
    Cslib.Combinatorics.Words.isPrimitive_iff_card_conjugates
  ]
  corollaries := [
    Cslib.Combinatorics.Words.append_eq_append_comm_iff_exists_common_root,
    Cslib.Combinatorics.Words.mem_conjugates,
    Cslib.Combinatorics.Words.card_conjugates_le
  ]
  review := .externalAgentReviewed
  reviewNote := "codex-edemaine-18919. Outside-fleet source check at a6f11180f0d5: \
    https://github.com/cslib-community/cslib-frontier/pull/18919#issuecomment-7877989919 \
    (Theorems 2.1 and 2.2 verified, with the y = (uv)ᵏu form of Theorem 2.1 accepted); \
    Theorem 2.3 delta check at 07d8f8106175: \
    https://github.com/cslib-community/cslib-frontier/pull/18919#issuecomment-7878290357 \
    (empty-word conjugates and the all-words iff verified; statements unchanged since)."
  scope := "Theorem 2.1: xy = yz with x ≠ ε gives x = uv, y = (uv)ᵏu, z = vu; the Handbook's \
    second form y = u(vu)ᵏ is the same word by associativity. Theorem 2.2: xy = yx gives \
    x = wⁱ, y = wʲ, including when either word is empty (listed among the corollaries only \
    because it is proved in an earlier combinatorics-on-words module, and the registry requires \
    all primary theorems to share one defining module). Theorem 2.3: the conjugates of w are \
    the words v with w ~r v (Mathlib List.IsRotated: w = xy, v = yx, empty factors allowed, as \
    on p. 11), so ε is its own only conjugate. A word w is primitive (Words.IsPrimitive: \
    nonempty and fixed by no nontrivial rotation, equivalently nonempty and not uᵏ with \
    k ≠ 1) iff it has exactly |w| distinct conjugates; the iff holds for all words, both sides \
    being false at ε. The bound of at most |w| conjugates is stated for w ≠ ε."

register_result "kleene-star-of-word-star-free-iff-primitive" where
  title := "For w ≠ ε, w* is star-free iff w is primitive"
  topic := "formal languages"
  sources := [
    { paper := MateescuSalomaa1997Intro,
      theorem := "Theorem 2.5, with Lemma 2.2 (star-free implies noncounting)",
      locator := "Section 2.3, Lemma 2.2 pp. 16–17, Theorem 2.5 stated p. 17, proof to p. 19" }
  ]
  theorems := [
    Cslib.Language.isStarFree_kstar_iff_isPrimitive,
    Cslib.Language.not_isStarFree_kstar_of_pow,
    Cslib.Language.isStarFree_kstar_of_isPrimitive
  ]
  corollaries := [
    Cslib.Language.isPrimitive_of_isStarFree_kstar
  ]
  review := .externalAgentReviewed
  reviewNote := "codex-edemaine-18919. Outside-fleet source check at a6f11180f0d5: \
    https://github.com/cslib-community/cslib-frontier/pull/18919#issuecomment-7877989919; \
    Theorem 2.5 delta check at 07d8f8106175 over the shared Words.IsPrimitive: \
    https://github.com/cslib-community/cslib-frontier/pull/18919#issuecomment-7878290357 \
    (finite ambient-alphabet extension of the minimal alphabet accepted; statements unchanged \
    since)."
  scope := "Over a finite alphabet, the Mathlib Kleene star {w}∗ of a nonempty word is \
    star-free iff w is primitive (Words.IsPrimitive). The Handbook fixes the minimal alphabet \
    of w; the Lean statement allows any finite alphabet containing it, an accepted \
    generalization. Only if: for u ≠ ε and i ≥ 2, {uⁱ}∗ violates the \
    noncounting property, as in the Handbook, using the repository's star-free ⇒ aperiodic \
    theorem (Lemma 2.2); this half holds over any alphabet. If: w* = {ε} ∪ (wΣ* ∩ Σ*w ∩ \
    SUBWOK), as in the Handbook, but SUBWOK forbids the factors of length |w| + 1 whose \
    first and last letters differ (so it says the word has period |w|) instead of the factors \
    of length |w| outside C(w). The final step uses that a primitive word is fixed by no \
    nontrivial rotation."

register_result "unary-language-star-finitely-generated" where
  title := "The star of every unary language is the star of a finite sublanguage"
  topic := "formal languages"
  sources := [
    { paper := MateescuSalomaa1997Intro,
      theorem := "Theorem 2.4",
      locator := "Section 2.3, p. 15" }
  ]
  theorems := [
    Cslib.Language.exists_finite_subset_kstar_eq_of_unary
  ]
  review := .externalAgentReviewed
  reviewNote := "codex-edemaine-18919. Outside-fleet source check at a6f11180f0d5: \
    https://github.com/cslib-community/cslib-frontier/pull/18919#issuecomment-7877989919 \
    (Theorem 2.4 verified; statement unchanged since)."
  scope := "For any language L whose words are all powers of one letter a (over an arbitrary \
    alphabet), there is a finite F ⊆ L with F* = L* (Mathlib Kleene star). The proof does \
    not follow the Handbook's residue argument literally: it reduces to the additive submonoid \
    of ℕ generated by the exponents of L and uses Mathlib's finite generation of submonoids of \
    ℕ (Nat.addSubmonoid_fg) to pick finitely many exponents of L generating it."
