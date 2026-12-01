/-
Copyright (c) 2026 Edward Lockhart, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart, Samuel Schlesinger
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Combinatorics.Words.SquareFree
import CslibFrontier.Foundations.Combinatorics.Words.Zimin

/-!
# Combinatorics on words: Thue's square-free words, Zimin's theorem, and BEM avoidability
-/

register_result "thue-ternary-square-free-words" where
  title := "Arbitrarily long square-free words exist over a three-letter alphabet"
  topic := "combinatorics on words"
  sources := [
    { paper := Thue1906, theorem := unverified, locator := unverified },
    { paper := Leech1957, theorem := unverified, locator := unverified }
  ]
  theorems := [Cslib.Word.exists_isSquareFree_length, Cslib.Word.infinite_setOf_isSquareFree]
  scope := "Constructs arbitrarily long square-free words over Fin 3 (and proves the set of \
    ternary square-free words is infinite) by iterating Leech's 13-uniform cyclic morphism \
    (`IsSquareFree.flatMap_leechBlock`). Primary full texts of Thue1906 and Leech1957 were not \
    locally inspected, so internal theorem/page locators remain unverified."

register_result "zimin-unavoidable-patterns" where
  title := "Unavoidable word patterns via Zimin words and free-set reducibility"
  topic := "combinatorics on words"
  sources := [
    { paper := Zimin1984, theorem := "Theorem 1", locator := unverified },
    { paper := Sapir2014, theorem := "Theorem 2.5.14", locator := "Section 2.5" }
  ]
  theorems := [
    Cslib.Word.isUnavoidable_iff_exists_reflects_ziminWord,
    Cslib.Word.isUnavoidable_iff_isFreeSetReducible
  ]
  scope := "Establishes that a finite pattern `w : List A` is unavoidable across all finite \
    alphabets iff some canonical Zimin word `ziminWord k` reflects `w`, iff `w` reduces to `[]` \
    by iteratively deleting free sets. States the existential-index form `∃ k` rather than fixing \
    `k` to the number of distinct letters in `w` (as in Sapir2014, Theorem 2.5.14), terminates \
    free-set reduction at `[]` rather than a 1-letter word (equivalent on nonempty words), and \
    defines reflection via non-erasing substitutions on occurring letters and contiguous factor \
    containment."

register_result "bean-ehrenfeucht-mcnulty-unavoidable-patterns" where
  title := "Bean–Ehrenfeucht–McNulty characterization of unavoidable word patterns"
  topic := "combinatorics on words"
  sources := [
    { paper := BeanEhrenfeuchtMcNulty1979, theorem := "Theorem 3.22",
      locator := "Section 3, pp. 284–285 (free letters in Definition 3.18, pp. 281–282)" }
  ]
  theorems := [Cslib.Word.isUnavoidable_iff_isBEMReducible]
  scope := "Establishes that a finite pattern `w : List A` is unavoidable iff `w` reduces to `[]` \
    by iteratively deleting a free letter or identifying two distinct occurring letters. \
    Terminates reduction at `[]` (including the empty pattern) rather than at a 1-letter word as \
    in BeanEhrenfeuchtMcNulty1979, Theorem 3.22 (equivalent on nonempty words by one final \
    free-letter deletion), using non-erasing substitutions on occurring letters and contiguous \
    factor containment."
