/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.Code.KraftMaximal

/-!
# Collected results: maximal codes and completeness
-/

register_result "maximal-codes-are-complete" where
  title := "Every maximal code is complete; a finite code is maximal iff it is complete"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Theorem 10.1 (a), and (b) for finite codes",
      locator := "Section 10, pp. 582–583" }
  ]
  theorems := [
    Cslib.Language.isCompleteLanguage_of_isMaximalCode,
    Cslib.Language.isMaximalCode_iff_isCompleteLanguage
  ]
  corollaries := [
    Cslib.Language.exists_unbordered_extension,
    Cslib.Language.isUniquelyDecodable_insert_unbordered,
    Cslib.Language.isMaximalCode_iff_kraft_eq_one
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet agent source check by jk17440-source at commit \
    7856b15d1d, which read the page images of JurgensenKonstantinidis1997 Ch. 8 and the Lean \
    statements and definitions, accepted the alphabet generalized beyond p. 522, and matched \
    Theorem 10.1(a)-(b) (pp. 582-583) with inclusion maximality and density of K*, and asked to \
    record that (b) is corrected for finite codes, since the printed statement omits unique \
    decodability: \
    https://github.com/cslib-community/cslib-frontier/pull/17440#issuecomment-7861113333. The \
    later revision only rewords docstrings and scope text as that check asked and leaves the \
    registered statements unchanged."
  scope := "Defines maximal codes (`IsMaximalCode`: uniquely decodable, and no word can be \
    added without losing unique decodability) and complete languages (`IsCompleteLanguage`: \
    every word is a factor of a word of `C∗`, i.e. `C∗` is dense). Proves Theorem 10.1(a) \
    over an arbitrary alphabet (the source assumes at least two letters), via the classical \
    insertion of an unbordered word that is not a factor of `C∗`, and the converse (b) for \
    finite codes, which are thin. (b) is corrected for finite codes: the printed statement \
    omits unique decodability (the binary `{0, 1, 00}` is thin and complete but not a code), \
    and the Lean statement requires it (`hud`). (b) for infinite thin codes is not \
    formalized. Also records \
    the Kraft-sum characterization of finite maximal codes over a finite nonempty alphabet. Parts \
    (c)–(f) for finite languages are the entries `finite-maximal-prefix-codes`, \
    `finite-maximal-bifix-codes` and `finite-maximal-circular-decodable-codes`; (c)–(f) \
    for infinite thin languages are not formalized."
