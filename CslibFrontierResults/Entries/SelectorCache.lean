/-
Copyright (c) 2026 Ilakkuvaselvi Manoharan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ilakkuvaselvi Manoharan
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Logics.Propositional.CNF.SelectorCache

/-!
# Collected results: cache cardinality for exhaustive selector branching
-/

register_result "exhaustive-selector-cache-cardinality" where
  title := "Exponential cache cardinality for exhaustive selector branching \
    under occurrence renaming"
  topic := "SAT and exponential algorithms"
  sources := [
    { paper := Manoharan2026SatRenamingCache, theorem := "SatRenamingCache.exponentialRenamedKeys",
      locator := "SatRenamingCache.lean at a4b6be7d065ab797dac7c3460eab0f260081fbc7, \
        lines 561–583 (occurrence renaming at lines 337–342 and cache premises at lines 552–559)" }
  ]
  theorems := [Cslib.Logic.PL.CNF.SelectorCache.card_ge_two_pow]
  review := .recorded
  scope := "For every n, the cache on the anchored selector CNF family has at least 2^n distinct \
    keys if it contains the root key and both child keys for some unassigned selector at every \
    cached unfinished state. That selector can depend on the state. Equal keys on complete \
    residuals must imply a permutation of flattened signed literal occurrences under an \
    injective variable relabeling. The source assumes collision soundness on all formulas and \
    bounds a list's length. Frontier uses complete-residual soundness and counts a finite set \
    of keys directly."
