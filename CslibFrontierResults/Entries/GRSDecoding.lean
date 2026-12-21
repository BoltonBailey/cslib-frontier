/-
Copyright (c) 2026 Sam McGuire, Samuel Schlesinger, Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire, Samuel Schlesinger, Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Algorithms.Lean.Query.Arith.GRSDecoding

/-!
# Reed–Solomon decoding and polynomial recurrences
-/

register_result "generalized-reed-solomon-key-equation" where
  title := "Generalized Reed–Solomon key equation and the normalized solvers"
  topic := "coding theory"
  sources := [
    { paper := Roth2006,
      theorem := "Proposition 6.1, Corollary 6.5 and Forney recovery",
      locator := "Ch. 6, §§6.1–6.5, pp. 183–195, corrected (6.8), and §6.7.1, pp. 198–199" }
  ]
  theorems := [
    Cslib.Code.grs_key_equation,
    Cslib.Code.grs_key_solutions,
    Cslib.Code.grs_keySolvers,
    Cslib.Code.grs_forney,
    Cslib.Code.grsForneyErrors_eq
  ]
  review := .agentReviewed
  reviewNote := "Independent agent weighted6_source checked Roth (2006) on 2026-12-21 \
    (0 human reviews). \
    https://github.com/brandonweeks/cslib-frontier/commit/4df8251b4357fa0728f1e99868f492be12307645"
  scope := "Over any field with distinct nonzero points and nonzero check multipliers, \
    assume twice the error weight is at most the number r of check rows. Within the \
    separate bounds deg λ ≤ floor(r/2) and deg γ < ceil(r/2), solutions are precisely \
    multiples of the true pair. Among nonzero locators, minimal degree is equivalent \
    to coprimality and gives uniqueness up to a scalar. Both normalized solvers recover \
    the true pair, and Forney evaluation recovers every error symbol."

register_result "generalized-reed-solomon-decoding" where
  title := "Reed–Solomon decoding by Euclid or Berlekamp–Massey with field-query bounds"
  topic := "coding theory"
  sources := [
    { paper := Roth2006,
      theorem := "Figure 6.2 and substitution of Figure 6.5 in Step 2",
      locator := "Ch. 6, §6.6, pp. 195–196, Figure 6.5, p. 200 and §6.7.5, p. 204" }
  ]
  theorems := [
    Cslib.Query.grsDecodeEuclid_spec,
    Cslib.Query.grsDecodeBM_spec
  ]
  review := .agentReviewed
  reviewNote := "Independent agent weighted6_source checked Roth (2006) on 2026-12-21 \
    (0 human reviews). \
    https://github.com/brandonweeks/cslib-frontier/commit/4df8251b4357fa0728f1e99868f492be12307645"
  scope := "For distinct nonzero points and nonzero check multipliers over a field, both \
    programs recover the error word from the received word when twice its error weight t \
    is at most the redundancy r. At length n, the syndrome and Forney passes use at most \
    2nr and 12nt field queries. The solver uses at most 2t(4(r+1)+2) or 17rt, respectively. \
    Equality tests, indexing, degree scans, copying and control flow are free. No machine \
    time, circuit or optimality claim."
