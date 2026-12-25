/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Data.Code.AlternantCode

/-!
# Alternant codes and conventional Reed–Solomon codes
-/

register_result "alternant-code-parameters" where
  title := "Alternant codes have minimum distance at least D and dimension at least n − (D − 1)m"
  topic := "coding theory"
  sources := [
    { paper := Roth2006,
      theorem := "§5.5 (unnumbered distance claim) and (5.10); §5.6 (definition of BCH codes)",
      locator := "Ch. 5, §5.5, pp. 157–159; §5.6, pp. 162–163" }
  ]
  theorems := [Cslib.Code.le_minDist_alternantCode, Cslib.Code.sub_le_finrank_alternantCode]
  corollaries := [Cslib.Code.bchCode_eq_alternantCode]
  review := .agentReviewed
  reviewNote := "Agent source check (Claude Fable 5.2, fable-reviewer-117, non-author, \
    separate context; not human review) at c216aaf6b2, against Roth 2006 (DOI \
    10.1017/CBO9780511808968): pp. 157–158 (definition of C_alt, distance claim, \
    (5.8)–(5.9)), 159 ((5.10), Example 5.4), 162–163 (§5.6), 148 ((5.1)). Deviations: any \
    finite extension, locators not required nonzero, every D, (5.10) without conditions on \
    locators or multipliers. Statements unchanged since; later commits only edit docstrings. \
    https://github.com/cslib-community/cslib-frontier/pull/22388#issuecomment-8063456976"
  scope := "Let E / F be a finite extension of degree m. The alternant code, the subfield \
    subcode over F of the code over E with Roth's canonical GRS parity-check matrix \
    (5.1) of D − 1 rows, has dimension at least N − (D − 1)m for any locators and \
    multipliers; as in Roth, this counts the rows of the expanded matrix (5.9). With \
    distinct locators and nonzero multipliers its minimum distance is at least D, for \
    every D: Roth takes 1 ≤ D ≤ N, and for D > N the code is zero. Roth works over GF(q) \
    ⊆ GF(q^m), states d ≥ D when k > 0, and takes the locators nonzero; none of these \
    restrictions is needed. The accompanying theorem shows that BCH codes are the \
    alternant codes over conventional Reed–Solomon codes (§5.6)."

register_result "conventional-reed-solomon-mds" where
  title := "Conventional Reed–Solomon codes are MDS"
  topic := "coding theory"
  sources := [
    { paper := Roth2006,
      theorem := "§5.2 (definition; no numbered statement), with Proposition 5.1",
      locator := "Ch. 5, §5.2, pp. 151–152; Proposition 5.1, p. 148" }
  ]
  theorems := [Cslib.Code.finrank_minDist_bchCode_self]
  corollaries := [Cslib.Code.bchCode_eq_parityCheckCode_grsParityCheck]
  review := .agentReviewed
  reviewNote := "Agent source check (Claude Fable 5.2, fable-reviewer-117, non-author, \
    separate context; not human review) at c216aaf6b2, against Roth 2006 (DOI \
    10.1017/CBO9780511808968): pp. 151–152 (§5.2, H_RS, (5.4)), 148 ((5.1), Proposition \
    5.1). Deviations: any field, b a natural number (representative mod n), dimension proved, \
    1 ≤ δ ≤ n explicit. Statements unchanged since; later commits only edit docstrings. \
    https://github.com/cslib-community/cslib-frontier/pull/22388#issuecomment-8063457342"
  scope := "For α of multiplicative order n in a field E, any integer b ≥ 0 and 1 ≤ δ ≤ n, the \
    code of words c over E of length n with c(α^ℓ) = 0 for ℓ = b, …, b + δ − 2 (the \
    library's bchCode over E itself) has dimension n − δ + 1 and minimum distance δ. The \
    accompanying theorem identifies it with Roth's definition: the GRS code with \
    locators α^(j−1), multipliers α^(b(j−1)) and canonical parity-check matrix H_RS. \
    Roth works over GF(q) with n | q − 1; here any field. b is a natural number; Roth's \
    integer b is covered by its representative modulo n."
