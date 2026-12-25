/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Data.Code.GeneralizedReedSolomonMDS

/-!
# Generalized Reed–Solomon codes are MDS, and their duals are GRS codes
-/

register_result "grs-codes-are-mds" where
  title := "Generalized Reed–Solomon codes are MDS"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Proposition 5.1", locator := "Ch. 5, §5.1.1, p. 148" }
  ]
  theorems := [Cslib.Code.finrank_minDist_parityCheckCode_grsParityCheck]
  corollaries := [Cslib.Code.parityCheckCode_grsParityCheck]
  review := .agentReviewed
  reviewNote := "Agent source check (Claude Fable 5.2, fable-reviewer-113, non-author, \
    separate context; \
    not human review) at 73514d0ff7, against Roth 2006 (DOI 10.1017/CBO9780511808968): pp. \
    148 ((5.1), Proposition 5.1, column-scaling remark), 94–95 (Proposition 4.2), 150–151 \
    ((5.3)). Deviations: any field, locators not required nonzero, 1 ≤ k explicit, dimension \
    proved. Statements unchanged since; later commits only edit docstrings. \
    https://github.com/cslib-community/cslib-frontier/pull/22375#issuecomment-8062591847"
  scope := "For distinct code locators α₁, …, αₙ in a field F (Roth: GF(q)), nonzero column \
    multipliers v₁, …, vₙ and 1 ≤ k ≤ n, the code with Roth's canonical parity-check \
    matrix (5.1), rows (v_i α_i^j)_i for j < n − k, has dimension k and minimum distance \
    n − k + 1. Roth also takes the locators nonzero; that is not needed. The \
    accompanying theorem identifies this code with the evaluation code {(v_i' p(α_i))_i \
    : deg p < k}, v_i' = w_i / v_i with w the barycentric weights."

register_result "grs-dual-is-grs" where
  title := "The dual of a generalized Reed–Solomon code is a GRS code on the same locators"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Proposition 5.2", locator := "Ch. 5, §5.1.1, pp. 148–149" }
  ]
  theorems := [Cslib.Code.orthogonal_generalizedReedSolomon]
  corollaries := [Cslib.Code.parityCheckCode_grsParityCheck]
  review := .agentReviewed
  reviewNote := "Agent source check (Claude Fable 5.2, fable-reviewer-113, non-author, \
    separate context; \
    not human review) at 73514d0ff7, against Roth 2006 (DOI 10.1017/CBO9780511808968): pp. \
    148 (Proposition 5.2), 149 (proof, (5.2)), 150 (Example 5.1, (5.3)). Deviations: \
    evaluation form with parity-check conversion, explicit multipliers w/v (Roth: existence; \
    agree with Example 5.1 up to −1), k = n included, any field. Statements unchanged since; \
    later commits only edit docstrings. \
    https://github.com/cslib-community/cslib-frontier/pull/22375#issuecomment-8062592174"
  scope := "For distinct code locators α₁, …, αₙ, nonzero column multipliers v₁, …, vₙ and k ≤ \
    n, the dual (under the standard dot product) of the GRS code {(v_i p(α_i))_i : deg p \
    < k} is the GRS code {(v_i' p(α_i))_i : deg p < n − k} on the same locators, with \
    v_i' = w_i / v_i and w_i = ∏_{j ≠ i} (α_i − α_j)⁻¹. Roth states that the dual is a \
    GRS code on the same locators for k < n; here the multipliers are explicit and k = n \
    is included (the dual is zero). Roth's GRS code is the parity-check code (5.1); the \
    accompanying theorem converts it to evaluation form. Roth works over GF(q); any \
    field is allowed here."
