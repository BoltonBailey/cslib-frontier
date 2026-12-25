/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Data.Code.TraceCode

/-!
# Trace codes and Delsarte's theorem
-/

register_result "delsarte-subfield-subcode-dual" where
  title := "Delsarte's theorem: the dual of a subfield subcode is the trace code of the dual"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Problem 5.27, parts 3 and 4",
      locator := "Ch. 5, Problems, pp. 174–175" }
  ]
  theorems := [Cslib.Code.orthogonal_subfieldSubcode]
  corollaries := [Cslib.Code.orthogonal_alternantCode]
  review := .agentReviewed
  reviewNote := "Agent source check (Claude Fable 5.2, fable-reviewer-123, non-author, separate \
    context; not human review) at 775b79dc19, against Roth 2006 (DOI \
    10.1017/CBO9780511808968): pp. 174–175 (Problem 5.27, definition of T(C), parts 2–4 \
    and the hint), 148 ((5.1)). Deviations: any finite separable extension; part 3 \
    stated as (C ∩ F^N)^⊥ = T(C^⊥); part 4 for arbitrary locators, multipliers and D; \
    trace-form nondegeneracy in place of the dual basis. Later commits leave the \
    statements unchanged. \
    https://github.com/cslib-community/cslib-frontier/pull/22422#issuecomment-8065210198"
  scope := "For a finite separable field extension E / F and a linear code C over E of length N, \
    the dual of the subfield subcode C ∩ F^N is the trace code T(C^⊥) = {(Tr z_1, …, Tr \
    z_N) : z ∈ C^⊥} (part 3). The accompanying theorem is part 4: the dual of an \
    alternant code with locators α, multipliers v and designed distance D is the trace \
    code of the GRS code {(v_j u(α_j))_j : deg u < D − 1}. Roth works over GF(q) ⊆ \
    GF(q^m), which is separable; the proof uses nondegeneracy of the trace form instead \
    of Roth's dual basis. Part 2 (linearity of T(C)) holds by construction. Part 3 is \
    stated in dual form, (C ∩ F^N)^⊥ = T(C^⊥), and part 4 holds for arbitrary locators, \
    multipliers and D."
