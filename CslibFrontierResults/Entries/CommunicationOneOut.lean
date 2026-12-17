/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontier.Computability.Circuit.Boolean.Agreement
import CslibFrontier.Computability.Circuit.Boolean.AgreementTwo
import CslibFrontier.Computability.Circuit.Boolean.DenseCore
import CslibFrontier.Computability.Communication.OneOutEveryArity
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Communication.OneOutLowerBound

/-!
# Deterministic complexity of one-out-of-many communication
-/

register_result "communication-one-out-lower-bounds" where
  title := "Deterministic communication lower bounds for one out of many distinct instances"
  topic := "communication complexity"
  sources := [
    { paper := ChukhinKulikovMihajlinSmal2026, theorem := "Theorems 1.1 and 1.2",
      locator := "STOC submission 865, PDF pp. 2 and 10–13" }
  ]
  theorems := [
    Cslib.Communication.OneOut.ecomplexity_le_oneOut,
    Cslib.Communication.OneOut.ecomplexityFun_le_oneOut
  ]
  corollaries := [Cslib.Communication.OneOut.ecomplexity_le]
  review := .agentReviewed
  reviewNote := "reviewer-neon-6a8b-pr4708 checked submission 865, PDF pp. 2 and 8–13, against \
    the deterministic protocol model, distinct-tuple relation, and both lower-bound statements. \
    https://github.com/cslib-community/cslib-frontier/pull/4708#issuecomment-7295625616"
  scope := "Finite nonempty input types of size at most 2^n, for total relations and Boolean \
    functions. Complexity counts bits on a worst-case path in a deterministic protocol. \
    The bounds have explicit additive constants and allow every natural tuple arity k. \
    The linked upper bound gives the other direction of Theorem 1.1."

register_result "partial-karchmer-wigderson-depth" where
  title := "Formula depth equals Karchmer–Wigderson communication cost for partial functions"
  topic := "communication complexity"
  sources := [
    { paper := ChukhinKulikovMihajlinSmal2026, theorem := "Theorem 3.2 and Definition 3.1",
      locator := "STOC submission 865, §3.1, printed p. 7 (PDF p. 8)" }
  ]
  theorems := [Cslib.Circuits.Boolean.partialFormulaDepth_eq_ecomplexity]
  review := .agentReviewed
  reviewNote := "codex-review-4744 checked the pinned manuscript and this correspondence at \
    59fdab1209 in https://github.com/cslib-community/cslib-frontier/pull/4744."
  scope := "Partial Boolean functions of positive width, including empty preimages. Formula depth \
    counts AND and OR gates on a longest path. The game swaps the source's player convention."

register_result "one-out-boolean-every-arity" where
  title := "A linear lower bound for Boolean one-out communication at every admissible arity"
  topic := "communication complexity"
  sources := [
    { paper := ChukhinKulikovMihajlinSmal2026, theorem := "Corollary 1.4 (communication)",
      locator := "STOC submission 865, §§1.1 and 5, printed pp. 2 and 12 (PDF pp. 3 and 13)" }
  ]
  theorems := [Cslib.Communication.OneOut.ecomplexityFun_le_mul_oneOut]
  scope := "Deterministic communication for Boolean functions on two finite types of size at \
    most 2^n, for n ≥ 1 and positive k fitting both types. The original cost is at most 19 times \
    the one-out cost plus 10 floor(log₂ n). At n = 1 there is no additive loss."

register_result "agreement-formula-depth" where
  title := "Formula-depth bounds for agreement on distinct inputs"
  topic := "circuit complexity"
  sources := [
    { paper := ChukhinKulikovMihajlinSmal2026,
      theorem := "Corollary 1.3, Corollary 1.4 (formula depth), Definition 3.3 and Remark 3.5",
      locator := "STOC submission 865, §1.1 printed pp. 1–2 (PDF pp. 2–3), \
        §3.2 printed pp. 7–8 (PDF pp. 8–9), §5 printed pp. 9–10 and 12 (PDF pp. 10–11 and 13)" }
  ]
  theorems := [
    Cslib.Circuits.Boolean.partialFormulaDepth_agreement_le,
    Cslib.Circuits.Boolean.partialFormulaDepth_le_agreement,
    Cslib.Circuits.Boolean.partialFormulaDepth_le_mul,
    Cslib.Circuits.Boolean.ecomplexity_kwRelation_agreement
  ]
  corollaries := [
    Cslib.Circuits.Boolean.agreement_eq_some_iff,
    Cslib.Circuits.Boolean.partialFormulaDepth_agreement,
    Cslib.Circuits.Boolean.partialFormulaDepth_le_max_agreement
  ]
  scope := "Partial Boolean functions on n ≥ 1 bits, with k ≥ 1. Agreement's depth is at most \
    the original depth and within 18 ceil(log₂ k) + 11 floor(log₂ n) of it. If each preimage \
    contains at least k inputs, the original depth is also at most 19 times the agreement depth \
    plus 11 floor(log₂ n), with zero additive loss at n = 1. The agreement KW game and the \
    one-out KW game have equal communication complexity."

register_result "agreement-two-instances" where
  title := "Formula depth and size bounds for agreement on two distinct instances"
  topic := "circuit complexity"
  sources := [
    { paper := ChukhinKulikovMihajlinSmal2026,
      theorem := "Theorem 1.5",
      locator := "STOC submission 865, §1.1 printed p. 2 (PDF p. 3), \
        §4 printed pp. 8–9 (PDF pp. 9–10)" }
  ]
  theorems := [
    Cslib.Circuits.Boolean.partialFormulaDepth_le_agreement_two,
    Cslib.Circuits.Boolean.partialFormulaSize_le_agreement_two
  ]
  corollaries := [
    Cslib.Circuits.Boolean.exists_computesPartial_of_agreement_two
  ]
  scope := "Partial Boolean functions on n bits. Depth counts binary De Morgan gates (AND, OR) \
    with negations and constants free, and size counts input leaves (partialFormulaSize, agreeing \
    with formulaSize on total functions). Gives D(f) ≤ D(Agr₂(f)) + ⌈log₂ n⌉ + 1 unconditionally \
    and L(f) ≤ 2 n L(Agr₂(f)) whenever |f⁻¹(0)|, |f⁻¹(1)| ≥ 2, with explicit constants."

register_result "constant-density-cores" where
  title := "Constant-density cores for every Boolean function"
  topic := "circuit complexity"
  sources := [
    { paper := ChukhinKulikovMihajlinSmal2026,
      theorem := "Theorem 1.7",
      locator := "STOC submission 865, printed pp. 3 and 16 (PDF pp. 4 and 17)" }
  ]
  theorems := [
    Cslib.Circuits.Boolean.exists_core
  ]
  corollaries := [
    Cslib.Circuits.Boolean.le_ecomplexity_composeKW_of_hard
  ]
  scope := "Total Boolean functions on n bits (including constant functions). Produces one \
    nonempty S ⊆ {0, 1}ⁿ serving every m ≥ 1 and every X ⊆ Sᵐ with relative density at least \
    (1 + 2^{1-m})/3 (stated as (2^{m-1} + 1) |S|ᵐ ≤ 3 · 2^{m-1} |X|), giving \
    formulaDepth g ≤ Protocol.ecomplexity (composeKW g) X X + coreLoss n where \
    coreLoss n = 4 ⌈log₂ n⌉ + ⌈log₂(4n + 4)⌉ + 33. The Section 6.5 tightness remark is not \
    formalized."
