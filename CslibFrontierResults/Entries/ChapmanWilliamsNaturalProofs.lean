/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Circuit.Boolean.NaturalProof.SelfReducible

/-!
# Chapman–Williams natural-proof equivalence against one-sided and self-certifying solvers
-/

open Cslib.Circuits.Boolean in
register_result "chapman-williams-one-sided-natural-proofs" where
  title := "Direct subpolynomial-advice, positive-supported natural properties useful against \
    one-sided solvers characterize P/poly lower bounds and NP ⊄ P/poly"
  topic := "meta-complexity"
  original := true
  sources := []
  theorems := [
    notMem_PPoly_iff_exists_isDirectNatural_oneSidedPPoly,
    forall_eventually_lt_complexity_iff_exists_isDirectNatural_oneSidedPPoly,
    exists_selfCertifying_SAT_solver,
    NP_not_subset_PPoly_iff_exists_isDirectNatural_SAT
  ]
  corollaries := [
    SAT_mem_PPolyOn_iff_image_mem_PPoly,
    eventually_pow_le_sqrtLogBound,
    PWithSqrtLogAdvice_subset_PPoly,
    SubpolyDepthTwoAC0_subset_AC0
  ]
  scope := "Library-original direct, positive-supported, subpolynomial-advice/wire formalization \
    of the one-sided natural-proof equivalence following the circuit-input game of \
    ChapmanWilliams2015. Eliminates both the NaturalProof.IsNatural (∃ D ⊆ C) subset loophole \
    (via NaturalProof.IsDirectNatural, so A.slice n belongs to the large constructive property C \
    itself) and the nonuniform AC⁰ / negative-witness collapse (via PositiveSupported A C together \
    with simultaneous membership in PWithSqrtLogAdvice c — uniform P with strictly subpolynomial \
    2^(c*(⌊√⌊log₂ N⌋⌋ + 1)) = N^{o(1)} advice — and SubpolyDepthTwoAC0 c — depth-2 \
    unbounded-fan-in circuits of strictly subpolynomial 2^(c*(⌊√⌊log₂ N⌋⌋ + 1)) size and total \
    wire count). Proves exact equivalences for A ∉ PPoly (infinitely-often usefulness against \
    OneSidedPPoly A), almost-everywhere superpolynomial De Morgan complexity \
    (NaturalProof.IsUseful), and NP ⊄ P/poly via self-certifying SAT solvers \
    (exists_selfCertifying_SAT_solver). Upgrading the uniform advice evaluator from \
    PWithSqrtLogAdvice to DLOGTIME-uniform AC⁰ with subpolynomial advice remains open (#12200)."
