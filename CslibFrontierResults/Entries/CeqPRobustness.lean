/-
Copyright (c) 2026 Edward Lockhart, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart, Samuel Schlesinger
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Classes.CeqP.Robustness

/-!
# Collected results: `C=P` threshold characterization and exponential-target `LWPP`
-/

register_result "ceqp-accepting-count-threshold" where
  title := "Accepting-count threshold characterization of C₌P"
  topic := "counting complexity"
  sources := [
    { paper := HemaspaandraEtAl2018, theorem := "Definition 2.8 and Theorem 2.9",
      locator := "arXiv:1711.01250v2, Section 2, Definition 2.8 and Theorem 2.9" }
  ]
  theorems := [Cslib.Complexity.mem_CeqP_iff_exists_SharpP_eq]
  scope := "For every injective input encoding enc : α ↪ List Bool, membership in CeqP enc \
    (zero sets of verifier-based GapP functions) holds iff there exist a #P function f and a \
    polynomial-time binary-integer threshold h such that a ∈ A ↔ (f a : ℤ) = h a, recovering \
    the source's binary-word statement at encBits."

register_result "indexed-lwpp-subset-coceqp" where
  title := "Every r-LWPP class is contained in coC₌P"
  topic := "counting complexity"
  sources := [
    { paper := HemaspaandraEtAl2018, theorem := "Theorem 2.10",
      locator := "arXiv:1711.01250v2, Section 2, Definition 2.6 and Theorem 2.10" }
  ]
  theorems := [Cslib.Complexity.indexedLWPP_subset_coCeqP]
  scope := "For every target-count function r : ℕ → ℕ and every injective input encoding \
    enc : α ↪ List Bool, IndexedLWPP r enc is contained in coCeqP enc. Targets are computed in \
    polynomial time from unary input length (enc a).length and binary index \
    1 ≤ i ≤ r (enc a).length as nonzero binary integers; total f : ℕ × ℕ → ℤ also requires \
    f (n, 0) ≠ 0, which is equivalent since index 0 is excluded from the accepted range."

register_result "coceqp-eq-exp-lwpp" where
  title := "coC₌P equals Exp-LWPP"
  topic := "counting complexity"
  sources := [
    { paper := HemaspaandraEtAl2018, theorem := "Theorem 5.2",
      locator := "arXiv:1711.01250v2, Section 5, Definition 5.1 and Theorem 5.2 (p. 12)" }
  ]
  theorems := [Cslib.Complexity.coCeqP_eq_expLWPP]
  scope := "For every injective input encoding enc : α ↪ List Bool, coCeqP enc equals \
    ExpLWPP enc = ⋃_{c > 0} IndexedLWPP (fun n => 2 ^ (n ^ c + c)) enc, where targets are \
    computed in polynomial time from unary input length and binary index 1 ≤ i ≤ 2^(n^c + c) \
    as nonzero binary integers. Generalizes the source's binary-word equality (recovered at \
    encBits) using verifier-based GapP functions."

register_result "np-subset-exp-lwpp" where
  title := "NP is contained in Exp-LWPP"
  topic := "counting complexity"
  sources := [
    { paper := HemaspaandraEtAl2018, theorem := "Corollary 5.3",
      locator := "arXiv:1711.01250v2, Section 5, Corollary 5.3 (p. 12)" }
  ]
  theorems := [Cslib.Complexity.np_subset_expLWPP]
  scope := "Immediate unconditional corollary of NP ⊆ coC=P and coC=P = Exp-LWPP for every \
    injective input encoding enc : α ↪ List Bool (recovering the binary-word inclusion at \
    encBits)."
