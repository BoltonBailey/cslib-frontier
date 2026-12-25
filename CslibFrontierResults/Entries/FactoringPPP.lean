/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Classes.TFNP.FactoringPPP

/-!
# Collected results: modular order witnesses and special-form integer factoring in `PPP`
-/

register_result "factoring-order-witness-in-ppp" where
  title := "Modular order-multiple (or factor) witnesses and deterministic special-form integer \
    factoring (given a nonresidue base with jacobiSym g N ≠ jacobiSym (-1) N) in PPP"
  topic := "search problems"
  sources := [
    { paper := Jerabek2016,
      theorem := "Section 1 (Buresh-Oppenheim special-form factoring witness in PPP) and \
        Section 2 (PPP via Pigeon)",
      locator := "arXiv:1207.5220v3 (29 July 2015), pp. 1–3" }
  ]
  theorems := [
    Cslib.Complexity.OrderMultipleOrFactor_mem_PPP,
    Cslib.Complexity.FactorOrOrderWitness_searchReducible_OrderMultipleOrFactor,
    Cslib.Complexity.FactorOrOrderWitness_mem_PPP,
    Cslib.Complexity.FactorOrOrderWitness_factor_of_not_isSquare_neg_one,
    Cslib.Complexity.FactorOrOrderWitness_factor_of_dvd_prime_mod_four_eq_three,
    Cslib.Complexity.FactorOrOrderWitness_factor_of_blum_jacobi
  ]
  corollaries := [
    Cslib.Complexity.OrderMultipleOrFactor_mem_FNP,
    Cslib.Complexity.FactorOrOrderWitness_mem_FNP
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author agent audit at 0d67ba64b39 on 2026-12-11 by \
    reviewer-t1-1c-shard2 (not human review). Checked all 6 theorems, 2 corollaries, \
    OrderMultipleOrFactor, FactorOrOrderWitness, and Cslib.Complexity.PPP for faithfulness and \
    non-vacuity. Verified Jerabek2016 (arXiv:1207.5220v3, https://arxiv.org/pdf/1207.5220.pdf, \
    SHA-256 83df89e189a4a295) at §1 (pp. 1–2) and §2 (p. 3). BureshOppenheim2006 UToronto URL \
    returned HTTP 404 and remains credited in scope."
  scope := "Uniform polynomial-time multi-tape PPP (rather than nonuniform circuits) \
    encFactoringInstance search problems over FactoringInstance \
    ⟨modulus, base⟩ and tagged FactorOrderWitness ⟨isFactor, value⟩ (encoded via enc_structure). \
    Proves OrderMultipleOrFactor ∈ PPP via Pigeon on e ↦ g ^ e mod N (returning a positive \
    order multiple 0 < x < 2 ^ N.bits.length with g ^ x ≡ 1 [MOD N], not necessarily the exact \
    multiplicative order, or a proper factor of N), Levin-reduces \
    FactorOrOrderWitness to OrderMultipleOrFactor via dyadic order halving (placing \
    FactorOrOrderWitness ∈ PPP), and proves deterministic factor extraction whenever ¬ IsSquare \
    (-1 : ZMod N), ¬ IsSquare (g : ZMod N), and jacobiSym (g : ℤ) N ≠ jacobiSym (-1) N — \
    specializing to N ≡ 1 [MOD 4] divisible by a prime q ≡ 3 [MOD 4] with jacobiSym g N = -1 and \
    to Blum semiprimes N = p * q. Historical credits (unverified texts): Papadimitriou1994PPAD \
    and BureshOppenheim2006. Scope relative to Jerabek2016: randomized base sampling \
    (Factoring ≤_m^{RP} PPP) and Jeřábek's general-integer PWPP reduction (FacRootMul ∈ PWPP, \
    Theorems 3.5 & 3.7 of arXiv:1207.5220) are not formalized here and remain open."
