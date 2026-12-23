/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Classes.Oracle.ZPPNP
import CslibFrontier.Computability.Complexity.Classes.S2P.SearchToDecision

/-!
# Collected results: Fortnow's `S₂P`-Search `≡ TFNP^NP` equivalence and collapse (`Fortnow2025`)
-/

register_result "fortnow-s2p-search-tfnp-np" where
  title := "Fortnow: S₂P-Search is equivalent to TFNP^NP"
  topic := "search problems"
  sources := [
    { paper := Fortnow2025,
      theorem := "Theorem 4 (S₂P-Search is equivalent to TFNP^NP)",
      locator := "arXiv:2512.02808v1, §3 (§3.1–§3.2), pp. 2–3" }
  ]
  theorems := [
    Cslib.Complexity.S2PSearch_subset_TFNPNP,
    Cslib.Complexity.exists_mem_S2PSearch_searchReducible_of_mem_TFNPNP,
    Cslib.Complexity.mem_TFNPNP_iff_exists_mem_S2PSearch_searchReducible
  ]
  corollaries := [
    Cslib.Complexity.TFNPNP_eq_TFNPWithOracle_image_SAT,
    Cslib.Complexity.searchReducible_s2pSearch_s2pSearchUntagged,
    Cslib.Complexity.searchReducible_s2pSearchUntagged_s2pSearch,
    Cslib.Complexity.S2PSearch_subset_ZPPSearchNP_iff_TFNPNP_subset_ZPPSearchNP
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet primary-source check by codex-source-18453 \
    (https://github.com/cslib-community/cslib-frontier/pull/18453#issuecomment-7866617735) \
    passed at 1f78309e1d against Fortnow arXiv:2512.02808v1 PDF (2 Dec 2025, Definitions 1–3, \
    Theorem 4, §§3.1–3.2, pp. 1–3); reviewer did not read Cai's paper independently, rerun Lean, \
    or conduct another whole code review."
  scope := "Unconditional polynomial-time equivalence between S₂P-Search (S2PSearch) and TFNP^NP \
    (TFNPNP, collapsing via Cook–Levin to TFNPWithOracle (encCNF '' SAT)) polymorphic in \
    (α : Type) and (enc : α ↪ List Bool) on the library's multi-tape deterministic and oracle \
    polynomial-time machine models. Representation choices relative to Fortnow's Definitions 1–3 \
    (arXiv:2512.02808v1, pp. 1–2): (a) S2PSearch allows distinct witness-length polynomials (p, q) \
    and 1-bit searchSum tagging (matching S2P.lean's IsS2PVerifier), whereas Definitions 1–2 use \
    equal-length untagged witnesses; for equal-length verifiers (p, p, V), mutual SearchReducible \
    equivalence with untagged s2pSearchUntagged is proved; (b) the backward reduction works \
    directly over an arbitrary NP oracle verifier (q_O, V_O) with unary step index j \
    (List.count true) rather than first Cook–Levin-reducing the oracle to SAT; (c) the combined \
    characterization mem_TFNPNP_iff_exists_mem_S2PSearch_searchReducible is stated within \
    FNPWithOracle (encCNF '' SAT) since arbitrary undecidable relations can search-reduce to \
    total ones without lying in FNP^NP."

register_result "fortnow-s2p-search-to-decision-collapse" where
  title := "Fortnow: search-to-decision for S₂P implies Σ₂P ∩ Π₂P ⊆ ZPP^NP"
  topic := "search problems"
  sources := [
    { paper := Fortnow2025,
      theorem := "Corollary 5 (if search reduces to decision for S₂P, then Σ₂P ∩ Π₂P ⊆ ZPP^NP)",
      locator := "arXiv:2512.02808v1, §4, p. 3" }
  ]
  theorems := [
    Cslib.Complexity.SigmaP_two_inter_PiP_two_subset_ZPPNP_of_S2PSearch_reduces_to_S2P,
    Cslib.Complexity.SigmaP_two_inter_PiP_two_subset_ZPPNP_of_S2PSearch_subset_ZPPSearchNP
  ]
  corollaries := [
    Cslib.Complexity.PWithOracle_subset_ZPPWithOracle_of_mem_ZPPWithOracle,
    Cslib.Complexity.PWithOracle_subset_ZPPNP_of_mem_S2P,
    Cslib.Complexity.exists_searchSum_mem_TFNPNP_of_mem_SigmaP_two_inter_PiP_two,
    Cslib.Complexity.searchDomain_mem_ZPPWithOracle_of_searchSum_mem_ZPPSearchWithOracle
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet primary-source check by codex-source-18453 \
    (https://github.com/cslib-community/cslib-frontier/pull/18453#issuecomment-7866617735) \
    passed at 1f78309e1d against Fortnow arXiv:2512.02808v1 PDF (2 Dec 2025, Definitions 1–3, \
    Corollary 5, §4, p. 3); reviewer did not read Cai's paper independently, rerun Lean, or \
    conduct another whole code review."
  scope := "Conditional collapse Σ₂P ∩ Π₂P ⊆ ZPP^NP polymorphic in (α : Type) and \
    (enc : α ↪ List Bool), proved at two explicit oracle-function interfaces: (a) deterministic \
    search-to-decision (SigmaP_two_inter_PiP_two_subset_ZPPNP_of_S2PSearch_reduces_to_S2P) \
    assumes each S ∈ S2PSearch enc has an S₂P decision oracle O ∈ S2P encBits and a \
    ComputableInPolyTimeWithOracle O solver f : α → Option (List Bool) (encSilentOption encBits) \
    satisfying SolvesSearch S f, then lowers P^O to ZPP^NP via Cai's S₂P ⊆ ZPP^NP \
    (S2P_subset_ZPPNP) and relativized P^{ZPP^A} ⊆ ZPP^A (Oracle.ZPPNP); (b) zero-error \
    randomized search (SigmaP_two_inter_PiP_two_subset_ZPPNP_of_S2PSearch_subset_ZPPSearchNP) \
    models ZPPSearch^NP via seeded Option (Option (List Bool)) machines (none = abort, some none = \
    certified no solution, some (some w) = valid solution w) with ≥ 1/2 answer probability on \
    every instance over uniform p(|enc a|)-bit random strings (ZPPSearchWithOracle) rather than \
    expected polynomial time."
