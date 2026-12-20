/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Classes.CatalyticSpace.BCP
import CslibFrontier.Computability.Complexity.Classes.CatalyticSpace.ImmermanSzelepcsenyi

/-!
# Collected results: catalytic space collapses (KMPS Theorems 3, 4, and 6)
-/

register_result "kmps-catalytic-savitch" where
  title := "Catalytic Savitch theorem: CNSPACE(s, c) ⊆ CSPACE(O(s^2), O(c))"
  topic := "space complexity"
  sources := [
    { paper := KouckyMertzPyneSami2025,
      theorem := "Theorem 3",
      locator := "arXiv:2504.08444v1 (11 April 2025), §1.3 (printed p. 2 / PDF p. 3) and \
        §3.1 derivation (printed pp. 4–5 / PDF pp. 5–6)" }
  ]
  theorems := [Cslib.Complexity.CNSPACE_subset_CSPACE_sq]
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet primary-source check PASS by codex-source-edemaine-18671 \
    (under edemaine) at commit 1953c736cafe81295202de183e78c4507db4bca4 against \
    KouckyMertzPyneSami2025 (arXiv:2504.08444v1); \
    https://github.com/cslib-community/cslib-frontier/pull/18671#pullrequestreview-6428648718. \
    Agent review is not human review."
  scope := "Native finite-state binary-alphabet multi-tape catalytic classes CNSPACE and CSPACE \
    over any injective encoding enc : α ↪ List Bool (specializing to binary languages at \
    enc = id), with arbitrary initial binary catalyst of length c(n), universal branchwise halting \
    and exact bit-for-bit catalyst restoration, and c(n) ≤ 2 ^ s(n) supplied by CNSPACE \
    membership. Holds for all s, c : ℕ → ℕ with Nat.log2 n ≤ s n ≤ c n without any \
    space-constructibility assumption, yielding deterministic CSPACE bounds D * (s n + 1) ^ 2 \
    clean space and D_c * (c n + 1) catalyst space (additive +1 handles n = 0, 1). Derived via \
    CNSPACE_subset_CPrSPACE composed with CPrSPACE_subset_CSPACE_sq."

register_result "kmps-catalytic-immerman-szelepcsenyi" where
  title := "Catalytic Immerman–Szelepcsényi theorem: coCNSPACE(s, c) ⊆ CNSPACE(O(s), O(c))"
  topic := "space complexity"
  sources := [
    { paper := KouckyMertzPyneSami2025,
      theorem := "Theorem 4",
      locator := "arXiv:2504.08444v1 (11 April 2025), §1.3 (printed p. 2 / PDF p. 3) and \
        §3.1 derivation (printed pp. 4–5 / PDF pp. 5–6)" }
  ]
  theorems := [Cslib.Complexity.coCNSPACE_subset_CNSPACE]
  corollaries := [Cslib.Complexity.CNSPACE_subset_coCNSPACE]
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet primary-source check PASS by codex-source-edemaine-18671 \
    (under edemaine) at commit 1953c736cafe81295202de183e78c4507db4bca4 against \
    KouckyMertzPyneSami2025 (arXiv:2504.08444v1); \
    https://github.com/cslib-community/cslib-frontier/pull/18671#pullrequestreview-6428648718. \
    Agent review is not human review."
  scope := "Native finite-state binary-alphabet multi-tape nondeterministic catalytic classes \
    coCNSPACE and CNSPACE over any injective encoding enc : α ↪ List Bool, with arbitrary initial \
    binary catalyst of length c(n), universal branchwise halting and exact bit-for-bit catalyst \
    restoration on every nondeterministic path, and c(n) ≤ 2 ^ s(n) supplied by input class \
    membership. Holds for all s, c : ℕ → ℕ with Nat.log2 n ≤ s n ≤ c n without any \
    space-constructibility assumption, yielding clean space D * (s n + 1) and catalyst space \
    D_c * (c n + 1). Corollary CNSPACE_subset_coCNSPACE obtains the reverse containment by \
    applying Theorem 4 to Aᶜ."

register_result "kmps-catalytic-bcp" where
  title := "Catalytic Borodin–Cook–Pippenger theorem: CPrSPACE(s, c) ⊆ CSPACE(O(s^2), O(c))"
  topic := "space complexity"
  sources := [
    { paper := KouckyMertzPyneSami2025,
      theorem := "Theorem 6",
      locator := "arXiv:2504.08444v1 (11 April 2025), §1.3 (printed p. 2 / PDF p. 3) and \
        §3.1 derivation (printed pp. 4–5 / PDF pp. 5–6)" }
  ]
  theorems := [Cslib.Complexity.CPrSPACE_subset_CSPACE_sq]
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet primary-source check PASS by codex-source-edemaine-18671 \
    (under edemaine) at commit 1953c736cafe81295202de183e78c4507db4bca4 against \
    KouckyMertzPyneSami2025 (arXiv:2504.08444v1); \
    https://github.com/cslib-community/cslib-frontier/pull/18671#pullrequestreview-6428648718. \
    Agent review is not human review."
  scope := "Native finite-state binary-alphabet multi-tape unbounded-error randomized catalytic \
    class CPrSPACE and deterministic CSPACE over any injective encoding enc : α ↪ List Bool, \
    with arbitrary initial binary catalyst of length c(n), universal branchwise halting and exact \
    bit-for-bit catalyst restoration, and c(n) ≤ 2 ^ s(n) supplied by CPrSPACE membership. Holds \
    for all s, c : ℕ → ℕ with Nat.log2 n ≤ s n ≤ c n without any space-constructibility \
    assumption, yielding deterministic clean space D * (s n + 1) ^ 2 and catalyst space \
    D_c * (c n + 1). Tie-rule convention: CPrSPACE (CPrL.lean) uses strict acceptance probability \
    p > 1/2 on yes instances and p ≤ 1/2 on no instances (ties reject), whereas KMPS §2 \
    Definition 2 requires strict > 1/2 correctness probability on both sides; Lean's larger \
    admitted class makes the inclusion into CSPACE(O(s^2), O(c)) at least as strong."
