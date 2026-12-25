/-
Copyright (c) 2026 Samuel Schlesinger, Tim Huber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Tim Huber
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Classes.Oracle.PSPACECounting

/-!
# Collected results: relativized `PSPACE`, `PP`, and `⊕P` inside `PSPACE^A`
-/

register_result "pspace-oracle-counting-inclusions" where
  title := "Relativized PSPACE, PP, and ⊕P inclusions relative to a PSPACE^A oracle"
  topic := "space complexity"
  original := true
  sources := [
    { paper := Fortnow2026Oracle,
      theorem := "PP containment relative to a PSPACE^A oracle, ⊕P^A bound, and Lemma 4.3 \
        (composed ⊕P^{PP^A} bound) (background)",
      locator := "Preprint of December 2026, Section 4.1 (p. 19) and Lemma 4.3 (p. 20)" },
    { paper := AroraBarak09,
      theorem := "Oracle Turing machine setup (background)",
      locator := "Section 3.4" }
  ]
  theorems := [
    Cslib.Complexity.PSPACEWithOracle_subset_PSPACEWithOracle,
    Cslib.Complexity.PPWithOracle_subset_PSPACEWithOracle,
    Cslib.Complexity.ParityPWithOracle_subset_PSPACEWithOracle
  ]
  review := .recorded
  scope := "Library formulations over the oracle Turing machine setup of Arora and Barak \
    (2009, Section 3.4): for every instance encoding enc : α ↪ List Bool and every pair of \
    oracles A, B : Set (List Bool) with B ∈ PSPACEWithOracle A encBits, proves \
    PSPACEWithOracle B enc ⊆ PSPACEWithOracle A enc, \
    PPWithOracle B enc ⊆ PSPACEWithOracle A enc, and \
    ParityPWithOracle B enc ⊆ PSPACEWithOracle A enc. Cslib.Complexity.PSPACEWithOracle uses \
    deterministic multi-tape oracle machines (Turing.MultiTapePTM.answerStep) charging encoded \
    output length, every work tape, the pending query buffer, and the answer tape against a \
    polynomial in |enc a|. Generalizes the empty-base-oracle bound PPWithOracle_subset_PSPACE \
    and supplies the relativized PP^{⊕P^A} ⊆ PSPACE^A and ⊕P^{PP^A} ⊆ PSPACE^A combinators \
    motivated by Fortnow (2026, Section 4.1, p. 19; Lemma 4.3, p. 20); assembling the composed \
    strict containment PP^{⊕P^A} ⊊ PSPACE^A of Fortnow's Theorem 4.2 remains open and is tracked \
    in CslibFrontierResults/Entries/FortnowPPParityPOracle.lean."
