/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.RiceManyOne

/-!
# Collected results: many-one hardness form of Rice's theorem
-/

register_result "rice-many-one" where
  title := "Rice's theorem in many-one hardness and undecidability forms for multi-tape \
    Turing machines"
  topic := "computability"
  sources := [
    { paper := Odifreddi1989,
      theorem := "Theorem II.2.9 (with Definitions II.2.8, II.5.18, and III.2.1)",
      locator := "printed pp. 150–151, 228–229, and 257 (author PDF pp. 163–164, 241–242, \
        and 270)" },
    { paper := Rice1953, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Turing.MultiTapeTM.rice_manyOne,
    Turing.MultiTapeTM.rice_undecidable
  ]
  scope := "Native deterministic binary multi-tape Turing machines (MultiTapeTM) with total \
    description decoding decodeDesc : List Bool -> Desc and halting-domain semantics \
    langOfDesc w = {x | (decodeDesc w).Halts (x.map eBit)}, shown to coincide with \
    {L : Set (List Bool) | IsRE L encBits} by isRE_iff_exists_langOfDesc. For every nonempty \
    proper subset 𝔸 of {L | IsRE L encBits}, rice_manyOne establishes a computable mapping \
    reduction (MappingReducible (encPair encBits encBits) encBits) from either haltingProblem \
    (the pair halting set K₀, Odifreddi Theorem II.2.7, p. 150) or haltingProblemᶜ to the index \
    set langPropertySet 𝔸 = {w | langOfDesc w ∈ 𝔸}, matching the two-case reduction proof of \
    Odifreddi Theorem II.2.9 (p. 151, where the source reduces from self-halting K and states \
    index sets of r.e. classes in Definition II.5.18, pp. 228–229); rice_undecidable derives \
    ¬IsDecidable (langPropertySet 𝔸) encBits as a corollary. Odifreddi1989 locators were checked \
    firsthand in the author's open CRT1.pdf; Rice1953 internal locators were not inspected \
    directly."
