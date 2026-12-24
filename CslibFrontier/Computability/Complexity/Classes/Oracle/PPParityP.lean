/-
Copyright (c) 2026 Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Oracle.ParityCells
public import CslibFrontier.Computability.Complexity.Classes.PP.Oracle
public import CslibFrontier.Computability.Complexity.Classes.SharpP.Lowness
import CslibFrontier.Computability.Complexity.Classes.Oracle.ParityStage
import CslibFrontier.Computability.Complexity.Classes.Oracle.ParityUpperBound

/-!
# An oracle where `⊕P^{PP}` is not contained in `PP^{⊕P}`

Fortnow, *Resolving the Open Oracle Questions of Worlds to Die Harder For*, Problem 5.5 of the
survey *Worlds to Die Harder For*, which takes it from *Worlds to Die For* of Hemaspaandra,
Ramachandran and Zimand: there is an oracle `A` relative to which `PP^{⊕P}` does not contain
`⊕P^{PP}`. Together with the containments of both classes in `PSPACE^A`,
which are not formalized here, it makes `PP^{⊕P^A}` strictly smaller than `PSPACE^A`. By the
preprint's own account the reduction to the correlation bound was written out by an AI system. The
separating language is a tally language, the levels `m` at which the xor of the majorities of the
blocks of cells in `A` is true (`Cslib.Complexity.xorMajorityLanguage`). It lies in `⊕P^{PP^A}` for
every oracle `A` (`Cslib.Complexity.xorMajorityLanguage_mem_ParityPWithPPOracle`), and for a
suitable oracle no language in `⊕P^A` makes it a language in `PP^B`
(`Cslib.Complexity.exists_oracle_xorMajorityLanguage_notMem_PPWithParityPOracle`). The reason is the
correlation bound of Chattopadhyay, Hatami, Lee, Lovett, Tal and Viola
(`Cslib.BitString.abs_expect_signVal_xorMajority_mul_signVal_le_allField`): the answers of a `⊕P`
oracle are polynomials of low degree over `ZMod 2` in the cells, a majority machine thresholds
polynomials of low degree, and a threshold of few polynomials of low degree does not compute the xor
of majorities (`Cslib.BitString.not_forall_xorMajority_iff_threshold`).

## Main definitions

* `Cslib.Complexity.PPWithParityPOracle`: `PP^{⊕P^A}`, the languages decided by majority with an
  oracle in `⊕P^A`.
* `Cslib.Complexity.ParityPWithPPOracle`: `⊕P^{PP^A}`, the parity languages with an oracle in
  `PP^A`.

## Main results

* `Cslib.Complexity.xorMajorityLanguage_mem_ParityPWithPPOracle`: the tally language of cells is in
  `⊕P^{PP^A}` for every oracle `A`.
* `Cslib.Complexity.exists_oracle_xorMajorityLanguage_notMem_PPWithParityPOracle`: for some oracle
  `A` the tally language is in `⊕P^{PP^A}` but not in `PP^{⊕P^A}`.
* `Cslib.Complexity.exists_oracle_parityPWithPPOracle_not_subset`: some oracle `A` has
  `⊕P^{PP^A} ⊄ PP^{⊕P^A}`.

## Implementation notes

The oracle comes from choice, as in the proof of Baker, Gill and Solovay in
`Cslib.Complexity.exists_oracle_diagonal`, from the stages of
`Cslib.Complexity.ParityClaim.exists_stage`. The paper's level `m` has `m - 1` blocks of `m + 1`
cells; here a level has `2 ^ (m + 1) - 1` blocks of as many cells, an odd number, so
that a machine reads each cell from a word of the level, and the stage selects the level large
enough. The containments `PP^{⊕P^A} ⊆ PSPACE^A` and `⊕P^{PP^A} ⊆ PSPACE^A`, which give the paper's
strict containment of `PP^{⊕P}` in `PSPACE` relative to `A`, are not formalized, as the library has
no relativized polynomial space combinators.

## References

* [L. Fortnow, *Resolving the Open Oracle Questions of Worlds to Die Harder
  For*][Fortnow2026Oracle], Section 4 (Theorem 4.2)
* [L. A. Hemaspaandra, A. Ramachandran, M. Zimand, *Worlds to Die
  For*][HemaspaandraRamachandranZimand1995]
* [E. Chattopadhyay, P. Hatami, C. H. Lee, S. Lovett, A. Tal, E. Viola, *Exponential Correlation
  Bounds for Polynomials*][CHLLTV2026]
-/

@[expose] public section

namespace Cslib.Complexity

open Turing.MultiTapeTM

/-- **`PP^{⊕P^A}`**: the languages decided by majority in polynomial time with an oracle in
`⊕P^A`. -/
def PPWithParityPOracle {α : Type} (A : Set (List Bool)) (enc : α ↪ List Bool) : Set (Set α) :=
  ⋃ B ∈ ParityPWithOracle A encBits, PPWithOracle B enc

/-- **`⊕P^{PP^A}`**: the languages decided by parity of the accepted certificates, in polynomial
time, with an oracle in `PP^A`. -/
def ParityPWithPPOracle {α : Type} (A : Set (List Bool)) (enc : α ↪ List Bool) : Set (Set α) :=
  ⋃ B ∈ PPWithOracle A encBits, ParityPWithOracle B enc

/-- Membership in `PP^{⊕P^A}`: a language is decided by majority with an oracle in `⊕P^A`. -/
theorem mem_PPWithParityPOracle {α : Type} {A : Set (List Bool)} {enc : α ↪ List Bool}
    {L : Set α} :
    L ∈ PPWithParityPOracle A enc ↔ ∃ B ∈ ParityPWithOracle A encBits, L ∈ PPWithOracle B enc := by
  simp only [PPWithParityPOracle, Set.mem_iUnion, exists_prop]

/-- Membership in `⊕P^{PP^A}`: a language is decided by parity with an oracle in `PP^A`. -/
theorem mem_ParityPWithPPOracle {α : Type} {A : Set (List Bool)} {enc : α ↪ List Bool}
    {L : Set α} :
    L ∈ ParityPWithPPOracle A enc ↔ ∃ B ∈ PPWithOracle A encBits, L ∈ ParityPWithOracle B enc := by
  simp only [ParityPWithPPOracle, Set.mem_iUnion, exists_prop]

/-- The tally language of cells is in `⊕P^{PP^A}`, for every oracle `A`. -/
theorem xorMajorityLanguage_mem_ParityPWithPPOracle (A : Set (List Bool)) :
    xorMajorityLanguage A ∈ ParityPWithPPOracle A encUnary :=
  mem_ParityPWithPPOracle.2 (xorMajorityLanguage_mem_parityP_ppOracle A)

/-- **Fortnow's oracle.** Some oracle `A` has a tally language in `⊕P^{PP^A}` that is not in
`PP^{⊕P^A}` [Fortnow2026Oracle, Theorem 4.2 and Remark 4.7]. -/
theorem exists_oracle_xorMajorityLanguage_notMem_PPWithParityPOracle :
    ∃ A : Set (List Bool), xorMajorityLanguage A ∈ ParityPWithPPOracle A encUnary ∧
      xorMajorityLanguage A ∉ PPWithParityPOracle A encUnary := by
  obtain ⟨A, hA⟩ := exists_oracle_not_holds
  refine ⟨A, xorMajorityLanguage_mem_ParityPWithPPOracle A, fun h => ?_⟩
  obtain ⟨B, hB, hL⟩ := mem_PPWithParityPOracle.1 h
  obtain ⟨D, hD⟩ := exists_parityClaim_holds hL hB
  exact hA D hD

/-- **`⊕P^{PP}` is not contained in `PP^{⊕P}` relative to some oracle**, for languages of unary
encodings of numbers (tally languages). -/
theorem exists_oracle_parityPWithPPOracle_not_subset :
    ∃ A : Set (List Bool), ¬ ParityPWithPPOracle A encUnary ⊆ PPWithParityPOracle A encUnary := by
  obtain ⟨A, hmem, hnot⟩ := exists_oracle_xorMajorityLanguage_notMem_PPWithParityPOracle
  exact ⟨A, fun h => hnot (h hmem)⟩

end Cslib.Complexity
