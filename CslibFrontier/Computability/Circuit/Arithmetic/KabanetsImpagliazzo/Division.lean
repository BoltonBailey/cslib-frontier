/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.KabanetsImpagliazzo.Division.BitSize
public import CslibFrontier.Computability.Circuit.Arithmetic.KabanetsImpagliazzo.Division.Verification
public import CslibFrontier.Computability.Circuit.Arithmetic.PIT
public import CslibFrontier.Computability.Circuit.Boolean.PPoly
public import CslibFrontier.Computability.Complexity.Classes.BPP
public import CslibFrontier.Computability.Complexity.Classes.EXP
public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Complexity.Classes.RP
import CslibFrontier.Computability.Circuit.Arithmetic.KabanetsImpagliazzo
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Complexity.Classes.Time.Subexp
import CslibFrontier.Computability.Complexity.Reduction.BitHard

/-!
# Encoded-bit-size rational-division steps toward Kabanets–Impagliazzo

Re-exports the encoded-bit-size rational-division circuit classes and permanent verification
results and derives the disjunction steps after [KabanetsImpagliazzo2004], [Strassen1973b],
[AKS2004], and the 2007-01-08 web draft [AroraBarak07] (the full cited theorem remains open under
#16470 and #891):

* `Division.BitSize`: `PolynomialFamily.HasPolyBitSizeRatDivCircuits`,
  `PolynomialFamily.HasSubexpBitSizeRatDivCircuits`, `VP ℚ` embedding, integer embeddings, and
  `{0, 1, -1}` (`SignType`) equivalences.
* `Division.Verification`: cleared-denominator Laplace and affine-line 0/1 permanent verification
  in `NP ∩ coNP` and `NSUBEXP ∩ coNSUBEXP` directly from `IntPIT`.

Internal submodules (privately imported by `Division.Verification`, not re-exported here):

* `Division.Laplace`: cleared-denominator Laplace check circuits, raw codes, and polytime compiler.
* `Division.AffineLine`: integer circuit magnitude bounds, small-prime nonvanishing, and
  polynomial-time affine-line interpolation certificates.

## Scope and limitations

`HasPolyBitSizeRatDivCircuits` and `HasSubexpBitSizeRatDivCircuits` charge every rational
constant's binary encoding (`encRatDivArithCircuit 1`) and require `Circuit.IsDivisionValid` on
every gate. Unrestricted-constant `VPDiv ℚ`, the rational-division integer-matrix permanent oracle,
and word-returning `PWithFunctionOracle` bridges remain open (#16470, #891). This module does not
import any `Circuit/Arithmetic/Separation/*` module.

## Main results

* `Cslib.Circuits.Arithmetic.kabanets_impagliazzo_ratDiv_of_IntPIT_mem_NSUBEXP`
* `Cslib.Circuits.Arithmetic.kabanets_impagliazzo_ratDiv_of_PIT_mem_NSUBEXP`
* `Cslib.Circuits.Arithmetic.kabanets_impagliazzo_ratDiv_of_coRP_subset_NSUBEXP`
* `Cslib.Circuits.Arithmetic.kabanets_impagliazzo_ratDiv_of_IntPIT_mem_NP`
* `Cslib.Circuits.Arithmetic.kabanets_impagliazzo_ratDiv_of_PIT_mem_NP`
* `Cslib.Circuits.Arithmetic.kabanets_impagliazzo_ratDiv_of_PITInP`
* `Cslib.Circuits.Arithmetic.kabanets_impagliazzo_ratDiv_of_coRP_subset_NP`
* `Cslib.Circuits.Arithmetic.kabanets_impagliazzo_ratDiv_of_BPP_eq_P`

## References

* [V. Kabanets, R. Impagliazzo, *Derandomizing Polynomial Identity Tests Means Proving Circuit
  Lower Bounds*][KabanetsImpagliazzo2004]
* [V. Strassen, *Vermeidung von Divisionen*][Strassen1973b]
* [M. Agrawal, N. Kayal, N. Saxena, *PRIMES is in P*][AKS2004]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*, draft of
  2007-01-08][AroraBarak07]
-/

public section

namespace Cslib.Circuits.Arithmetic

open Cslib.Complexity Cslib.Circuits.Boolean _root_.Turing.MultiTapeTM

/-- Intermediate step, after [KabanetsImpagliazzo2004] and [AroraBarak07], and not the cited
theorem (`IntPIT ∈ NSUBEXP` regime): `NEXP ⊄ P/poly ∨ ¬ (permFamily ℚ).HasPolyBitSizeRatDivCircuits`
(unrestricted `VPDiv ℚ` remains open, #16470, #891). -/
theorem kabanets_impagliazzo_ratDiv_of_IntPIT_mem_NSUBEXP
    (hPIT : IntPIT ∈ NSUBEXP (encIntArithCircuit 1)) :
    (∃ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits ∧ L ∉ PPoly) ∨
      ¬ (permFamily ℚ).HasPolyBitSizeRatDivCircuits := by
  by_cases hperm : (permFamily ℚ).HasPolyBitSizeRatDivCircuits
  · exact Or.inl (exists_NEXP_notMem_PPoly_of_bitGraph_mem_NSUBEXP
      (bitGraph_zeroOnePermanent_mem_NSUBEXP_of_ratDiv_IntPIT_NSUBEXP hPIT hperm)
      (compl_bitGraph_zeroOnePermanent_mem_NSUBEXP_of_ratDiv_IntPIT_NSUBEXP hPIT hperm))
  · exact Or.inr hperm

/-- Intermediate step, after [KabanetsImpagliazzo2004] and [AroraBarak07], and not the cited
theorem (`PIT ∈ NSUBEXP` regime): `NEXP ⊄ P/poly ∨ ¬ (permFamily ℚ).HasPolyBitSizeRatDivCircuits`
(#16470, #891 remain open). -/
theorem kabanets_impagliazzo_ratDiv_of_PIT_mem_NSUBEXP
    (hPIT : PIT ∈ NSUBEXP (encRatArithCircuit 1)) :
    (∃ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits ∧ L ∉ PPoly) ∨
      ¬ (permFamily ℚ).HasPolyBitSizeRatDivCircuits :=
  kabanets_impagliazzo_ratDiv_of_IntPIT_mem_NSUBEXP
    (polyTimeReducible_IntPIT_PIT.mem_NSUBEXP hPIT)

/-- Intermediate step, after [KabanetsImpagliazzo2004] and [AroraBarak07], and not the cited
theorem (`coRP ⊆ NSUBEXP` regime): `NEXP ⊄ P/poly ∨ ¬ (permFamily ℚ).HasPolyBitSizeRatDivCircuits`
(#16470, #891 remain open). -/
theorem kabanets_impagliazzo_ratDiv_of_coRP_subset_NSUBEXP
    (h : coRP encBits ⊆ NSUBEXP encBits) :
    (∃ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits ∧ L ∉ PPoly) ∨
      ¬ (permFamily ℚ).HasPolyBitSizeRatDivCircuits :=
  kabanets_impagliazzo_ratDiv_of_PIT_mem_NSUBEXP
    ((polyTimeReducible_image (encRatArithCircuit 1) PIT).mem_NSUBEXP (h image_PIT_mem_coRP))

/-- Intermediate step, after [KabanetsImpagliazzo2004] and [AroraBarak07], and not the cited
theorem (`IntPIT ∈ NP` regime): `NEXP ⊄ P/poly ∨ ¬ (permFamily ℚ).HasSubexpBitSizeRatDivCircuits`
(#16470, #891 remain open). -/
theorem kabanets_impagliazzo_ratDiv_of_IntPIT_mem_NP
    (hPIT : IntPIT ∈ NP (encIntArithCircuit 1)) :
    (∃ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits ∧ L ∉ PPoly) ∨
      ¬ (permFamily ℚ).HasSubexpBitSizeRatDivCircuits := by
  by_cases hperm : (permFamily ℚ).HasSubexpBitSizeRatDivCircuits
  · exact Or.inl (exists_NEXP_notMem_PPoly_of_bitGraph_mem_NSUBEXP
      (bitGraph_zeroOnePermanent_mem_NSUBEXP_of_hasSubexpRatDiv hPIT hperm)
      (compl_bitGraph_zeroOnePermanent_mem_NSUBEXP_of_hasSubexpRatDiv hPIT hperm))
  · exact Or.inr hperm

/-- Intermediate step, after [KabanetsImpagliazzo2004] and [AroraBarak07], and not the cited
theorem (`PIT ∈ NP` regime): `NEXP ⊄ P/poly ∨ ¬ (permFamily ℚ).HasSubexpBitSizeRatDivCircuits`
(#16470, #891 remain open). -/
theorem kabanets_impagliazzo_ratDiv_of_PIT_mem_NP
    (hPIT : PIT ∈ NP (encRatArithCircuit 1)) :
    (∃ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits ∧ L ∉ PPoly) ∨
      ¬ (permFamily ℚ).HasSubexpBitSizeRatDivCircuits :=
  kabanets_impagliazzo_ratDiv_of_IntPIT_mem_NP
    (PolyTimeReducible.mem_NP polyTimeReducible_IntPIT_PIT hPIT)

/-- Intermediate step, after [KabanetsImpagliazzo2004] and [AroraBarak07], and not the cited
theorem (`PITInP` regime): `NEXP ⊄ P/poly ∨ ¬ (permFamily ℚ).HasSubexpBitSizeRatDivCircuits`
(#16470, #891 remain open). -/
theorem kabanets_impagliazzo_ratDiv_of_PITInP (hPIT : PITInP) :
    (∃ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits ∧ L ∉ PPoly) ∨
      ¬ (permFamily ℚ).HasSubexpBitSizeRatDivCircuits :=
  kabanets_impagliazzo_ratDiv_of_PIT_mem_NP (P_subset_NP hPIT)

/-- Intermediate step, after [KabanetsImpagliazzo2004] and [AroraBarak07], and not the cited
theorem (`coRP ⊆ NP` regime): `NEXP ⊄ P/poly ∨ ¬ (permFamily ℚ).HasSubexpBitSizeRatDivCircuits`
(#16470, #891 remain open). -/
theorem kabanets_impagliazzo_ratDiv_of_coRP_subset_NP (h : coRP encBits ⊆ NP encBits) :
    (∃ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits ∧ L ∉ PPoly) ∨
      ¬ (permFamily ℚ).HasSubexpBitSizeRatDivCircuits :=
  kabanets_impagliazzo_ratDiv_of_PIT_mem_NP
    (PolyTimeReducible.mem_NP (polyTimeReducible_image (encRatArithCircuit 1) PIT)
      (h image_PIT_mem_coRP))

/-- Intermediate step, after [KabanetsImpagliazzo2004] and [AroraBarak07], and not the cited
theorem (`BPP = P` regime): `NEXP ⊄ P/poly ∨ ¬ (permFamily ℚ).HasSubexpBitSizeRatDivCircuits`
(#16470, #891 remain open). -/
theorem kabanets_impagliazzo_ratDiv_of_BPP_eq_P (h : BPP encBits = P encBits) :
    (∃ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits ∧ L ∉ PPoly) ∨
      ¬ (permFamily ℚ).HasSubexpBitSizeRatDivCircuits :=
  kabanets_impagliazzo_ratDiv_of_PITInP
    (PITInP_of_coRP_subset_P (coRP_subset_BPP.trans h.subset))

end Cslib.Circuits.Arithmetic
