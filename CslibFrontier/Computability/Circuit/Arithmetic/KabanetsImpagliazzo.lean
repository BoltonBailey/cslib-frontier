/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.Determinant
public import CslibFrontier.Computability.Circuit.Arithmetic.IntBitSize
public import CslibFrontier.Computability.Circuit.Arithmetic.IntPIT
public import CslibFrontier.Computability.Circuit.Arithmetic.PIT
public import CslibFrontier.Computability.Circuit.Boolean.PPoly
public import CslibFrontier.Computability.Complexity.Classes.BPP
public import CslibFrontier.Computability.Complexity.Classes.EXP
public import CslibFrontier.Computability.Complexity.Classes.InfinitelyOften
public import CslibFrontier.Computability.Complexity.Classes.NP
public import CslibFrontier.Computability.Complexity.Classes.Oracle.Counting
public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Complexity.Classes.RP
public import CslibFrontier.Computability.Complexity.Problems.Permanent.Basic
import CslibFrontier.Computability.Circuit.Arithmetic.Encoding.Check
import CslibFrontier.Computability.Circuit.Arithmetic.PIT.CoRP
import CslibFrontier.Computability.Circuit.Arithmetic.Permanent.Verification
import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin.PH
import CslibFrontier.Computability.Complexity.Classes.BPP.PermanentCollapse
import CslibFrontier.Computability.Complexity.Classes.EasyWitness.NEXPEqEXP
import CslibFrontier.Computability.Complexity.Classes.Hierarchy.Nondeterministic
import CslibFrontier.Computability.Complexity.Classes.Hierarchy.NondeterministicExponentialTime
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Complexity.Classes.Oracle.Lowness
import CslibFrontier.Computability.Complexity.Classes.Oracle.SubexpLowness
import CslibFrontier.Computability.Complexity.Classes.Time.Subexp
import CslibFrontier.Computability.Complexity.Reduction.BitHard
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary.Decode
import CslibFrontier.Tactic.PolyTime

/-!
# Restricted-model Kabanets–Impagliazzo lower bounds (division-free circuits)

This module formalizes a restricted-model version of the Kabanets–Impagliazzo theorem (#16469,
#16470, #891) relative to [KabanetsImpagliazzo2004] and the 2007-01-08 web draft [AroraBarak07]
(kept distinct from [AroraBarak09], whose 2009 edition locators were not checked offline). It
combines the complexity-theoretic
collapse engine with permanent circuit verification
(`CslibFrontier.Computability.Circuit.Arithmetic.Permanent.Verification`) and randomized
polynomial identity testing (`CslibFrontier.Computability.Circuit.Arithmetic.PIT.CoRP`):

1. Combining `NEXP ⊆ P/poly ⇒ NEXP = MA` (`Cslib.Complexity.NEXP_eq_MA_of_NEXP_subset_PPoly`),
   `MA ⊆ Σ₂ᵖ ⊆ PH` (`Cslib.Complexity.MA_subset_SigmaP_two`,
   `Cslib.Complexity.SigmaP_subset_PH`), and Toda + Valiant
   (`Cslib.Complexity.PH_subset_PWithOracle_bitGraph_zeroOnePermanent`) yields
   `NEXP ⊆ P^{bitGraph encBoolTable ZeroOnePermanent}` under `NEXP ⊆ P/poly`.
2. Combining this oracle collapse with `Cslib.Complexity.PWithOracle_subset_NP` and
   `Cslib.Complexity.not_NEXP_subset_NP` gives
   `Cslib.Circuits.Arithmetic.exists_NEXP_notMem_PPoly_of_bitGraph_mem_NP_inter_coNP`; combining it
   with `Cslib.Complexity.PWithOracle_subset_NSUBEXP` and `Cslib.Complexity.not_NEXP_subset_NSUBEXP`
   gives `Cslib.Circuits.Arithmetic.exists_NEXP_notMem_PPoly_of_bitGraph_mem_NSUBEXP`.
3. Plugging in the permanent verification theorems for `IntPIT` and rational `PIT` gives:
   * under `IntPIT ∈ NSUBEXP` (in particular `PIT ∈ NSUBEXP`), either `NEXP ⊄ P/poly` or
     `(permFamily ℤ)` has no integer arithmetic circuits of polynomial bit size
     (`kabanets_impagliazzo_of_IntPIT_mem_NSUBEXP`, `kabanets_impagliazzo_of_PIT_mem_NSUBEXP`);
   * under `IntPIT ∈ NP` or `IntPIT ∈ P` (in particular `PIT ∈ NP` or `PITInP`), either
     `NEXP ⊄ P/poly` or `(permFamily ℤ)` has no integer arithmetic circuits of subexponential
     bit size (`kabanets_impagliazzo_of_IntPIT_mem_NP`, `kabanets_impagliazzo_of_PIT_mem_NP`,
     `kabanets_impagliazzo_of_IntPIT_mem_P`, `kabanets_impagliazzo_of_PITInP`), and in particular
     none of polynomial bit size (`HasPolyBitSizeIntCircuits.subexp`, equivalently polynomial size
     with constants `{0, 1, -1}` via `hasPolyBitSizeIntCircuits_iff_signType`).
4. Pairing `PIT_mem_coRP` with a strict polynomial-time `PartialDecoder` for `encRatArithCircuit 1`
   places the bit-string image `encRatArithCircuit 1 '' PIT` in `coRP encBits`
   (`image_PIT_mem_coRP`). Pulling class containment back along `encRatArithCircuit 1` yields:
   * `coRP encBits ⊆ P encBits` implies `PITInP` (`PITInP_of_coRP_subset_P`);
   * `coRP encBits ⊆ NSUBEXP encBits` implies `NEXP ⊄ P/poly` or
     `¬ (permFamily ℤ).HasPolyBitSizeIntCircuits` (`kabanets_impagliazzo_of_coRP_subset_NSUBEXP`);
   * `coRP encBits ⊆ NP encBits`—and in particular `BPP encBits = P encBits`—implies
     `NEXP ⊄ P/poly` or `¬ (permFamily ℤ).HasSubexpBitSizeIntCircuits`
     (`kabanets_impagliazzo_of_coRP_subset_NP`, `kabanets_impagliazzo_of_BPP_eq_P`).

## Restricted-model scope

Formal `PIT` (`encRatArithCircuit 1`) and `IntPIT` (`encIntArithCircuit 1`) cover single-output
division-free rational and integer arithmetic circuits with binary constant encodings, and
`HasPolyBitSizeIntCircuits` / `HasSubexpBitSizeIntCircuits` charge encoded constant bit lengths
(`hasPolyBitSizeIntCircuits_iff_signType` bridges `HasPolyBitSizeIntCircuits` to `{0, 1, -1}`
constants and polynomial input count). This module routes permanent verification through bit
access to the 0/1 permanent (`bitGraph encBoolTable ZeroOnePermanent`); the companion module
`CslibFrontier.Computability.Circuit.Arithmetic.Permanent.IntVerification` handles the
length-delimited signed integer-matrix permanent bit graph
(`bitGraph encIntTable (fun A => delimCode encIntBin (IntPermanent A))`, plus
`EncTuringReducible`) by reduction to `ZeroOnePermanent`. Consequently, neither this module nor
`IntVerification` separates unrestricted `VP ℤ` or circuits with division
(AlgP/poly in [AroraBarak07], Theorems 16.21/16.23, Remark 16.22, and Lemma 16.25; rational
circuits with division in [KabanetsImpagliazzo2004]). Circuit-free word-returning
`PWithFunctionOracle` / `NPWithFunctionOracle` equivalences (`intPermanentOracle` and
`zeroOnePermanentOracle`) live in
`CslibFrontier.Computability.Complexity.Problems.Permanent.FunctionOracle`,
`CslibFrontier.Computability.Circuit.Arithmetic.KabanetsImpagliazzo.FunctionOracle` bridges
`PWithFunctionOracle intPermanentOracle` (and `zeroOnePermanentOracle` via
`Problems.Permanent.FunctionOracle`) to `NP ∩ coNP` for encoded bit-size division-free `ℤ` and
`ℚ`-division circuits (`IntPIT`) as well as division-free unrestricted-constant `VP ℤ` (`ModPIT`,
via `CslibFrontier.Computability.Circuit.Arithmetic.KabanetsImpagliazzo.Unrestricted`), while
`KabanetsImpagliazzo.Unrestricted` provides unregistered restricted-model intermediate steps (via
`bitGraph encBoolTable ZeroOnePermanent`) for division-free unrestricted-constant `VP ℤ` and
`PolynomialFamily.HasSubexpSizeCircuits` from large-prime `ModPIT`, `coRP ⊆ NSUBEXP`,
`coRP ⊆ NP`, and `BPP = P` (no separate `coRP`/`BPP` word-returning oracle wrappers are packaged;
registering the `ModPIT`/`VP ℤ` steps and removing or demoting this module's three weaker
bounded-bit-size `coRP`/`BPP` corollaries remain deferred under #16470 until the source-checked
registry update). Unrestricted `VP ℤ` from `IntPIT`/`PIT` alone, unrestricted delimited
`bitGraph` `IntPermanent`, and unrestricted-constant division circuits (`VPDiv ℚ` / `AlgP/poly`,
plus word-returning permanent oracles over them; encoded-bit-size rational division lives in
`CslibFrontier.Computability.Circuit.Arithmetic.KabanetsImpagliazzo.Division`) remain open.

This module does not import any `Circuit/Arithmetic/Separation/*` module.

## Main results

* `Cslib.Circuits.Arithmetic.exists_NEXP_notMem_PPoly_of_bitGraph_mem_NP_inter_coNP`:
  collapse step from `bitGraph ZeroOnePermanent ∈ NP ∩ coNP` to `NEXP \ P/poly ≠ ∅`.
* `Cslib.Circuits.Arithmetic.exists_NEXP_notMem_PPoly_of_bitGraph_mem_NSUBEXP`:
  collapse step from `bitGraph ZeroOnePermanent ∈ NSUBEXP ∩ coNSUBEXP` to `NEXP \ P/poly ≠ ∅`.
* `Cslib.Circuits.Arithmetic.kabanets_impagliazzo_of_IntPIT_mem_NSUBEXP` and
  `Cslib.Circuits.Arithmetic.kabanets_impagliazzo_of_PIT_mem_NSUBEXP`: `IntPIT ∈ NSUBEXP` (resp.
  `PIT ∈ NSUBEXP`) implies `NEXP ⊄ P/poly` or `¬ (permFamily ℤ).HasPolyBitSizeIntCircuits`.
* `Cslib.Circuits.Arithmetic.kabanets_impagliazzo_of_IntPIT_mem_NP`,
  `Cslib.Circuits.Arithmetic.kabanets_impagliazzo_of_PIT_mem_NP`,
  `Cslib.Circuits.Arithmetic.kabanets_impagliazzo_of_IntPIT_mem_P`, and
  `Cslib.Circuits.Arithmetic.kabanets_impagliazzo_of_PITInP`: `IntPIT ∈ NP`, `PIT ∈ NP`,
  `IntPIT ∈ P`, or `PITInP` implies `NEXP ⊄ P/poly` or
  `¬ (permFamily ℤ).HasSubexpBitSizeIntCircuits`.
* `Cslib.Circuits.Arithmetic.image_PIT_mem_coRP`: `encRatArithCircuit 1 '' PIT ∈ coRP encBits`.
* `Cslib.Circuits.Arithmetic.PITInP_of_coRP_subset_P`: `coRP encBits ⊆ P encBits` implies
  `PITInP`.
* `Cslib.Circuits.Arithmetic.kabanets_impagliazzo_of_coRP_subset_NSUBEXP`:
  `coRP encBits ⊆ NSUBEXP encBits` implies `NEXP ⊄ P/poly` or
  `¬ (permFamily ℤ).HasPolyBitSizeIntCircuits`.
* `Cslib.Circuits.Arithmetic.kabanets_impagliazzo_of_coRP_subset_NP` and
  `Cslib.Circuits.Arithmetic.kabanets_impagliazzo_of_BPP_eq_P`: `coRP encBits ⊆ NP encBits` (in
  particular `BPP encBits = P encBits`) implies `NEXP ⊄ P/poly` or
  `¬ (permFamily ℤ).HasSubexpBitSizeIntCircuits`.

## References

* [V. Kabanets, R. Impagliazzo, *Derandomizing polynomial identity tests means proving circuit
  lower bounds*][KabanetsImpagliazzo2004] (rational circuits with division; primary PDF not checked
  here)
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*, draft of
  2007-01-08][AroraBarak07] (AlgP/poly with division and word-returning integer permanent oracle)
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09] (2009 textbook
  edition; edition-specific locators not checked offline)
-/

public section

namespace Cslib.Circuits.Arithmetic

open Cslib.Complexity Cslib.Circuits.Boolean _root_.Turing.MultiTapeTM

/-- Under `NEXP ⊆ P/poly`, every language in `NEXP` is polynomial-time Turing reducible to the
bit graph of the 0/1 permanent, combining `NEXP ⊆ P/poly ⇒ NEXP = MA`, `MA ⊆ Σ₂ᵖ ⊆ PH`, and
Toda + Valiant (`PH ⊆ P^{bitGraph ZeroOnePermanent}`). -/
private theorem NEXP_subset_PWithOracle_bitGraph_of_NEXP_subset_PPoly
    (hN : ∀ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits → L ∈ PPoly) :
    NEXP encBits ⊆ PWithOracle (bitGraph encBoolTable ZeroOnePermanent) encBits := by
  rw [NEXP_eq_MA_of_NEXP_subset_PPoly hN encBits]
  exact (MA_subset_SigmaP_two.trans (SigmaP_subset_PH 2)).trans
    PH_subset_PWithOracle_bitGraph_zeroOnePermanent

/-- **Complexity-theoretic collapse step (`NP ∩ coNP` case)**: if the bit graph of the 0/1
permanent lies in `NP ∩ coNP`, then `NEXP ⊄ P/poly`. -/
theorem exists_NEXP_notMem_PPoly_of_bitGraph_mem_NP_inter_coNP
    (hperm : bitGraph encBoolTable ZeroOnePermanent ∈ NP encBits ∩ coNP encBits) :
    ∃ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits ∧ L ∉ PPoly := by
  by_contra h
  push Not at h
  have hsub : NEXP encBits ⊆ NP encBits :=
    (NEXP_subset_PWithOracle_bitGraph_of_NEXP_subset_PPoly h).trans
      (PWithOracle_subset_NP hperm.1 hperm.2)
  exact not_NEXP_subset_NP hsub

/-- **Complexity-theoretic collapse step (`NSUBEXP ∩ coNSUBEXP` case)**: if both the bit graph of
the 0/1 permanent and its complement lie in `NSUBEXP`, then `NEXP ⊄ P/poly`. Combined with permanent
verification below to prove the full Kabanets–Impagliazzo theorems. -/
theorem exists_NEXP_notMem_PPoly_of_bitGraph_mem_NSUBEXP
    (hperm : bitGraph encBoolTable ZeroOnePermanent ∈ NSUBEXP encBits)
    (hperm_c : (bitGraph encBoolTable ZeroOnePermanent)ᶜ ∈ NSUBEXP encBits) :
    ∃ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits ∧ L ∉ PPoly := by
  by_contra h
  push Not at h
  have hsub : NEXP encBits ⊆ NSUBEXP encBits :=
    (NEXP_subset_PWithOracle_bitGraph_of_NEXP_subset_PPoly h).trans
      (PWithOracle_subset_NSUBEXP hperm hperm_c)
  exact not_NEXP_subset_NSUBEXP hsub

/-- **Restricted-model Kabanets–Impagliazzo theorem (`IntPIT ∈ NSUBEXP` regime)**
([KabanetsImpagliazzo2004], [AroraBarak07]; kept distinct from unchecked [AroraBarak09]): if
division-free integer polynomial identity testing lies in `NSUBEXP`, then either `NEXP` is not
contained in `P/poly` or `(permFamily ℤ)` has no division-free integer arithmetic circuits of
polynomial bit size (equivalently, polynomial-size circuits over `arithSignature SignType`; this
module's collapse uses `bitGraph ZeroOnePermanent` while division-capable AlgP/poly and
unrestricted `VP ℤ` from `IntPIT` alone remain open (see `KabanetsImpagliazzo.FunctionOracle` for
the `PWithFunctionOracle intPermanentOracle ⊆ NP ∩ coNP` bridges under `IntPIT` and `ModPIT`, and
`KabanetsImpagliazzo.Unrestricted` for the large-prime `ModPIT` steps)). -/
theorem kabanets_impagliazzo_of_IntPIT_mem_NSUBEXP
    (hPIT : IntPIT ∈ NSUBEXP (encIntArithCircuit 1)) :
    (∃ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits ∧ L ∉ PPoly) ∨
      ¬ (permFamily ℤ).HasPolyBitSizeIntCircuits := by
  by_cases hperm : (permFamily ℤ).HasPolyBitSizeIntCircuits
  · exact Or.inl (exists_NEXP_notMem_PPoly_of_bitGraph_mem_NSUBEXP
      (bitGraph_zeroOnePermanent_mem_NSUBEXP_of_IntPIT_mem_NSUBEXP hPIT hperm)
      (compl_bitGraph_zeroOnePermanent_mem_NSUBEXP_of_IntPIT_mem_NSUBEXP hPIT hperm))
  · exact Or.inr hperm

/-- **Restricted-model Kabanets–Impagliazzo theorem (`PIT ∈ NSUBEXP` regime)**
([KabanetsImpagliazzo2004], [AroraBarak07]; kept distinct from unchecked [AroraBarak09]): if
division-free rational polynomial identity testing lies in `NSUBEXP`, then either `NEXP` is not
contained in `P/poly` or `(permFamily ℤ)` has no division-free integer arithmetic circuits of
polynomial bit size (unrestricted `VP ℤ` from `PIT` alone and AlgP/poly with division remain
open; see `KabanetsImpagliazzo.Unrestricted` for the large-prime `ModPIT` step). -/
theorem kabanets_impagliazzo_of_PIT_mem_NSUBEXP
    (hPIT : PIT ∈ NSUBEXP (encRatArithCircuit 1)) :
    (∃ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits ∧ L ∉ PPoly) ∨
      ¬ (permFamily ℤ).HasPolyBitSizeIntCircuits :=
  kabanets_impagliazzo_of_IntPIT_mem_NSUBEXP (polyTimeReducible_IntPIT_PIT.mem_NSUBEXP hPIT)

/-- **Restricted-model Kabanets–Impagliazzo theorem (`IntPIT ∈ NP` regime)**
([KabanetsImpagliazzo2004], [AroraBarak07]; kept distinct from unchecked [AroraBarak09]): if
division-free integer polynomial identity testing lies in `NP`, then either `NEXP` is not
contained in `P/poly` or `(permFamily ℤ)` has no division-free integer arithmetic circuits of
subexponential bit size (division-capable AlgP/poly and unrestricted `VP ℤ` from `IntPIT` alone
remain open; see `KabanetsImpagliazzo.Unrestricted` for the large-prime `ModPIT` step). -/
theorem kabanets_impagliazzo_of_IntPIT_mem_NP
    (hPIT : IntPIT ∈ NP (encIntArithCircuit 1)) :
    (∃ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits ∧ L ∉ PPoly) ∨
      ¬ (permFamily ℤ).HasSubexpBitSizeIntCircuits := by
  by_cases hperm : (permFamily ℤ).HasSubexpBitSizeIntCircuits
  · exact Or.inl (exists_NEXP_notMem_PPoly_of_bitGraph_mem_NSUBEXP
      (bitGraph_zeroOnePermanent_mem_NSUBEXP_of_hasSubexpBitSizeIntCircuits hPIT hperm)
      (compl_bitGraph_zeroOnePermanent_mem_NSUBEXP_of_hasSubexpBitSizeIntCircuits hPIT hperm))
  · exact Or.inr hperm

/-- **Restricted-model Kabanets–Impagliazzo theorem (`PIT ∈ NP` regime)**
([KabanetsImpagliazzo2004], [AroraBarak07]; kept distinct from unchecked [AroraBarak09]): if
division-free rational polynomial identity testing lies in `NP`, then either `NEXP` is not
contained in `P/poly` or `(permFamily ℤ)` has no division-free integer arithmetic circuits of
subexponential bit size (division-capable AlgP/poly and unrestricted `VP ℤ` from `PIT` alone remain
open; see `KabanetsImpagliazzo.Unrestricted` for the large-prime `ModPIT` step). -/
theorem kabanets_impagliazzo_of_PIT_mem_NP
    (hPIT : PIT ∈ NP (encRatArithCircuit 1)) :
    (∃ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits ∧ L ∉ PPoly) ∨
      ¬ (permFamily ℤ).HasSubexpBitSizeIntCircuits :=
  kabanets_impagliazzo_of_IntPIT_mem_NP (polyTimeReducible_IntPIT_PIT.mem_NP hPIT)

/-- **Restricted-model Kabanets–Impagliazzo theorem (`IntPIT ∈ P` regime)**
([KabanetsImpagliazzo2004], [AroraBarak07]; kept distinct from unchecked [AroraBarak09]): if
deterministic polynomial time decides division-free integer polynomial identity testing, then either
`NEXP` is not contained in `P/poly` or `(permFamily ℤ)` has no division-free integer arithmetic
circuits of subexponential bit size (division-capable AlgP/poly and unrestricted `VP ℤ` from
`IntPIT` alone remain open; see `KabanetsImpagliazzo.Unrestricted` for the large-prime `ModPIT`
step). -/
theorem kabanets_impagliazzo_of_IntPIT_mem_P
    (hPIT : IntPIT ∈ P (encIntArithCircuit 1)) :
    (∃ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits ∧ L ∉ PPoly) ∨
      ¬ (permFamily ℤ).HasSubexpBitSizeIntCircuits :=
  kabanets_impagliazzo_of_IntPIT_mem_NP (P_subset_NP hPIT)

/-- **Restricted-model Kabanets–Impagliazzo theorem (`PITInP` regime)**
([KabanetsImpagliazzo2004], [AroraBarak07]; kept distinct from unchecked [AroraBarak09]): if
division-free rational polynomial identity testing lies in `P`, then either `NEXP` is not
contained in `P/poly` or `(permFamily ℤ)` has no division-free integer arithmetic circuits of
subexponential bit size (AlgP/poly with division and unrestricted `VP ℤ` from `PIT` alone remain
open; see `KabanetsImpagliazzo.Unrestricted` for the large-prime `ModPIT` step). -/
theorem kabanets_impagliazzo_of_PITInP (hPIT : PITInP) :
    (∃ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits ∧ L ∉ PPoly) ∨
      ¬ (permFamily ℤ).HasSubexpBitSizeIntCircuits :=
  kabanets_impagliazzo_of_PIT_mem_NP (P_subset_NP hPIT)

/-! ### Bit-string encoding transfer and `BPP = P` lower-bound corollaries -/

/-- Strict polynomial-time partial decoder for canonical rational encodings (`encRat`). -/
private def partialDecoderRat : PartialDecoder encRat :=
  let raw := PartialDecoder.pair (.ofDecoder Decoder.intBin) (.ofDecoder Decoder.nat)
  PartialDecoder.checked
    (fun w => (raw.decode w).map fun p => Rat.divInt p.1 (p.2 : ℤ))
    (fun q => by
      have hraw : raw.decode (encRat q) = some (q.num, q.den) := raw.decode_enc (q.num, q.den)
      rw [hraw, Option.map_some, Rat.num_divInt_den])
    (raw.computable.optionMapWithInput
      (ComputableInPolyTime.rat_divInt' (by polytime) (by polytime)))

/-- Strict polynomial-time partial decoder for tagged rational arithmetic operations. -/
private def partialDecoderRatArithOp : PartialDecoder (ArithOp.encoding encRat) where
  decode word :=
    ((PartialDecoder.sum (.ofDecoder Decoder.bool) partialDecoderRat).decode word).map
      ArithOp.equivSum.symm
  decode_eq_some_iff word op := by
    rw [Option.map_eq_some_iff]
    constructor
    · rintro ⟨tag, htag, rfl⟩
      simpa [ArithOp.encoding] using (PartialDecoder.decode_eq_some_iff _ _ _).mp htag
    · intro h
      exact ⟨ArithOp.equivSum op, (PartialDecoder.decode_eq_some_iff _ _ _).mpr h, by simp⟩
  computable :=
    (PartialDecoder.sum (.ofDecoder Decoder.bool) partialDecoderRat).computable.of_enc_eq
      fun word => by
        cases (PartialDecoder.sum (.ofDecoder Decoder.bool) partialDecoderRat).decode word <;>
          simp [ArithOp.encoding]

/-- Strict partial decoder for `(n, code)` pairs of raw rational arithmetic circuits. -/
private def rawRatArithCodeDecoder :
    PartialDecoder (encProd encUnary (Circuit.encCode (ArithOp.encoding encRat))) :=
  PartialDecoder.pair (.ofDecoder Decoder.unary)
    (Circuit.partialDecoderCode partialDecoderRatArithOp)

/-- Candidate strict decoder for `encRatArithCircuit 1`. -/
private def decodeRatArithCircuit (w : List Bool) :
    Option (Σ n, Circuit (arithSignature ℚ) n 1) :=
  (rawRatArithCodeDecoder.decode w).bind fun p =>
    (Circuit.ofCode (σ := arithSignature ℚ) p.1 1 p.2).map fun c => ⟨p.1, c⟩

private theorem decodeRatArithCircuit_eq_some_iff (w : List Bool)
    (p : Σ n, Circuit (arithSignature ℚ) n 1) :
    decodeRatArithCircuit w = some p ↔ encRatArithCircuit 1 p = w := by
  rcases p with ⟨n, c⟩
  constructor
  · intro h
    rw [decodeRatArithCircuit, Option.bind_eq_some_iff] at h
    obtain ⟨⟨n', code⟩, hraw, hof⟩ := h
    rw [Option.map_eq_some_iff] at hof
    obtain ⟨c', hc', heq⟩ := hof
    cases heq
    have hcode : c'.code = code := Circuit.code_of_ofCode_eq_some hc'
    simpa [Circuit.encCircuit_apply, hcode] using
      (rawRatArithCodeDecoder.decode_eq_some_iff w (n', code)).mp hraw
  · intro h
    have hraw : rawRatArithCodeDecoder.decode w = some (n, c.code) :=
      (rawRatArithCodeDecoder.decode_eq_some_iff w (n, c.code)).mpr
        (by simpa [Circuit.encCircuit_apply] using h)
    simp [decodeRatArithCircuit, hraw, Circuit.ofCode_code]

private theorem computableInPolyTime_decodeRatArithCircuit :
    ComputableInPolyTime decodeRatArithCircuit encBits
      (encSilentOption (encRatArithCircuit 1)) := by
  have hcheck : ComputableInPolyTime
      (fun x : List Bool × (ℕ × (List (ArithOp ℚ × List ℕ) × List ℕ)) =>
        decide ((Circuit.ofCode (σ := arithSignature ℚ) x.2.1 1 x.2.2).isSome = true))
      (encProd encBits (encProd encUnary (Circuit.encCode (ArithOp.encoding encRat))))
      encBool :=
    (Arithmetic.computableInPolyTime_isSome_ofCode (F := ℚ) (eF := encRat)
      (n := fun x : List Bool × (ℕ × (List (ArithOp ℚ × List ℕ) × List ℕ)) => x.2.1)
      (m := fun _ => 1)
      (code := fun x => x.2.2)
      (by polytime) (by polytime) (by polytime)).of_enc_eq fun _ => by simp
  have hfilt : ComputableInPolyTime
      (fun w => (rawRatArithCodeDecoder.decode w).elim none fun p =>
        if (Circuit.ofCode (σ := arithSignature ℚ) p.1 1 p.2).isSome = true then some p
        else none)
      encBits
      (encSilentOption (encProd encUnary (Circuit.encCode (ArithOp.encoding encRat)))) :=
    rawRatArithCodeDecoder.computable.optionElimWithInput (by polytime)
      (ComputableInPolyTime.ite_decide hcheck (by polytime) (by polytime))
  exact hfilt.of_enc_eq fun w => by
    cases hraw : rawRatArithCodeDecoder.decode w with
    | none => simp [decodeRatArithCircuit, hraw]
    | some p =>
      cases hof : Circuit.ofCode (σ := arithSignature ℚ) p.1 1 p.2 with
      | none => simp [decodeRatArithCircuit, hraw, hof]
      | some c =>
        have hcode : c.code = p.2 := Circuit.code_of_ofCode_eq_some hof
        simp [decodeRatArithCircuit, hraw, hof, encSilentOption_some, Circuit.encCircuit_apply,
          hcode]

/-- Strict polynomial-time partial decoder for encoded single-output rational arithmetic circuits
(`encRatArithCircuit 1`), combining raw code decoding with `Circuit.ofCode` well-formedness. -/
private def partialDecoderRatArithCircuit : PartialDecoder (encRatArithCircuit 1) where
  decode := decodeRatArithCircuit
  decode_eq_some_iff := decodeRatArithCircuit_eq_some_iff
  computable := computableInPolyTime_decodeRatArithCircuit

/-- Pushing a `coRP` problem forward to raw bit strings via a strict partial decoder: words outside
the encoding image are accepted immediately as witnesses of the complement. -/
private theorem mem_coRP_image_of_partialDecoder {α : Type} {enc : α ↪ List Bool}
    (D : PartialDecoder enc) {A : Set α} (hA : A ∈ coRP enc) :
    enc '' A ∈ coRP encBits := by
  obtain ⟨p, V, hV, hspec⟩ := mem_RP.mp hA
  let W : List Bool × List Bool → Bool := fun x =>
    (D.decode x.1).elim true fun a => V (a, x.2)
  have hW : ComputableInPolyTime W (encProd encBits encBits) encBool := by
    have _ := D.computable
    have _ := hV
    polytime [W]
  refine mem_RP.mpr ⟨p, W, hW, fun w => ⟨fun hw => ?_, fun hw r => ?_⟩⟩
  · cases hdec : D.decode w with
    | none =>
      have hacc : acceptCount W w (p.eval w.length) = 2 ^ p.eval w.length := by
        simp [acceptCount, W, hdec]
      rw [encBits_apply, hacc]
      omega
    | some a =>
      have haw : enc a = w := (D.decode_eq_some_iff w a).mp hdec
      have ha : a ∈ Aᶜ := fun haA => hw ⟨a, haA, haw⟩
      have hacc : acceptCount W w (p.eval w.length) = acceptCount V a (p.eval (enc a).length) := by
        subst haw
        simp [acceptCount, W, hdec]
      rw [encBits_apply, hacc, ← haw]
      exact (hspec a).1 ha
  · obtain ⟨a, haA, rfl⟩ : w ∈ enc '' A := by simpa using hw
    have ha : a ∉ Aᶜ := by simpa using haA
    simpa [W, D.decode_enc] using (hspec a).2 ha r

/-- **Encoded division-free rational PIT as a raw bit-string language lies in `coRP encBits`**
([KabanetsImpagliazzo2004], [AroraBarak07]), via `PIT_mem_coRP` and a strict polynomial-time partial
decoder for `encRatArithCircuit 1`. -/
theorem image_PIT_mem_coRP : encRatArithCircuit 1 '' PIT ∈ coRP encBits :=
  mem_coRP_image_of_partialDecoder partialDecoderRatArithCircuit PIT_mem_coRP

/-- **Derandomizing `coRP` on bit strings places division-free `PIT` in `P`**
([KabanetsImpagliazzo2004], [AroraBarak07]): if `coRP encBits ⊆ P encBits` (in particular if
`BPP encBits = P encBits`), then single-output division-free rational polynomial identity testing
lies in `P`. -/
theorem PITInP_of_coRP_subset_P (h : coRP encBits ⊆ P encBits) : PITInP :=
  (polyTimeReducible_image (encRatArithCircuit 1) PIT).mem_P (h image_PIT_mem_coRP)

/-- **Restricted-model Kabanets–Impagliazzo theorem (`coRP ⊆ NSUBEXP` regime)**
([KabanetsImpagliazzo2004], [AroraBarak07]): if `coRP` on raw bit strings is contained in
`NSUBEXP`, then either `NEXP` is not contained in `P/poly` or `(permFamily ℤ)` has no
division-free integer arithmetic circuits of polynomial bit size. A stronger unregistered
division-free unrestricted-constant step (`kabanets_impagliazzo_VP_of_coRP_subset_NSUBEXP`) lives in
`KabanetsImpagliazzo.Unrestricted`; removing or demoting this weaker corollary is deferred under
#16470 until the source-checked registry update, and AlgP/poly with division remains open. -/
theorem kabanets_impagliazzo_of_coRP_subset_NSUBEXP (h : coRP encBits ⊆ NSUBEXP encBits) :
    (∃ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits ∧ L ∉ PPoly) ∨
      ¬ (permFamily ℤ).HasPolyBitSizeIntCircuits :=
  kabanets_impagliazzo_of_PIT_mem_NSUBEXP
    ((polyTimeReducible_image (encRatArithCircuit 1) PIT).mem_NSUBEXP (h image_PIT_mem_coRP))

/-- **Restricted-model Kabanets–Impagliazzo theorem (`coRP ⊆ NP` regime)**
([KabanetsImpagliazzo2004], [AroraBarak07]): if `coRP` on raw bit strings is contained in `NP`,
then either `NEXP` is not contained in `P/poly` or `(permFamily ℤ)` has no division-free integer
arithmetic circuits of subexponential bit size. A stronger unregistered division-free
unrestricted-constant step (`kabanets_impagliazzo_subexp_of_coRP_subset_NP`) lives in
`KabanetsImpagliazzo.Unrestricted`; removing or demoting this weaker corollary is deferred under
#16470 until the source-checked registry update, and AlgP/poly with division remains open. -/
theorem kabanets_impagliazzo_of_coRP_subset_NP (h : coRP encBits ⊆ NP encBits) :
    (∃ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits ∧ L ∉ PPoly) ∨
      ¬ (permFamily ℤ).HasSubexpBitSizeIntCircuits :=
  kabanets_impagliazzo_of_PIT_mem_NP
    ((polyTimeReducible_image (encRatArithCircuit 1) PIT).mem_NP (h image_PIT_mem_coRP))

/-- **Restricted-model Kabanets–Impagliazzo theorem (`BPP = P` corollary)**
([KabanetsImpagliazzo2004], [AroraBarak07]; kept distinct from unchecked [AroraBarak09]): if
`BPP = P` on raw bit strings, then either `NEXP` is not contained in `P/poly` or `(permFamily ℤ)`
has no division-free integer arithmetic circuits of subexponential bit size (and in particular none
of polynomial bit size). This module's collapse uses `bitGraph ZeroOnePermanent`. A stronger
unregistered division-free unrestricted-constant step (`kabanets_impagliazzo_subexp_of_BPP_eq_P`,
with `VP ℤ` corollary `kabanets_impagliazzo_VP_of_BPP_eq_P`) lives in
`KabanetsImpagliazzo.Unrestricted`; removing or demoting this weaker corollary is deferred under
#16470 until the source-checked registry update. Division-capable AlgP/poly, unrestricted `VP ℤ`
from `IntPIT`/`PIT` alone, and unrestricted-constant division word-oracle bridges remain open (the
`PWithFunctionOracle intPermanentOracle ⊆ NP ∩ coNP` bridges under `IntPIT` and large-prime
`ModPIT` live in `KabanetsImpagliazzo.FunctionOracle`). -/
theorem kabanets_impagliazzo_of_BPP_eq_P (h : BPP encBits = P encBits) :
    (∃ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits ∧ L ∉ PPoly) ∨
      ¬ (permFamily ℤ).HasSubexpBitSizeIntCircuits :=
  kabanets_impagliazzo_of_PITInP
    (PITInP_of_coRP_subset_P (coRP_subset_BPP.trans h.subset))

end Cslib.Circuits.Arithmetic
