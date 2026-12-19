/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.Determinant
public import CslibFrontier.Computability.Circuit.Arithmetic.IntBitSize
public import CslibFrontier.Computability.Circuit.Arithmetic.IntPIT
public import CslibFrontier.Computability.Circuit.Arithmetic.KabanetsImpagliazzo.Division.BitSize
public import CslibFrontier.Computability.Circuit.Arithmetic.PIT.ModPIT
public import CslibFrontier.Computability.Complexity.Classes.NP
public import CslibFrontier.Computability.Complexity.Classes.Oracle.FunctionOracle
public import CslibFrontier.Computability.Complexity.Problems.Permanent.FunctionOracle
import CslibFrontier.Computability.Circuit.Arithmetic.KabanetsImpagliazzo.Division.Verification
import CslibFrontier.Computability.Circuit.Arithmetic.KabanetsImpagliazzo.Unrestricted
import CslibFrontier.Computability.Circuit.Arithmetic.Permanent.Verification

/-!
# Restricted-model permanent verification for word-returning `P^intPermanentOracle`

Intermediate steps, a step of [KabanetsImpagliazzo2004] and [AroraBarak07] Lemma 16.25, and not
the cited results themselves: this module transfers the bit-graph oracle verification bounds for the
0/1 permanent (`CslibFrontier.Computability.Circuit.Arithmetic.Permanent.Verification`,
`CslibFrontier.Computability.Circuit.Arithmetic.KabanetsImpagliazzo.Division`, and
`CslibFrontier.Computability.Circuit.Arithmetic.KabanetsImpagliazzo.Unrestricted`) across
`Cslib.Complexity.PWithFunctionOracle_intPermanentOracle_eq` to the word-returning function-oracle
class `Cslib.Complexity.PWithFunctionOracle`.

The bounds cover the restricted encoded-bit-size division-free integer and rational
division-valid circuit models under `IntPIT` (`HasPolyBitSizeIntCircuits` and
`HasPolyBitSizeRatDivCircuits`) as well as division-free integer circuits with unrestricted
integer constants under large-prime `ModPIT` (`permFamily ℤ ∈ VP ℤ`). Unrestricted `VP ℤ` from
`IntPIT`/`PIT` alone, unrestricted delimited `bitGraph` `IntPermanent`, `AlgP/poly`, and
unrestricted `VPDiv ℚ` stay open under #16470 and #891.

## Main results

* `Cslib.Circuits.Arithmetic.PWithFunctionOracle_intPermanentOracle_subset_NP_inter_coNP`: under
  `IntPIT ∈ NP` and polynomial bit-size division-free integer permanent circuits,
  `PWithFunctionOracle intPermanentOracle enc ⊆ NP enc ∩ coNP enc`.
* `Cslib.Circuits.Arithmetic.PWithFunctionOracle_intPermanentOracle_subset_NP_inter_coNP_of_ratDiv`:
  under `IntPIT ∈ NP` and polynomial encoded-bit-size rational permanent circuits with division,
  `PWithFunctionOracle intPermanentOracle enc ⊆ NP enc ∩ coNP enc`.
* `Cslib.Circuits.Arithmetic.PWithFunctionOracle_intPermanentOracle_subset_NP_inter_coNP_of_ModPIT`:
  under large-prime `ModPIT ∈ NP` and `permFamily ℤ ∈ VP ℤ`,
  `PWithFunctionOracle intPermanentOracle enc ⊆ NP enc ∩ coNP enc`.

## References

* [V. Kabanets, R. Impagliazzo, *Derandomizing polynomial identity tests means proving circuit
  lower bounds*][KabanetsImpagliazzo2004]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*, draft of
  2007-01-08][AroraBarak07], Lemma 16.25
-/

public section

namespace Cslib.Circuits.Arithmetic

open Cslib.Complexity _root_.Turing.MultiTapeTM

/-- Intermediate step, a step of [KabanetsImpagliazzo2004] and [AroraBarak07] Lemma 16.25, and not
the cited result itself: under `IntPIT ∈ NP` and polynomial bit-size division-free integer
permanent circuits, `PWithFunctionOracle intPermanentOracle enc ⊆ NP enc ∩ coNP enc`. -/
theorem PWithFunctionOracle_intPermanentOracle_subset_NP_inter_coNP
    (hPIT : IntPIT ∈ NP (encIntArithCircuit 1))
    (hperm : (permFamily ℤ).HasPolyBitSizeIntCircuits) {α : Type} (enc : α ↪ List Bool) :
    PWithFunctionOracle intPermanentOracle enc ⊆ NP enc ∩ coNP enc :=
  (PWithFunctionOracle_intPermanentOracle_eq enc).subset.trans
    (PWithOracle_bitGraph_zeroOnePermanent_subset hPIT hperm enc)

/-- Intermediate step, a step of [KabanetsImpagliazzo2004] and [AroraBarak07] Lemma 16.25, and not
the cited result itself: under `IntPIT ∈ NP` and polynomial encoded-bit-size rational circuits with
division, `PWithFunctionOracle intPermanentOracle enc ⊆ NP enc ∩ coNP enc`. -/
theorem PWithFunctionOracle_intPermanentOracle_subset_NP_inter_coNP_of_ratDiv
    (hPIT : IntPIT ∈ NP (encIntArithCircuit 1))
    (hperm : (permFamily ℚ).HasPolyBitSizeRatDivCircuits) {α : Type} (enc : α ↪ List Bool) :
    PWithFunctionOracle intPermanentOracle enc ⊆ NP enc ∩ coNP enc :=
  (PWithFunctionOracle_intPermanentOracle_eq enc).subset.trans
    (PWithOracle_bitGraph_zeroOnePermanent_subset_of_ratDiv hPIT hperm enc)

/-- Restricted-model intermediate step, a step of [KabanetsImpagliazzo2004] and [AroraBarak07]
Lemma 16.25, and not the cited result itself (#16470 and #891 remain open): if large-prime
`ModPIT ∈ NP encModPIT` (not `IntPIT`) and `permFamily ℤ ∈ VP ℤ` (division-free `ℤ`-circuits with
unrestricted integer constants), then
`PWithFunctionOracle intPermanentOracle enc ⊆ NP enc ∩ coNP enc` for every instance encoding (and
the same holds for `zeroOnePermanentOracle` via `PWithFunctionOracle_zeroOnePermanentOracle_eq`). -/
theorem PWithFunctionOracle_intPermanentOracle_subset_NP_inter_coNP_of_ModPIT
    (hPIT : ModPIT ∈ NP encModPIT) (hperm : permFamily ℤ ∈ VP ℤ) {α : Type}
    (enc : α ↪ List Bool) :
    PWithFunctionOracle intPermanentOracle enc ⊆ NP enc ∩ coNP enc :=
  (PWithFunctionOracle_intPermanentOracle_eq enc).subset.trans
    (PWithOracle_bitGraph_zeroOnePermanent_subset_of_ModPIT hPIT hperm enc)

end Cslib.Circuits.Arithmetic
