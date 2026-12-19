/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.BPP.BinaryFieldDecoding.Points
public import CslibFrontier.Computability.Complexity.Classes.BPP.BinaryFieldDecoding.Kernel
public import CslibFrontier.Computability.Complexity.Classes.BPP.BinaryFieldDecoding.HintDecode
public import CslibFrontier.Computability.Complexity.Classes.BPP.BinaryFieldDecoding.LineListDecode
public import CslibFrontier.Computability.Complexity.Classes.BPP.BinaryFieldDecoding.SelfCorrect

/-!
# Polynomial-Time Binary-Field List Decoding and Self-Correction

Umbrella barrel re-exporting executable, polynomial-time certified versions of the algebraic
decoding primitives over `Cslib.BinaryField w` (`q = 2 ^ w`) for uniform Impagliazzo–Wigderson
reconstruction [ImpagliazzoWigderson2001], [SudanTrevisanVadhan2001], [Sudan1997]:

1. **Coordinate point encodings (`BinaryFieldDecoding.Points`):** conversions between points
   `Fin m → BinaryField w`, raw bit blocks, and framed input-point encodings.
2. **Coordinate linear algebra (`BinaryFieldDecoding.Kernel`):** branch-free Gaussian elimination
   over `BinaryField w` (`bfKernelVec`) using `fieldTable w`, certified in polynomial time.
3. **Characteristic-2 Lagrange weights and Sudan–Hensel hint decoding
   (`BinaryFieldDecoding.HintDecode`):** exact power formula `coeffWeight_eq_pow_charTwo` and
   executable Sudan–Hensel hint decoding (`bfHintDecode`) with the `D - d` bad-hint bound.
4. **Executable Reed–Muller line list decoding (`BinaryFieldDecoding.LineListDecode`):**
   `bfLineListDecode` with its average line-decoding error bound and polynomial-time certificate.
5. **Executable Lagrange self-correction (`BinaryFieldDecoding.SelfCorrect`):** majority-of-lines
   self-correction (`bfSelfCorrect`) with simultaneous exponential failure amplification.

## Main definitions

* `Cslib.Complexity.bfKernelVec`: polynomial-time kernel vector finder over `BinaryField w`.
* `Cslib.Complexity.bfHintDecode`, `Cslib.Complexity.bfLineListDecode`: executable Sudan–Hensel
  hint and Reed–Muller line list decoders over `BinaryField w`.
* `Cslib.Complexity.bfSelfCorrect`: executable majority-of-lines Lagrange self-corrector.

## Main results

* `Cslib.Complexity.bfKernelVec_spec`, `Cslib.Complexity.computableInPolyTime_bfKernelVec`:
  kernel soundness, nonzeroness, and polynomial-time computability.
* `Cslib.Complexity.coeffWeight_eq_pow_charTwo`: exact power formula for `Code.coeffWeight`.
* `Cslib.Complexity.card_bfHintDecode_ne_le`, `Cslib.Complexity.computableInPolyTime_bfHintDecode`:
  at most `D - d` bad hints on a good line and polynomial-time computability.
* `Cslib.Complexity.sum_card_filter_bfLineListDecode_ne_le`: expected error bound over random
  advice points `z`.
* `Cslib.Complexity.two_pow_mul_card_filter_bfSelfCorrect_ne_le`: self-correction succeeds at
  every point simultaneously with exponentially small failure probability.
* `Cslib.Complexity.computableInPolyTime_bfLineListDecode`,
  `Cslib.Complexity.computableInPolyTime_bfSelfCorrect`: uniform polynomial-time certificates.

## References

* [R. Impagliazzo, A. Wigderson, *Randomness vs. Time: De-randomization under a Uniform
  Assumption*][ImpagliazzoWigderson2001]
* [M. Sudan, *Decoding of Reed Solomon Codes beyond the Error-Correction Bound*][Sudan1997]
* [M. Sudan, L. Trevisan, S. Vadhan, *Pseudorandom generators without the XOR lemma*]
  [SudanTrevisanVadhan2001]
-/
