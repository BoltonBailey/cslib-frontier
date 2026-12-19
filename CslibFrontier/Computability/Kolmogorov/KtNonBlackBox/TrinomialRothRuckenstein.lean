/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Kolmogorov.KtNonBlackBox.TrinomialRothRuckenstein.BivWord
public import CslibFrontier.Computability.Kolmogorov.KtNonBlackBox.TrinomialRothRuckenstein.SudanBox
public import CslibFrontier.Computability.Kolmogorov.KtNonBlackBox.TrinomialRothRuckenstein.Codec

/-!
# Polynomial-time concatenated RS ∘ Hadamard list decoder over `Cslib.TrinomialField`

Word-level (`encNat` / `encBits` / `encUnary`) implementation and `ComputableInPolyTime`
certificates for Sudan box interpolation and Roth–Ruckenstein bivariate factorization
(`Cslib.Code.RothRuckenstein`) specialized to `Cslib.TrinomialField t`, together with the
executable encoding/decoding bridge to `Cslib.ListCode`.

## Main definitions

* `Cslib.Kolmogorov.KtNonBlackBox.hadamardDotWord`, `rsHadamardInnerPointsWord`,
  `sudanBoxRowsWord`, `bivOfBoxVecWord`, `sudanBoxBivWord`: inner Hadamard agreement filtering
  and Sudan linear-system setup on `encNat` words.
* `Cslib.Kolmogorov.KtNonBlackBox.stripXWord`, `shiftYWord`, `rrStepWord`, `rrLevelsWord`,
  `rrRootsWord`: bivariate Roth–Ruckenstein root-finding over `TrinomialField t`.
* `Cslib.Kolmogorov.KtNonBlackBox.rsHadamardEncodeWord`, `rsHadamardDecodeWord`,
  `rsHadamardListCode`: concatenated Reed–Solomon ∘ Hadamard list code and its polynomial-time
  word algorithms.

## Main results

* `Cslib.Kolmogorov.KtNonBlackBox.computableInPolyTime_rsHadamardEncodeWord`: polynomial-time
  concatenated codeword evaluation.
* `Cslib.Kolmogorov.KtNonBlackBox.computableInPolyTime_rsHadamardDecodeWord`: polynomial-time
  list decoding when `(r_tr, Qsize) = (3 ^ t, 2 ^ (2 * 3 ^ t))`.
* `Cslib.Kolmogorov.KtNonBlackBox.listDecodes_rsHadamardListCode`: Sudan + Roth–Ruckenstein
  list decoding up to relative Hamming distance `1 / 2 - 1 / M`, for `2 ≤ M` and a field of size
  `2 ^ (2 * 3 ^ t) ≥ 16 * max 1 (k_rs - 1) * M ^ 4`.
-/
