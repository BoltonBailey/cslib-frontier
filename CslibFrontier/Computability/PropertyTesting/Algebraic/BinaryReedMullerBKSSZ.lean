/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PropertyTesting.Algebraic.BinaryReedMullerBKSSZ.Characterization
public import CslibFrontier.Computability.PropertyTesting.Algebraic.BinaryReedMullerBKSSZ.Defs
public import CslibFrontier.Computability.PropertyTesting.Algebraic.BinaryReedMullerBKSSZ.HyperplaneSewing
public import CslibFrontier.Computability.PropertyTesting.Algebraic.BinaryReedMullerBKSSZ.Soundness

/-!
# Binary Reed–Muller Distance, AKKLR Characterization, and Optimal BKSSZ `O(1 / ε + 2 ^ d)` Testing

1. **Exact binary Reed–Muller minimum distance `2 ^ (n - d)` & `(2 ^ (d + 1) - 1)`-wise
   uniformity** (`minDist_and_kwise_reedMuller_zmod2`) [Reed1954] [Muller1954], closing the
   binary `d ≥ q` case of `CslibFrontier.Foundations.Data.Code.ReedMuller`.
2. **AKKLR `(d + 1)`-flat characterization & BKSSZ universal-constant soundness**
   (`mem_reedMuller_zmod2_iff_forall_flatSum`, `bkssz_hyperplane_sewing_bound`,
   `bkssz_rmFlatTest_complete_and_sound`) [AlonKaufmanKrivelevichLitsynRon2005]
   [BhattacharyyaKoppartySchoenebeckSudanZuckerman2010]: single-flat rejection
   `≥ min(2 ^ d · δ, 1 / 64)` with constant `1 / 64` independent of both `n` and `d`, giving
   `O(1 / ε + 2 ^ d)` query complexity.

## Main definitions

* `Cslib.PropertyTesting.ReedMuller.ofBoolTable`: Boolean-to-`ZMod 2` oracle table conversion.
* `Cslib.PropertyTesting.ReedMuller.IsFlatFrame`, `FlatFrame`: `𝔽₂`-linearly independent frames.
* `Cslib.PropertyTesting.ReedMuller.flatSum`: parity sum over an affine flat `x₀ + span v`.
* `Cslib.PropertyTesting.ReedMuller.relDistRM`: relative Hamming distance to `RM(n, d)`.
* `Cslib.PropertyTesting.ReedMuller.rmFlatTest`: `2 ^ (d + 1)`-query AKKLR–BKSSZ `PCP.LocalTest`.

## Main results

* `Cslib.PropertyTesting.ReedMuller.minDist_and_kwise_reedMuller_zmod2`: exact minimum distance
  `2 ^ (n - d)` and `(2 ^ (d + 1) - 1)`-wise uniformity of binary Reed–Muller codes.
* `Cslib.PropertyTesting.ReedMuller.mem_reedMuller_zmod2_iff_forall_flatSum`: AKKLR `(d + 1)`-flat
  characterization of binary Reed–Muller codes.
* `Cslib.PropertyTesting.ReedMuller.bkssz_hyperplane_sewing_bound`: BKSSZ hyperplane-sewing bound
  on the number of hyperplanes where a far function is close to degree `d`.
* `Cslib.PropertyTesting.ReedMuller.bkssz_rmFlatTest_complete_and_sound`: completeness, universal-
  constant `min(2 ^ d · δ, 1 / 64)` single-trial soundness, and `O(1 / ε + 2 ^ d)` amplification.

## Implementation notes

Public data definitions live in `BinaryReedMullerBKSSZ.Defs`; the four headline theorems are
declared directly in `BinaryReedMullerBKSSZ.Characterization`,
`BinaryReedMullerBKSSZ.HyperplaneSewing`, and `BinaryReedMullerBKSSZ.Soundness` and re-exported
here. Shared internal `𝔽₂`-affine, Möbius, and frame primitives live in the privately imported
`BinaryReedMullerBKSSZ.Internal.AffineAndFlat`.

## References

* [N. Alon, T. Kaufman, M. Krivelevich, S. Litsyn, D. Ron, *Testing Reed–Muller
  Codes*][AlonKaufmanKrivelevichLitsynRon2005]
* [A. Bhattacharyya, S. Kopparty, G. Schoenebeck, M. Sudan, D. Zuckerman, *Optimal Testing of
  Reed–Muller Codes*][BhattacharyyaKoppartySchoenebeckSudanZuckerman2010]
* [D. E. Muller, *Application of Boolean algebra to switching circuit design and to error
  detection*][Muller1954]
* [I. S. Reed, *A class of multiple-error-correcting codes and the decoding scheme*][Reed1954]
-/
