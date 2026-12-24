/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.BerlekampMasseyCyclicBCHAndForneyDecoding.BinaryBerlekampMassey
public import CslibFrontier.Foundations.Data.Code.BerlekampMasseyCyclicBCHAndForneyDecoding.BoundedBerlekampMassey
public import CslibFrontier.Foundations.Data.Code.BerlekampMasseyCyclicBCHAndForneyDecoding.RoosBCHBounds
public import CslibFrontier.Foundations.Data.Code.BerlekampMasseyCyclicBCHAndForneyDecoding.SeparationWitnesses
public import CslibFrontier.Foundations.Data.Code.BerlekampMasseyCyclicBCHAndForneyDecoding.ForneyDecoding
public import CslibFrontier.Foundations.Data.Code.BerlekampMasseyCyclicBCHAndForneyDecoding.ChienSearch
public import CslibFrontier.Foundations.Data.Code.BerlekampMasseyCyclicBCHAndForneyDecoding.CyclicDecoding
public import CslibFrontier.Foundations.Data.Code.BerlekampMasseyCyclicBCHAndForneyDecoding.ErasureBerlekampMassey
public import CslibFrontier.Foundations.Data.Code.BerlekampMasseyCyclicBCHAndForneyDecoding.ErasureDecoding

/-!
# Berlekamp–Massey LFSR Synthesis, Cyclic Codes, Roos–HT–BCH Bounds, and Forney Decoding

Umbrella module re-exporting the purely algebraic, zero-`Real`, zero-`Complex`
(`assert_not_exists Real`, `assert_not_exists Complex`) development of linear feedback shift
register (LFSR) synthesis, cyclic codes over arbitrary fields, generalized consecutive-root
minimum-distance bounds, and algebraic syndrome decoding.

Complements `CslibFrontier.Foundations.Data.Code.Linear`,
`CslibFrontier.Foundations.Data.Code.ParityCheck`,
`CslibFrontier.Foundations.Data.Code.ReedSolomon`, and
`CslibFrontier.Foundations.Data.Code.BerlekampWelch`, while remaining free of `Real` and `Complex`
dependencies.

## Module organization

* `BerlekampMassey`: `LFSRConfig`, `berlekampMasseyLFSR`, `massey_length_lower_bound`,
  `bmStep_len_eq`, `berlekampMasseyLFSR_generates_and_minimal`, `berlekampMasseyLFSR_unique_iff`,
  and `seqHankelMatrix_rank_eq_bmLen`.
* `BinaryBerlekampMassey`: `binaryBerlekampMasseyRun_eq` skips every second step when
  `s (2 * j + 1) = s j ^ 2` in characteristic 2, and `binaryBerlekampMasseyRun_eq_locator` finds the
  error locator of a binary BCH code this way.
* `BoundedBerlekampMassey`: `boundedBerlekampMassey_eq` identifies the fixed-width result and
  `boundedBerlekampMassey_eq_none_iff` characterizes when no register fits.
* `ChienSearch`: `chienSearch_ofFn_coeff` and `boundedBerlekampMassey_chienSearch` recover
  the selected roots and locate errors from a syndrome prefix.
* `CyclicCodes`: `wordToPolyF`, `polyToWordF`, `cyclicCodeOfGen`, `cyclicDualSubmodule`,
  `monicReciprocalPoly`, `IsCyclicGenIdempotent`,
  `isCyclicSubmodule_iff_existsUnique_monic_gen`, `finrank_cyclicCodeOfGen`,
  `cyclicDualSubmodule_eq_reciprocal`, `existsUnique_cyclicGenIdempotent_of_ne_zero`, and
  `forall_exists_cyclicGenIdempotent_iff`.
* `RoosBCHBounds`: `IsPrimitiveRootOfOrder`, `roos_cyclic_minWeight_bound`,
  `hartmann_tzeng_cyclic_minWeight_bound`, and `bch_cyclic_minWeight_bound`.
* `SeparationWitnesses`: `qr17GenPoly`, `roos21GenPoly`,
  `qr17CyclicCode_exact_params_and_bch_gap` (`[17, 9, 5]_2` Hartmann–Tzeng > coprime BCH), and
  `roos21CyclicCode_exact_params_and_ht_gap` (`[21, 7, 8]_2` Roos > coprime Hartmann–Tzeng).
* `ForneyDecoding`: `IsAlternantBCHWord`, `bchSyndromePoly`, `bchErrorLocator`,
  `bchErrorEvaluator`, `sugiyamaKeySolvePrefix`, `bmForneyDecode`,
  `bch_key_equation_and_forney_formula`, `bch_key_equation_unique_up_to_unit`,
  `sugiyamaKeySolve_eq_locator_evaluator`, and `bmForneyDecode_eq_of_weight_le`.
* `CyclicDecoding`: `bmForneyDecode_eq_of_mem_cyclicCodeOfGen`, the correctness of
  `bmForneyDecode` on `cyclicCodeOfGen` when the generator has `2 * t` consecutive roots.
* `ErasureBerlekampMassey`: `ErasureBMState.run_eq` identifies the recurrence started from an
  erasure locator with ordinary synthesis on the modified syndromes.
* `ErasureDecoding`: `erasureBM_eq_locator` and `erasureBMDecode_eq`, errors-and-erasures
  decoding from `r` consecutive checks when twice the errors plus the erasures is at most `r`.

## Implementation notes

* All public declarations live in `Cslib.Code.BerlekampMasseyBCHForney` and are re-exported
  directly by this umbrella so downstream clients importing
  `CslibFrontier.Foundations.Data.Code.BerlekampMasseyCyclicBCHAndForneyDecoding` observe the exact
  same public API, computability, and zero-`Real`/zero-`Complex` import boundary.
* `Mathlib.Algebra.Field.ZMod` is isolated to `SeparationWitnesses`, keeping the general-field
  synthesis, cyclic-code, Roos-bound, and Forney-decoding modules independent of `ZMod`.

## References

* E. Prange, *Cyclic error-correcting codes in two symbols*, AFCRC-TN-57-103, 1957.
* A. Hocquenghem, *Codes correcteurs d'erreurs*, Chiffres 2 (1959), 147–156.
* R. C. Bose and D. K. Ray-Chaudhuri, *On a class of error correcting binary group codes*,
  Inform. and Control 3 (1960), 68–79.
* G. D. Forney Jr., *On decoding BCH codes*, IEEE Trans. Inform. Theory 11 (1965), 549–557.
* E. R. Berlekamp, *Algebraic Coding Theory*, McGraw-Hill, 1968.
* J. L. Massey, *Shift-register synthesis and BCH decoding*, IEEE Trans. Inform. Theory 15 (1969),
  122–127.
* C. R. P. Hartmann and K. K. Tzeng, *Generalizations of the BCH bound*, Inform. and Control 20
  (1972), 489–498.
* Y. Sugiyama, M. Kasahara, S. Hirasawa, and T. Namekawa, *A method for solving key equation for
  decoding Goppa codes*, Inform. and Control 27 (1975), 87–99.
* C. Roos, *A generalization of the BCH bound for cyclic codes, including the Hartmann–Tzeng bound*,
  J. Combin. Theory Ser. A 33 (1982), 229–232.
-/

public section

assert_not_exists Real
assert_not_exists Complex
