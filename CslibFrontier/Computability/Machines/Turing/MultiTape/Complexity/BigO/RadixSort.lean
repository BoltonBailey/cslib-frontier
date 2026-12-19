/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.RadixSort.Core
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.RadixSort.Complexity
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.RadixSort.Gather

/-!
# Shared Streaming List Passes, LSB Radix Sort, Mask Enumeration, and Even/Odd Deinterleaving

Thin barrel re-exporting the native `MultiTapeTM` (`ComputableInOWithOutput`) list-processing
primitives from `RadixSort.Core`, `RadixSort.Complexity`, and `RadixSort.Gather`.

## Main definitions

* `Turing.MultiTapeTM.evalBits`: little-endian `b`-bit integer value of a `List Bool`.
* `Turing.MultiTapeTM.radixPass`, `.radixStep`, `.radixSortLSB`: stable LSB radix sort.
* `Turing.MultiTapeTM.maskStep`, `.allMasks`: doubling enumeration of `{0, 1} ^ n`.
* `Turing.MultiTapeTM.countEmitted`: streaming count emission on sorted `(key, sentinel)` streams.
* `Turing.MultiTapeTM.odds`: odd-indexed subsequence of `List ℕ` (companion to `streamEvens`).
* `Turing.MultiTapeTM.linearPolyBox`: linear-times-polynomial complexity envelope.
* `Turing.MultiTapeTM.gatherByKey`, `.gatherByIndex`: batched lookup via tagged LSB radix sort.

## Main results

* `Turing.MultiTapeTM.radixSortLSB_eq`, `.perm_radixSortLSB`,
  `.radixSortLSB_interleaved_even_odd`, `.radixSortLSB_reassemble_zipIdx`: bucket-order,
  permutation, even/odd interleaving, and `zipIdx`-reassembly laws for `radixSortLSB`.
* `Turing.MultiTapeTM.computableInO_streamFlatMapWith`, `.computableInO_radixPass`,
  `.computableInO_radixSortLSB`, `.computableInO_allMasks`: native `MultiTapeTM` complexity bounds.
* `Turing.MultiTapeTM.allMasks_eq`: exact enumeration of all `n`-bit masks.
* `Turing.MultiTapeTM.gatherByKey_eq`, `.gatherByIndex_eq`, `.computableInO_gatherByKey`,
  `.computableInO_gatherByIndex`: correctness and quasi-linear complexity of batched gather.
-/
