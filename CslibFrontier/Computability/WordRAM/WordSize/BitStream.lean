/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.WordSize.BitStream.Layout
public import CslibFrontier.Computability.WordRAM.WordSize.BitStream.Programs

/-!
# Tight unaligned bit-stream load, store, and packed-boundary helpers

This module re-exports the pure tight bit-stream layout and invariants
(`WordSize.BitStream.Layout`) together with the runtime-width `Basis.exact` slice, single-word,
multi-limb, and packed-boundary Word-RAM programs (`WordSize.BitStream.Programs`).

## Main definitions

* `Cslib.WordRAM.WordSize.packedWords`, `readBit`, `readWord`, `writeWord`, `TrailingZero`,
  `PackedMem`, `packMemPrefix`: tight bit-stream sizing, bit/word access, and canonical packed
  memory invariants (from `WordSize.BitStream.Layout`).
* `Cslib.WordRAM.WordSize.readSliceCode`, `writeSliceCode`, `readWordSingleCode`,
  `writeWordSingleCode`, `limbRegs`, `readWordLimbsCode`, `writeWordLimbsCode`, `packedEndCode`,
  `maskTailCode`, `clearTailMem`: runtime-width `Basis.exact` slice, word, multi-limb, and
  packed-boundary programs (from `WordSize.BitStream.Programs`).

## Main results

* `packedWords_eq_div_add_ite`, `readWord_writeWord_self`, `readWord_writeWord_of_ne`,
  `PackedMem.unique`, `PackedMem.write`, `packMemPrefix_spec`: tight sizing, continuous bit-stream,
  and packed-memory invariants (from `WordSize.BitStream.Layout`).
* `readSliceCode_execBounded`, `writeSliceCode_execBounded`, `readWordSingleCode_execBounded`,
  `writeWordSingleCode_execBounded`, `readWordLimbsCode_execBounded`,
  `writeWordLimbsCode_execBounded`, `readWordSingleCode_storeFree`,
  `readWordLimbsCode_storeFree`, `packedEndCode_execBounded`, `maskTailCode_execBounded`,
  `clearTailMem_spec`: store-free and frontier-bounded `ExecBounded` specifications (from
  `WordSize.BitStream.Programs`).
-/
