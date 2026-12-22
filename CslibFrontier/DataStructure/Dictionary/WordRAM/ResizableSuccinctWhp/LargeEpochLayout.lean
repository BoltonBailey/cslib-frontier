/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.FallbackBaseProg
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeBTreeProg
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeTrieProg
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.Params
import CslibFrontier.Tactic.StrideOmega
import CslibFrontier.Tactic.WramOmega
import Mathlib.Tactic.Linarith

/-!
# Large-Epoch Metadata Offset Table and `FastEpochLayout`

Defines the complete relative metadata offset chain (`offBktHash := 36` through `offEpochEnd`)
inside `[metaBase, metaBase + epochMetaWordsWhp c w N)` and the unified `FastEpochLayout`
descriptor (`[0, 36)` header slots: `[0, 2)` `FallbackLayout` header, `[2, 10)` fast-mode
scalar lanes, `[10, 18)` `BlockPoolLayout` header, `[18, 32)` `PageArenaLayout` header, and
`[32, 36)` `EpochTrieLayout` `BufRt` header words) for the resizable succinct high-probability
dictionary tracked by `#3167` and `#5356`
([BenderFarachColtonKuszmaulKuszmaul2024]).

All definitions and proofs in this module are **original** Word-RAM layout specifications and
bridge theorems connecting `FastEpochLayout.Valid` to `BlockPoolLayout.Valid`,
`BlockPoolSysLayout.Valid`, `FallbackLayout.Valid`, `BTreeEpochLayout.Valid`, and
`EpochTrieLayout.Valid`.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.offBktHash`: relative offset (`36`)
  of the bucket double-tabulation seed.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.offFpHash`: relative offset of the
  salted fingerprint double-tabulation seed.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.offBktMeta`: relative offset of the
  per-bucket scalar table.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.offSlabDir`: relative offset of the
  per-bucket slab directory.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.offTailDir`: relative offset of the
  per-bucket tail ring directory.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.offSlabOwner`: relative offset of
  the global block-owner table.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.offTailOwner`: relative offset of
  the global tail-owner table.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.offBTreeMeta`: relative offset of
  the SWAR B+-tree node-metadata array.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.offBTreeKeys`: relative offset of
  the SWAR B+-tree keys array.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.offBTreeVals`: relative offset of
  the SWAR B+-tree values array.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.offTrieChild`: relative offset of
  `BufTrie` child-pointer copy `role`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.offTrieNode`: relative offset of
  `BufTrie` node-metadata copy `role`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.offTrieItem`: relative offset of
  `BufTrie` item-log copy `role`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.offPageDir`: relative offset of the
  paged-arena page directory.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.offPageTail`: relative offset of the
  paged-arena tail directory.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.offEpochEnd`: exclusive end offset
  of the per-epoch metadata region.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.epochBpMetaLayout`: canonical
  `BlockPoolLayout` at `hdrBase := metaBase + 10`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.epochTrieLayout`: canonical
  `EpochTrieLayout` at header slots `32..35`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.FastEpochLayout`: unified
  large-epoch layout descriptor with 64-word `pBase` parameter table.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.FastEpochLayout.ParamTable`:
  predicate asserting `mem` stores `fl.paramWord k` across `[pBase, pBase + 64)`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.FastEpochLayout.OwnsFastAddr`:
  mutable word-address footprint of fast-path and fallback epoch operations.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.FastEpochLayout.Valid`: static
  parameter, frontier, word-fit, and disjointness invariant for `FastEpochLayout`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.FastLayoutReady`: runtime readiness
  invariant combining `Valid`, `ParamTable`, and Stage-1 odd-multiplier bounds.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.FastProgPre`: `RealizesBounded`
  precondition indexed solely by `(w, pBase, s)`.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.offEpochEnd_eq_epochMetaWordsWhp`:
  exact equality between `offEpochEnd c w N` and `epochMetaWordsWhp c w N` in the large regime.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.FastEpochLayout.Valid.mp_valid`:
  derives `BlockPoolLayout.Valid` from `FastEpochLayout.Valid`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.FastEpochLayout.Valid.sys_valid`:
  derives `BlockPoolSysLayout.Valid` from `mp_valid`, `io_valid`, and `disj_fast_io`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.FastEpochLayout.Valid.fb_valid`:
  derives `FallbackLayout.Valid` from `FastEpochLayout.Valid`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.FastEpochLayout.Valid.bt_valid`:
  derives `BTreeEpochLayout.Valid` via `valid_epochBTreeLayout`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.FastEpochLayout.Valid.trie_valid`:
  derives `EpochTrieLayout.Valid`, yielding `BufRt.Valid` and dual-buffer disjointness.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.FastEpochLayout.Valid.hash_bounds`:
  verifies word-fit and frontier bounds for both `FeistelHashLayout` seeds.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.FastEpochLayout.Valid.sys_owns`:
  embeds `fl.sysL.OwnsAddr` inside `fl.OwnsFastAddr`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.FastLayoutReady.of_frame`:
  preserves `FastLayoutReady` across any transition keeping `frontier` fixed whose writes stay
  inside `OwnsFastAddr`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.FastLayoutReady.of_modifies`:
  lifts `Memory.Modifies S s s'` with `S ⊆ fl.OwnsFastAddr` to `FastLayoutReady` preservation.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.FastProgPre.pBase_bound`: projects
  the uniform `11 ≤ w` and `pBase + 64 ≤ s.frontier` parameter-table bounds.

## Implementation notes

Non-vacuity concrete instance helpers `FastEpochLayout.exists_valid_witness` and
`FastEpochLayout.exists_ready_wellFormed_witness` are kept public for downstream witness examples
across the realization stack. Supporting layout facts `FastEpochLayout.Valid.two_pow_ge_2048`,
`FastEpochLayout.Valid.fits_of_lt_2048`, `FastEpochLayout.Valid.trie_valid_w`,
`FastEpochLayout.Valid.mp_footprint_bounds`, `FastEpochLayout.trie_owned_bounds`,
`FastEpochLayout.trie_owns`, and `trie_inFrontier` are factored here for downstream large-epoch
operation modules.

## References

* [M. A. Bender, M. Farach-Colton, J. Kuszmaul, and W. Kuszmaul, *Modern Hashing Made Simple*,
  Sections 4–6][BenderFarachColtonKuszmaulKuszmaul2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.FeistelQuotient
open Cslib.DataStructure.Dictionary.SuccinctBucket
open Cslib.DataStructure.Dictionary.SuccinctWhp
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp
open Cslib.DataStructure.HashFamily.WordRAM

/-! ## Section 1: Epoch Metadata Offset Chain -/

/-- Relative word offset (`36`) of the Feistel quotient-to-bucket double-tabulation seed,
after `[0, 2)` (`FallbackLayout`), `[2, 10)` (`FastEpochMeta`), `[10, 18)` (`BlockPoolLayout`),
`[18, 32)` (`PageArenaLayout`), and `[32, 36)` (`EpochTrieLayout`). -/
@[expose, wram_arith] def offBktHash : ℕ := 36

/-- Relative word offset of the salted fingerprint `BitPackedDoubleTabulation` seed. -/
@[expose, wram_arith] def offFpHash (c w N : ℕ) : ℕ :=
  offBktHash + BitPackedDoubleTabulation.space w (cTabWhp c) (dTabWhp c) (bCharWhp N) (bWhp N)

/-- Relative word offset of the `16 * M`-entry per-bucket scalar table (`ptrB` bits each). -/
@[expose, wram_arith] def offBktMeta (c w N : ℕ) : ℕ :=
  offFpHash c w N +
    BitPackedDoubleTabulation.space w (cTabWhp c) (dTabWhp c) (bCharWhp N) (fpBitsWhp N)

/-- Relative word offset of the `M * maxSlabsPerBktWhp N`-entry per-bucket slab directory. -/
@[expose, wram_arith] def offSlabDir (c w N : ℕ) : ℕ :=
  offBktMeta c w N + packedWords (16 * numBucketsWhp N) (globalPtrBits N) w

/-- Relative word offset of the `8 * M * slabSize N`-entry per-bucket tail ring directory. -/
@[expose, wram_arith] def offTailDir (c w N : ℕ) : ℕ :=
  offSlabDir c w N + packedWords (numBucketsWhp N * maxSlabsPerBktWhp N) (globalPtrBits N) w

/-- Relative word offset of the `4 * (N / K + 4)`-entry global block-owner directory. -/
@[expose, wram_arith] def offSlabOwner (c w N : ℕ) : ℕ :=
  offTailDir c w N + packedWords (8 * numBucketsWhp N * slabSize N) (globalPtrBits N) w

/-- Relative word offset of the `16 * maxTailWhp N`-entry global tail-owner directory. -/
@[expose, wram_arith] def offTailOwner (c w N : ℕ) : ℕ :=
  offSlabOwner c w N + packedWords (4 * (N / slabSize N + 4)) (globalPtrBits N) w

/-- Relative word offset of the `totalBTreeNodesWhp N`-entry SWAR B+-tree `metaWord` array. -/
@[expose, wram_arith] def offBTreeMeta (c w N : ℕ) : ℕ :=
  offTailOwner c w N + packedWords (16 * maxTailWhp N) (globalPtrBits N) w

/-- Relative word offset of the `totalBTreeNodesWhp N`-entry SWAR B+-tree `keysWord` array. -/
@[expose, wram_arith] def offBTreeKeys (c w N : ℕ) : ℕ :=
  offBTreeMeta c w N + packedWords (totalBTreeNodesWhp N) (nodeMetaBitsWhp N) w

/-- Relative word offset of the `totalBTreeNodesWhp N`-entry SWAR B+-tree `valsWord` array. -/
@[expose, wram_arith] def offBTreeVals (c w N : ℕ) : ℕ :=
  offBTreeKeys c w N + packedWords (totalBTreeNodesWhp N) (keysWordBitsWhp N) w

/-- Words per `BufTrie` child pointer array (`maxTrieNodesWhp c N * 2 ^ bCharWhp N` entries). -/
@[expose, wram_arith] def trieChildWords (c w N : ℕ) : ℕ :=
  packedWords (maxTrieNodesWhp c N * 2 ^ bCharWhp N) (globalPtrBits N) w

/-- Words per `BufTrie` node-metadata array (`6 * maxTrieNodesWhp c N` entries). -/
@[expose, wram_arith] def trieNodeWords (c w N : ℕ) : ℕ :=
  packedWords (6 * maxTrieNodesWhp c N) (globalPtrBits N) w

/-- Words per `BufTrie` item-log array (`6 * qEpochWhp N + 6` entries). -/
@[expose, wram_arith] def trieItemWords (w N : ℕ) : ℕ :=
  packedWords (6 * qEpochWhp N + 6) (globalPtrBits N) w

/-- Relative word offset of `BufTrie` copy `role ∈ {0, 1}`'s child pointer array. -/
@[expose, wram_arith] def offTrieChild (c w N role : ℕ) : ℕ :=
  offBTreeVals c w N + packedWords (totalBTreeNodesWhp N) (valsWordBitsWhp N) w +
    role * trieChildWords c w N

/-- Relative word offset of `BufTrie` copy `role ∈ {0, 1}`'s node-metadata array. -/
@[expose, wram_arith] def offTrieNode (c w N role : ℕ) : ℕ :=
  offTrieChild c w N 2 + role * trieNodeWords c w N

/-- Relative word offset of `BufTrie` copy `role ∈ {0, 1}`'s item-log array. -/
@[expose, wram_arith] def offTrieItem (c w N role : ℕ) : ℕ :=
  offTrieNode c w N 2 + role * trieItemWords w N

/-- Relative word offset of the `PagePairState` page directory (`4 * (N / pgB + 4)` entries). -/
@[expose, wram_arith] def offPageDir (c w N : ℕ) : ℕ :=
  offTrieItem c w N 2

/-- Relative word offset of the `PagePairState` tail directory (`16 * pgB` entries). -/
@[expose, wram_arith] def offPageTail (c w N : ℕ) : ℕ :=
  offPageDir c w N + packedWords (4 * (N / pageSizeWhp N + 4)) (globalPtrBits N) w

/-- Total words spanned by the per-epoch metadata region
(`offPageTail + packedWords (16 * pgB) ptrB w`). -/
@[expose, wram_arith] def offEpochEnd (c w N : ℕ) : ℕ :=
  offPageTail c w N + packedWords (16 * pageSizeWhp N) (globalPtrBits N) w

/-- Exact equality between `offEpochEnd c w N` and `epochMetaWordsWhp c w N` when
`whpThreshold c ≤ N`. -/
theorem offEpochEnd_eq_epochMetaWordsWhp {c w N : ℕ} (hth : whpThreshold c ≤ N) :
    offEpochEnd c w N = epochMetaWordsWhp c w N := by
  have hnot : ¬(N < whpThreshold c) := Nat.not_lt.mpr hth
  simp only [epochMetaWordsWhp, hnot, ↓reduceIte, offEpochEnd, offPageTail, offPageDir,
    offTrieItem, offTrieNode, offTrieChild, trieChildWords, trieNodeWords, trieItemWords,
    offBTreeVals, offBTreeKeys, offBTreeMeta, offTailOwner, offSlabOwner, offTailDir, offSlabDir,
    offBktMeta, offFpHash, offBktHash]

/-! ## Section 2: Canonical Sub-Layouts and `FastEpochLayout` -/

/-- Canonical `BlockPoolLayout` inside `[metaBase, metaBase + epochMetaWordsWhp c w N)` with
8-word header block at `metaBase + 10` and `16`-entry bucket scalar stride. -/
@[expose] def epochBpMetaLayout (c w N metaBase : ℕ) : BlockPoolLayout where
  M := numBucketsWhp N
  K := slabSize N
  maxSlabs := maxSlabsPerBktWhp N
  maxBlks := N / slabSize N + 4
  bktStride := 16
  ptrBits := globalPtrBits N
  w := w
  hdrBase := metaBase + 10
  bktMetaBase := metaBase + offBktMeta c w N
  slabOfBase := metaBase + offSlabDir c w N
  tailRingBase := metaBase + offTailDir c w N
  blkBase := metaBase + offSlabOwner c w N
  tailOwnerBase := metaBase + offTailOwner c w N

/-- Canonical `EpochTrieLayout` inside `[metaBase, metaBase + epochMetaWordsWhp c w N)` using
unpacked header slots `32..35` (`hdrNA0..hdrIA1`) and interleaved child/node/item arrays. -/
@[expose] def epochTrieLayout (c w N metaBase : ℕ) : EpochTrieLayout where
  c := c
  w := w
  N := N
  base := metaBase
  hdrNA0 := 32
  hdrIA0 := 33
  hdrNA1 := 34
  hdrIA1 := 35
  offChild0 := offTrieChild c w N 0
  offChild1 := offTrieChild c w N 1
  offMeta0 := offTrieNode c w N 0
  offMeta1 := offTrieNode c w N 1
  offItems0 := offTrieItem c w N 0
  offItems1 := offTrieItem c w N 1

/-- Named memory layout descriptor for a large hashed epoch (`whpThreshold c ≤ N ≤ U < 2 ^ w`)
whose 64-word static parameter table lives at `[pBase, pBase + 64)`. -/
structure FastEpochLayout where
  /-- Failure probability exponent `c`. -/
  c : ℕ
  /-- Key universe `U` (`0 < N ≤ U < 2 ^ w`). -/
  U : ℕ
  /-- Value universe `V` (`0 < V ≤ 2 ^ w`). -/
  V : ℕ
  /-- Machine word bit-width `w`. -/
  w : ℕ
  /-- Epoch capacity `N` (`whpThreshold c ≤ N`). -/
  N : ℕ
  /-- Base word address of this epoch's `[0, epochMetaWordsWhp c w N)` metadata region. -/
  metaBase : ℕ
  /-- Base word address of this epoch's 64-word static parameter block `[pBase, pBase + 64)`. -/
  pBase : ℕ
  /-- Underlying `[0, nSide)` pair-slot descriptor (`direct`, `split`, or `paged`). -/
  io : SlotIoLayout
  deriving DecidableEq

namespace FastEpochLayout

/-- Underlying `BlockPoolLayout` at `metaBase`. -/
@[expose] def mp (fl : FastEpochLayout) : BlockPoolLayout :=
  epochBpMetaLayout fl.c fl.w fl.N fl.metaBase

/-- Underlying `BlockPoolSysLayout` pairing `fl.mp` with `fl.io`. -/
@[expose] def sysL (fl : FastEpochLayout) : BlockPoolSysLayout :=
  ⟨fl.mp, fl.io⟩

/-- Base word address `metaBase + offBktHash` of the Feistel bucket hash seed. -/
@[expose, wram_arith] def bktHashBase (fl : FastEpochLayout) : ℕ :=
  fl.metaBase + offBktHash

/-- Base word address `metaBase + offFpHash` of the salted fingerprint and `rKey` hash seed. -/
@[expose, wram_arith] def fpHashBase (fl : FastEpochLayout) : ℕ :=
  fl.metaBase + offFpHash fl.c fl.w fl.N

/-- Underlying `FallbackLayout` sharing `fl.sysL` and `fl.bktHashBase` when `fallbackMode = 1`. -/
@[expose] def fbL (fl : FastEpochLayout) : FallbackLayout :=
  ⟨fl.c, fl.U, fl.V, fl.metaBase, fl.bktHashBase, fl.sysL⟩

/-- Underlying 3-role SWAR B+-tree layout `epochBTreeLayout`. -/
@[expose] def btL (fl : FastEpochLayout) : BTreeEpochLayout :=
  epochBTreeLayout fl.N fl.w fl.metaBase (offBktMeta fl.c fl.w fl.N)
    (offBTreeMeta fl.c fl.w fl.N) (offBTreeKeys fl.c fl.w fl.N) (offBTreeVals fl.c fl.w fl.N)

/-- Underlying dual-role `EpochTrieLayout` at `metaBase`. -/
@[expose] def trieL (fl : FastEpochLayout) : EpochTrieLayout :=
  epochTrieLayout fl.c fl.w fl.N fl.metaBase

/-- Shared bottom-table offset `offBot` for `BitPackedDoubleTabulation` in epoch `fl`. -/
@[expose] def dtOffBot (fl : FastEpochLayout) : ℕ :=
  BitPackedDoubleTabulation.offBot fl.w (cTabWhp fl.c) (dTabWhp fl.c) (bCharWhp fl.N)

/-- Canonical `FeistelHashLayout` for the salted fingerprint and `rKey` seed at `fl.fpHashBase`. -/
@[expose] def fpHashLayout (fl : FastEpochLayout) : FeistelHashLayout where
  hashBase := fl.fpHashBase
  offBot := fl.dtOffBot
  w := fl.w
  w₀ := w0Whp fl.U
  rBits := rRedWhp fl.c fl.N
  cTab := cTabWhp fl.c
  dTab := dTabWhp fl.c
  bChar := bCharWhp fl.N
  bBits := fpBitsWhp fl.N

/-- Exact word value at index `k < 64` of the static `EpochParamTable` at `pBase`. -/
@[expose] def paramWord (fl : FastEpochLayout) : ℕ → ℕ
  | 0 => fl.N
  | 1 => fl.metaBase
  | 2 => fl.w
  | 3 => w0Whp fl.U
  | 4 => rRedWhp fl.c fl.N
  | 5 => cTabWhp fl.c
  | 6 => dTabWhp fl.c
  | 7 => bCharWhp fl.N
  | 8 => bWhp fl.N
  | 9 => fpBitsWhp fl.N
  | 10 => globalPtrBits fl.N
  | 11 => numBucketsWhp fl.N
  | 12 => slabSize fl.N
  | 13 => maxSlabsPerBktWhp fl.N
  | 14 => fl.N / slabSize fl.N + 4
  | 15 => maxTailWhp fl.N
  | 16 => nodeMetaBitsWhp fl.N
  | 17 => keysWordBitsWhp fl.N
  | 18 => valsWordBitsWhp fl.N
  | 19 => valLaneBitsWhp fl.N
  | 20 => tMinWhp fl.N
  | 21 => nSliceWhp fl.N
  | 22 => maxTrieNodesWhp fl.c fl.N
  | 23 => qEpochWhp fl.N
  | 24 => sMaxWhp fl.c fl.N
  | 25 => capMaxWhp fl.N
  | 26 => 6 * slabScale fl.N ^ 12
  | 27 => 8 * slabScale fl.N ^ 12
  | 28 => 4 * (cTabWhp fl.c + 2)
  | 29 => fl.dtOffBot
  | 30 => offFpHash fl.c fl.w fl.N
  | 31 => offBktMeta fl.c fl.w fl.N
  | 32 => offSlabDir fl.c fl.w fl.N
  | 33 => offTailDir fl.c fl.w fl.N
  | 34 => offSlabOwner fl.c fl.w fl.N
  | 35 => offTailOwner fl.c fl.w fl.N
  | 36 => offBTreeMeta fl.c fl.w fl.N
  | 37 => offBTreeKeys fl.c fl.w fl.N
  | 38 => offBTreeVals fl.c fl.w fl.N
  | 39 => offTrieChild fl.c fl.w fl.N 0
  | 40 => offTrieChild fl.c fl.w fl.N 1
  | 41 => offTrieNode fl.c fl.w fl.N 0
  | 42 => offTrieNode fl.c fl.w fl.N 1
  | 43 => offTrieItem fl.c fl.w fl.N 0
  | 44 => offTrieItem fl.c fl.w fl.N 1
  | 45 => epochMetaWordsWhp fl.c fl.w fl.N
  | 46 => fl.U - 1
  | 47 => fl.V - 1
  | 48 => fl.io.usePaged
  | 49 => fl.io.sideBit
  | 50 => fl.io.pgL.metaBase
  | 51 => fl.io.pgL.offDir
  | 52 => fl.io.pgL.offTail
  | 53 => fl.io.pgL.ptrB
  | 54 => fl.io.pgL.w
  | 55 => fl.io.pgL.pgB
  | 56 => fl.io.pgL.maxPages
  | 57 => fl.io.pgL.itemBase
  | 58 => fl.io.pgL.qBits
  | 59 => fl.io.pgL.vBits
  | 60 => fl.io.pgL.nCap
  | 61 => fl.bktHashBase
  | 62 => fl.fpHashBase
  | 63 => fl.io.pgL.hdrBase
  | _ => 0

/-- Memory `mem` stores `fl.paramWord k` across `[fl.pBase, fl.pBase + 64)`. -/
@[expose] def ParamTable (fl : FastEpochLayout) (mem : ℕ → ℕ) : Prop :=
  ∀ k < 64, mem (fl.pBase + k) = fl.paramWord k

/-- `ParamTable` is preserved across memories agreeing on `[fl.pBase, fl.pBase + 64)`. -/
theorem ParamTable.congr {fl : FastEpochLayout} {mem₁ mem₂ : ℕ → ℕ}
    (h : fl.ParamTable mem₁)
    (heq : ∀ addr, fl.pBase ≤ addr → addr < fl.pBase + 64 → mem₂ addr = mem₁ addr) :
    fl.ParamTable mem₂ := fun k hk =>
  (heq (fl.pBase + k) (Nat.le_add_right _ _) (by omega)).trans (h k hk)

/-- Word-address footprint mutable by `FastEpoch` or `FallbackPool` operations (`scalars 1..17`,
`BufRt` header words `32..35`, non-seed tables `[offBktMeta, offPageDir)`, plus
`fl.io.ownedSet`). Strictly excludes `[pBase, pBase + 64)`, `metaBase + 0`, and the active hash
seeds `[metaBase + offBktHash, metaBase + offBktMeta)`. -/
@[expose] def OwnsFastAddr (fl : FastEpochLayout) (addr : ℕ) : Prop :=
  (fl.metaBase + 1 ≤ addr ∧ addr < fl.metaBase + 18) ∨
  (fl.metaBase + 32 ≤ addr ∧ addr < fl.metaBase + 36) ∨
  (fl.metaBase + offBktMeta fl.c fl.w fl.N ≤ addr ∧
    addr < fl.metaBase + offPageDir fl.c fl.w fl.N) ∨
  addr ∈ fl.io.ownedSet

/-! ## Section 3: Static Validity, Sub-Layout Bridges, and Readiness Invariants -/

/-- Static parameter, frontier, word-fit, and disjointness invariant for `FastEpochLayout`. -/
structure Valid (fl : FastEpochLayout) (w_mach frontier : ℕ) : Prop where
  /-- Epoch capacity meets the WHP threshold. -/
  thresh_le : whpThreshold fl.c ≤ fl.N
  /-- Capacity fits within key universe `U`. -/
  N_le_U : fl.N ≤ fl.U
  /-- Key universe `U` fits in `w_mach` bits. -/
  fits_U : Fits w_mach fl.U
  /-- Value universe `V` is positive. -/
  V_pos : 0 < fl.V
  /-- Layout word width matches `w_mach`. -/
  w_eq : w_mach = fl.w
  /-- 64-word static parameter block precedes `metaBase`. -/
  pBase_lt_meta : fl.pBase + 64 ≤ fl.metaBase
  /-- Metadata block lies below `frontier`. -/
  meta_frontier : fl.metaBase + epochMetaWordsWhp fl.c fl.w fl.N ≤ frontier
  /-- Frontier fits in a `w_mach`-bit word. -/
  fits_frontier : Fits w_mach frontier
  /-- Underlying `SlotIoLayout` is valid at `w_mach`. -/
  io_valid : fl.io.Valid w_mach
  /-- Underlying `SlotIoLayout` lies below `frontier`. -/
  io_frontier : fl.io.inFrontier frontier
  /-- `SlotIoLayout` pair capacity equals `fl.N`. -/
  nCap_eq : fl.io.pgL.nCap = fl.N
  /-- Stored quotient bits accommodate `quotBitsWhp U N`. -/
  qBits_le : quotBitsWhp fl.U fl.N ≤ fl.io.pgL.qBits
  /-- Stored value bits equal `valBits V`. -/
  vBits_eq : fl.io.pgL.vBits = valBits fl.V
  /-- Paged `PageArenaLayout` header base lives at `metaBase + 18` (`0` when unpaged). -/
  hdrBase_eq : fl.io.pgL.hdrBase = if fl.io.usePaged = 0 then 0 else fl.metaBase + 18
  /-- `pBase` block is disjoint from `fl.io.ownedSet`. -/
  disj_pBase_io : ∀ addr, fl.pBase ≤ addr → addr < fl.pBase + 64 → addr ∉ fl.io.ownedSet
  /-- Non-page metadata intervals `[0, 18)` and `[32, offPageDir)` are disjoint from
  `fl.io.ownedSet`. -/
  disj_fast_io : ∀ addr,
    ((fl.metaBase ≤ addr ∧ addr < fl.metaBase + 18) ∨
      (fl.metaBase + 32 ≤ addr ∧ addr < fl.metaBase + offPageDir fl.c fl.w fl.N)) →
    addr ∉ fl.io.ownedSet

namespace Valid

/-- `SlotIoLayout` word width equals `fl.w` under `fl.Valid w fr`. -/
theorem w_eq_io {fl : FastEpochLayout} {w fr : ℕ} (hv : fl.Valid w fr) :
    fl.w = fl.io.pgL.w :=
  hv.w_eq.symm.trans hv.io_valid.hwEq

/-- Value universe `V` fits within `2 ^ w` under `fl.Valid w fr`. -/
theorem V_le_pow {fl : FastEpochLayout} {w fr : ℕ} (hv : fl.Valid w fr) :
    fl.V ≤ 2 ^ w :=
  (Nat.le_pow_clog Nat.one_lt_two fl.V).trans
    (Nat.pow_le_pow_right (by decide) (hv.vBits_eq.symm.le.trans hv.io_valid.hvBits))

/-- Machine word width satisfies `11 ≤ w` under `fl.Valid w fr`. -/
theorem w_ge_eleven {fl : FastEpochLayout} {w fr : ℕ} (hv : fl.Valid w fr) : 11 ≤ w := by
  have hbm := (le_bMinWhp fl.c).trans (bMinWhp_le_log hv.thresh_le)
  have hlog := (largeEpoch_param_bounds hv.thresh_le (hv.fits_U.of_le hv.N_le_U)).2.1
  omega

/-- Lower bound `2048 ≤ 2 ^ w` derived from `FastEpochLayout.Valid.w_ge_eleven`. -/
theorem two_pow_ge_2048 {fl : FastEpochLayout} {w fr : ℕ} (hv : fl.Valid w fr) :
    2048 ≤ 2 ^ w :=
  (by decide : 2048 = 2 ^ 11) ▸ Nat.pow_le_pow_right (by decide) hv.w_ge_eleven

/-- Word-fit `Fits w k` for any small constant `k < 2048` under `FastEpochLayout.Valid`. -/
theorem fits_of_lt_2048 {fl : FastEpochLayout} {w fr k : ℕ} (hv : fl.Valid w fr)
    (hk : k < 2048) : Fits w k :=
  hk.trans_le hv.two_pow_ge_2048

private theorem meta_offEpochEnd_le {fl : FastEpochLayout} {w fr : ℕ} (hv : fl.Valid w fr) :
    fl.metaBase + offEpochEnd fl.c fl.w fl.N ≤ fr :=
  offEpochEnd_eq_epochMetaWordsWhp (w := fl.w) hv.thresh_le ▸ hv.meta_frontier

private theorem tailRing_packed_le {c w N : ℕ} (hth : whpThreshold c ≤ N) :
    packedWords (6 * numBucketsWhp N * slabSize N + 16 * numBucketsWhp N) (globalPtrBits N) w ≤
      packedWords (8 * numBucketsWhp N * slabSize N) (globalPtrBits N) w :=
  packedWords_mono (by nlinarith [sixtyFour_le_slabSize hth]) le_rfl

private theorem tailOwner_packed_le (w N : ℕ) :
    packedWords (16 * numBucketsWhp N * slabSize N) (globalPtrBits N) w ≤
      packedWords (16 * maxTailWhp N) (globalPtrBits N) w :=
  packedWords_mono (Nat.mul_assoc 16 _ _ ▸ Nat.mul_le_mul_left 16 (Nat.le_add_right _ 4)) le_rfl

/-- Any address in `fl.mp.footprint` lies in either `[metaBase + 10, metaBase + 18)` or
`[metaBase + offBktMeta, metaBase + offBTreeMeta)`. -/
theorem mp_footprint_bounds {fl : FastEpochLayout} {w fr addr : ℕ}
    (hv : fl.Valid w fr) (ha : addr ∈ fl.mp.footprint) :
    (fl.metaBase + 10 ≤ addr ∧ addr < fl.metaBase + 18) ∨
      (fl.metaBase + offBktMeta fl.c fl.w fl.N ≤ addr ∧
        addr < fl.metaBase + offBTreeMeta fl.c fl.w fl.N) := by
  have htr := tailRing_packed_le (w := fl.w) hv.thresh_le
  have hto := tailOwner_packed_le fl.w fl.N
  simp only [BlockPoolLayout.footprint, BlockPoolLayout.hdrReg, BlockPoolLayout.bktMetaReg,
    BlockPoolLayout.slabOfReg, BlockPoolLayout.tailRingReg, BlockPoolLayout.blkReg,
    BlockPoolLayout.tailOwnerReg, BlockPoolLayout.reg, BlockPoolLayout.endOf,
    BlockPoolLayout.tailRingCap, mp, epochBpMetaLayout, Set.mem_union, Set.mem_Ico] at ha
  rcases ha with ((((h | h) | h) | h) | h) | h
  · exact Or.inl h
  all_goals
    right
    wram_omega

/-- Derives `BlockPoolLayout.Valid w` for `fl.mp = epochBpMetaLayout ...`. -/
theorem mp_valid {fl : FastEpochLayout} {w fr : ℕ} (hv : fl.Valid w fr) :
    fl.mp.Valid w := by
  have hN : Fits w fl.N := hv.fits_U.of_le hv.N_le_U
  obtain ⟨hptr_w, _, _, _, _, _, _, _, _, _, h16M, hms, h8mk, h4blks, _, _⟩ :=
    largeEpoch_param_bounds hv.thresh_le hN
  have hM_pos : 1 ≤ numBucketsWhp fl.N := Nat.two_pow_pos _
  have hptr_lt : fl.N < 2 ^ globalPtrBits fl.N :=
    Nat.lt_of_succ_le (Nat.le_pow_clog Nat.one_lt_two (fl.N + 1))
  have hmf := hv.meta_offEpochEnd_le
  have htr := tailRing_packed_le (w := fl.w) hv.thresh_le
  have hto := tailOwner_packed_le fl.w fl.N
  refine ⟨hv.w_eq, hptr_w, hM_pos, sixtyFour_le_slabSize hv.thresh_le,
    (by decide : 1 ≤ 4).trans (Nat.le_add_left _ _), (by decide : 5 ≤ 16),
    (Nat.le_mul_of_pos_left _ hM_pos).trans_lt (hms.trans_lt hptr_lt),
    Nat.le_of_lt ((Nat.le_mul_of_pos_left (fl.N / slabSize fl.N + 4) (by decide)).trans_lt
      (h4blks.trans_lt hptr_lt)),
    Nat.le_of_lt (h8mk.trans_lt hptr_lt), hN.of_le h16M, hN.of_le hms, hN.of_le h4blks,
    fl.mp.hdisj_of_le ?_ ?_ ?_ ?_ ?_,
    ⟨hv.fits_frontier.of_le ?_, hv.fits_frontier.of_le ?_, hv.fits_frontier.of_le ?_,
      hv.fits_frontier.of_le ?_, hv.fits_frontier.of_le ?_, hv.fits_frontier.of_le ?_⟩⟩
  all_goals
    dsimp only [mp, epochBpMetaLayout, BlockPoolLayout.endOf, BlockPoolLayout.tailRingCap]
    first | omega | wram_omega

/-- Derives `BlockPoolSysLayout.Valid w` from `FastEpochLayout.Valid`. -/
theorem sys_valid {fl : FastEpochLayout} {w fr : ℕ} (hv : fl.Valid w fr) :
    fl.sysL.Valid w := by
  refine ⟨hv.mp_valid, hv.io_valid, Set.disjoint_left.mpr fun addr hmp hio => ?_⟩
  rcases mp_footprint_bounds hv hmp with ⟨_, h18⟩ | ⟨_, _⟩
  · exact hv.disj_fast_io addr (Or.inl ⟨by omega, h18⟩) hio
  · exact hv.disj_fast_io addr (Or.inr ⟨by wram_omega, by wram_omega⟩) hio

/-- No address in `[fl.pBase, fl.pBase + 64)` belongs to `fl.OwnsFastAddr`. -/
theorem not_ownsFast_pBase {fl : FastEpochLayout} {w fr addr : ℕ}
    (hv : fl.Valid w fr) (hlo : fl.pBase ≤ addr) (hhi : addr < fl.pBase + 64) :
    ¬fl.OwnsFastAddr addr := by
  have hp := hv.pBase_lt_meta
  rintro (h | h | h | hio)
  case inr.inr.inr => exact hv.disj_pBase_io addr hlo hhi hio
  all_goals omega

/-- The immutable epoch capacity slot `fl.metaBase` does not belong to `fl.OwnsFastAddr`. -/
theorem not_ownsFast_hdr0 {fl : FastEpochLayout} {w fr : ℕ} (hv : fl.Valid w fr) :
    ¬fl.OwnsFastAddr fl.metaBase := by
  rintro (h | h | h | hio)
  case inr.inr.inr => exact hv.disj_fast_io fl.metaBase (Or.inl ⟨le_rfl, by omega⟩) hio
  all_goals first | omega | wram_omega

/-- No address in the seed region `[metaBase + offBktHash, metaBase + offBktMeta)` belongs to
`fl.OwnsFastAddr`. -/
theorem not_ownsFast_seeds {fl : FastEpochLayout} {w fr addr : ℕ}
    (hv : fl.Valid w fr) (hlo : fl.metaBase + offBktHash ≤ addr)
    (hhi : addr < fl.metaBase + offBktMeta fl.c fl.w fl.N) :
    ¬fl.OwnsFastAddr addr := by
  rintro (h | h | h | hio)
  case inr.inr.inr => exact hv.disj_fast_io addr (Or.inr ⟨by wram_omega, by wram_omega⟩) hio
  all_goals first | omega | wram_omega

/-- Every address owned by `fl.sysL` lies within `fl.OwnsFastAddr`. -/
theorem sys_owns {fl : FastEpochLayout} {w fr addr : ℕ} (hv : fl.Valid w fr)
    (ha : addr ∈ fl.sysL.OwnsAddr) : fl.OwnsFastAddr addr := by
  rcases ha with hmp | hio
  · rcases mp_footprint_bounds hv hmp with ⟨h10, h18⟩ | ⟨hbm, hbt⟩
    · exact Or.inl ⟨by omega, h18⟩
    · exact Or.inr (Or.inr (Or.inl ⟨hbm, by wram_omega⟩))
  · exact Or.inr (Or.inr (Or.inr hio))

/-- Derives `FallbackLayout.Valid w` for `fl.fbL`. -/
theorem fb_valid {fl : FastEpochLayout} {w fr : ℕ} (hv : fl.Valid w fr) :
    fl.fbL.Valid w := by
  have hN : fl.fbL.N = fl.N := hv.nCap_eq
  have hlt := (Nat.lt_div_mul_add hv.mp_valid.K_pos (a := fl.N)).trans_le
    (by stride_omega : fl.N / slabSize fl.N * slabSize fl.N + slabSize fl.N ≤
      (fl.N / slabSize fl.N + 4) * slabSize fl.N)
  refine
    { sys_valid := hv.sys_valid
      thresh_le := hN.symm ▸ hv.thresh_le
      N_le_U := hN.symm ▸ hv.N_le_U
      M_eq := congrArg numBucketsWhp hN.symm
      K_eq := congrArg slabSize hN.symm
      N_lt_maxBlks_K := hN.symm ▸ hlt
      fits_U := hv.fits_U
      V_le_pow := hv.V_le_pow
      qBits_le := hN.symm ▸ hv.qBits_le
      vBits_eq := hv.vBits_eq
      disjoint_hdr_sys := Set.disjoint_left.mpr fun addr hh hs => by
        simp only [FallbackLayout.hdrReg, fbL, Set.mem_Ico] at hh
        rcases hs with hmp | hio
        · rcases mp_footprint_bounds hv hmp with ⟨_, _⟩ | ⟨_, _⟩
          · omega
          · wram_omega
        · exact hv.disj_fast_io addr (Or.inl ⟨hh.1, by omega⟩) hio
      disjoint_hash_sys := Set.disjoint_left.mpr fun addr hb hs => by
        simp only [FallbackLayout.bktHashReg, FallbackLayout.N, fbL, sysL, mp,
          epochBpMetaLayout, hv.nCap_eq, Set.mem_Ico] at hb
        exact hv.not_ownsFast_seeds hb.1 (by wram_omega) (hv.sys_owns hs)
      disjoint_hdr_hash := Set.disjoint_left.mpr fun _ h1 h2 => by
        simp only [FallbackLayout.hdrReg, FallbackLayout.bktHashReg, fbL, Set.mem_Ico] at h1 h2
        wram_omega }

/-- Derives `BTreeEpochLayout.Valid fl.w` for `fl.btL` via `valid_epochBTreeLayout`. -/
theorem bt_valid {fl : FastEpochLayout} {w fr : ℕ} (hv : fl.Valid w fr) :
    fl.btL.Valid fl.w := by
  have hmf := hv.meta_offEpochEnd_le
  exact valid_epochBTreeLayout (c := fl.c) (w := fl.w) (N := fl.N) hv.thresh_le
    (hv.w_eq ▸ hv.fits_U.of_le hv.N_le_U) (by wram_omega) (by wram_omega) (by wram_omega)
    ((hv.w_eq ▸ hv.fits_frontier).of_le (by wram_omega))

/-- Derives `EpochTrieLayout.Valid` for `fl.trieL`, giving `BufRt.Valid` and disjointness. -/
theorem trie_valid {fl : FastEpochLayout} {w fr : ℕ} (hv : fl.Valid w fr) :
    fl.trieL.Valid := by
  have hmf := hv.meta_offEpochEnd_le
  dsimp only [trieL, epochTrieLayout]
  refine ⟨hv.thresh_le, hv.w_eq ▸ hv.fits_U.of_le hv.N_le_U, (by decide : [32, 33, 34, 35].Nodup),
    fun _ hh => ?_, ?_, ?_, ?_, ?_, ?_, (hv.w_eq ▸ hv.fits_frontier).of_le ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
    rcases hh with rfl | rfl | rfl | rfl <;> wram_omega
  all_goals
    dsimp only [EpochTrieLayout.childWords, EpochTrieLayout.metaWords,
      EpochTrieLayout.itemsWords, EpochTrieLayout.endAddr]
    wram_omega

/-- Derives `(fl.trieL.toBufRt role).Valid w` from `FastEpochLayout.Valid`. -/
theorem trie_valid_w {fl : FastEpochLayout} {w fr : ℕ} (hv : fl.Valid w fr) (role : ℕ) :
    (fl.trieL.toBufRt role).Valid w :=
  hv.w_eq ▸ EpochTrieLayout.toBufRt_valid hv.trie_valid role

/-- Parameter and frontier bounds for both `FeistelHashLayout` seeds (`bktHash` and `fpHash`). -/
theorem hash_bounds {fl : FastEpochLayout} {w fr : ℕ} (hv : fl.Valid w fr) :
    0 < w0Whp fl.U ∧ w0Whp fl.U ≤ w ∧
    bCharWhp fl.N < w ∧ bWhp fl.N < w ∧ fpBitsWhp fl.N < w ∧
    dTabWhp fl.c < 2 ^ w ∧ cTabWhp fl.c + 1 < 2 ^ w ∧
    BitPackedDoubleTabulation.topEntries (cTabWhp fl.c) (dTabWhp fl.c) (bCharWhp fl.N) < 2 ^ w ∧
    BitPackedDoubleTabulation.botEntries (dTabWhp fl.c) (bCharWhp fl.N) < 2 ^ w ∧
    fl.bktHashBase + BitPackedDoubleTabulation.space fl.w (cTabWhp fl.c) (dTabWhp fl.c)
      (bCharWhp fl.N) (bWhp fl.N) ≤ fr ∧
    fl.fpHashBase + BitPackedDoubleTabulation.space fl.w (cTabWhp fl.c) (dTabWhp fl.c)
      (bCharWhp fl.N) (fpBitsWhp fl.N) ≤ fr := by
  have hN_lt : fl.N < 2 ^ w := hv.fits_U.of_le hv.N_le_U
  obtain ⟨_, _, hbc_w, hbw_w, hfp_w, _, _, _, htop_le, hbot_le, _⟩ :=
    largeEpoch_param_bounds hv.thresh_le hN_lt
  have hbc1 : 1 ≤ 2 ^ bCharWhp fl.N := Nat.one_le_two_pow
  have hd_pos : 1 ≤ dTabWhp fl.c := by
    have := le_qTabWhp fl.c
    unfold dTabWhp
    nlinarith
  have hc1_le : cTabWhp fl.c + 1 ≤
      BitPackedDoubleTabulation.topEntries (cTabWhp fl.c) (dTabWhp fl.c) (bCharWhp fl.N) :=
    (Nat.le_mul_of_pos_right _ hd_pos).trans (Nat.le_mul_of_pos_right _ hbc1)
  have hd_le : dTabWhp fl.c ≤
      BitPackedDoubleTabulation.botEntries (dTabWhp fl.c) (bCharWhp fl.N) :=
    Nat.le_mul_of_pos_right _ hbc1
  have hmf := hv.meta_offEpochEnd_le
  refine ⟨w0Whp_pos fl.U, w0Whp_le_w hv.io_valid.hw hv.fits_U.le, hbc_w, hbw_w, hfp_w,
    (hd_le.trans hbot_le).trans_lt hN_lt, (hc1_le.trans htop_le).trans_lt hN_lt,
    htop_le.trans_lt hN_lt, hbot_le.trans_lt hN_lt, by wram_omega, by wram_omega⟩

end Valid

/-- Every address owned by `fl.trieL.toBufRt role` lies in either the `BufRt` header slice
`[metaBase + 32, metaBase + 36)` or the trie storage slice
`[metaBase + offTrieChild fl.c fl.w fl.N 0, metaBase + offPageDir fl.c fl.w fl.N)`. -/
theorem trie_owned_bounds (fl : FastEpochLayout) (role addr : ℕ)
    (ha : addr ∈ (fl.trieL.toBufRt role).ownedSet) :
    (fl.metaBase + 32 ≤ addr ∧ addr < fl.metaBase + 36) ∨
      (fl.metaBase + offTrieChild fl.c fl.w fl.N 0 ≤ addr ∧
        addr < fl.metaBase + offPageDir fl.c fl.w fl.N) := by
  simp only [BufRt.ownedSet, BufRt.hdrSet, BufRt.childSet, BufRt.metaSet, BufRt.itemsSet,
    BufRt.seg, BufRt.childEntries, BufRt.metaEntries, BufRt.itemsEntries,
    EpochTrieLayout.toBufRt, FastEpochLayout.trieL, epochTrieLayout, Set.mem_union,
    Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_Ico] at ha
  split_ifs at ha
  all_goals
    rcases ha with ((ha | ha) | ha) | ha
    · rcases ha with rfl | rfl <;> exact Or.inl ⟨by omega, by omega⟩
    all_goals
      dsimp only [offTrieItem, offTrieNode, offTrieChild] at ha
      exact Or.inr ⟨by wram_omega, by wram_omega⟩

/-- Every address owned by `fl.trieL.toBufRt role` lies within `fl.OwnsFastAddr`. -/
theorem trie_owns (fl : FastEpochLayout) (role addr : ℕ)
    (ha : addr ∈ (fl.trieL.toBufRt role).ownedSet) : fl.OwnsFastAddr addr :=
  (fl.trie_owned_bounds role addr ha).elim (fun h => Or.inr (Or.inl h))
    fun h => Or.inr (Or.inr (Or.inl ⟨by wram_omega, h.2⟩))

end FastEpochLayout

/-- Frontier bound for `(fl.trieL.toBufRt role)` derived from `fl.Valid w fr`. -/
theorem trie_inFrontier {fl : FastEpochLayout} {w fr : ℕ}
    (hv : fl.Valid w fr) (role : ℕ) : (fl.trieL.toBufRt role).inFrontier fr := by
  have hmf := hv.meta_offEpochEnd_le
  refine (EpochTrieLayout.toBufRt_endAddr_le
    (L := fl.trieL) (Nat.le_of_add_right_le hv.trie_valid.hi0_le_i1) role).trans ?_
  dsimp only [EpochTrieLayout.endAddr, EpochTrieLayout.itemsWords, FastEpochLayout.trieL,
    epochTrieLayout]
  wram_omega

/-- Runtime readiness invariant for `RealizesBounded .exact` on `FastEpoch` programs: combines
`fl.Valid w s.frontier`, `fl.ParamTable s.mem`, and valid Stage-1 odd-multiplier bounds at both
seed base addresses. Preserved across any transition keeping `frontier` fixed that agrees outside
`OwnsFastAddr` (mutations confined inside `OwnsFastAddr`). -/
@[expose] def FastLayoutReady (w : ℕ) (fl : FastEpochLayout) (s : Memory.State) : Prop :=
  fl.Valid w s.frontier ∧
  fl.ParamTable s.mem ∧
  s.mem fl.bktHashBase < 2 ^ (w0Whp fl.U - 1) ∧
  s.mem fl.fpHashBase < 2 ^ (w0Whp fl.U - 1)

/-- Frame preservation for `FastLayoutReady` under `Memory.Modifies S s s'` when
`S ⊆ fl.OwnsFastAddr` and `s'.frontier = s.frontier`. -/
theorem FastLayoutReady.of_modifies {w : ℕ} {fl : FastEpochLayout} {S : Set ℕ}
    {s s' : Memory.State} (hr : FastLayoutReady w fl s) (hfr : s'.frontier = s.frontier)
    (hS : ∀ a ∈ S, fl.OwnsFastAddr a) (hm : Memory.Modifies S s s') :
    FastLayoutReady w fl s' := by
  obtain ⟨hv, hpt, hbkt, hfp⟩ := hr
  have hmf := hv.meta_offEpochEnd_le
  have hp_fr := hv.pBase_lt_meta.trans (le_trans (Nat.le_add_right _ _) hv.meta_frontier)
  have hsp_bkt := BitPackedDoubleTabulation.space_pos fl.w (cTabWhp fl.c) (dTabWhp fl.c)
    (bCharWhp fl.N) (bWhp fl.N)
  have hsp_fp := BitPackedDoubleTabulation.space_pos fl.w (cTabWhp fl.c) (dTabWhp fl.c)
    (bCharWhp fl.N) (fpBitsWhp fl.N)
  have hout : ∀ a < s.frontier, ¬fl.OwnsFastAddr a → s'.mem a = s.mem a := fun a ha hnot =>
    hm.2 a ha fun haS => hnot (hS a haS)
  refine ⟨hfr.symm ▸ hv,
    hpt.congr fun a h1 h2 => hout a (by omega) (hv.not_ownsFast_pBase h1 h2),
    (hout fl.bktHashBase (by wram_omega) (hv.not_ownsFast_seeds (by wram_omega) (by wram_omega))) ▸
      hbkt,
    (hout fl.fpHashBase (by wram_omega) (hv.not_ownsFast_seeds (by wram_omega) (by wram_omega))) ▸
      hfp⟩

/-- Frame preservation for `FastLayoutReady` under any state transition that keeps `frontier`
fixed and agrees outside `fl.OwnsFastAddr`. -/
theorem FastLayoutReady.of_frame {w : ℕ} {fl : FastEpochLayout} {s s' : Memory.State}
    (hr : FastLayoutReady w fl s) (hfr : s'.frontier = s.frontier)
    (hout : ∀ addr, ¬fl.OwnsFastAddr addr → s'.mem addr = s.mem addr) :
    FastLayoutReady w fl s' :=
  FastLayoutReady.of_modifies (S := {a | fl.OwnsFastAddr a}) hr hfr (fun _ ha => ha)
    ⟨hfr.symm.le, fun a _ ha => hout a ha⟩

/-- Uniform `RealizesBounded` precondition parameterized solely by `(w, pBase, s)`. -/
@[expose] def FastProgPre (w pBase : ℕ) (s : Memory.State) : Prop :=
  ∃ fl : FastEpochLayout, fl.pBase = pBase ∧ FastLayoutReady w fl s

/-- Uniform `pBase` bounds projected from `FastProgPre`. -/
theorem FastProgPre.pBase_bound {w pBase : ℕ} {s : Memory.State} (h : FastProgPre w pBase s) :
    11 ≤ w ∧ pBase + 64 ≤ s.frontier := by
  obtain ⟨fl, rfl, hv, _, _, _⟩ := h
  exact ⟨hv.w_ge_eleven, hv.pBase_lt_meta.trans (le_trans (Nat.le_add_right _ _) hv.meta_frontier)⟩

/-! ## Section 4: Concrete Layout & Sub-Layout Non-Vacuity Witness -/

/-- Construct a concrete well-formed, ready, zeroed-region `FastEpochLayout` witness with
`pBase = 0`, `metaBase = 64`, `io.usePaged = 0`, and `io.StateInvWithSlack s₀.mem 0 0`. -/
theorem FastEpochLayout.exists_ready_wellFormed_witness :
    ∃ (w : ℕ) (fl : FastEpochLayout) (s₀ : Memory.State),
      fl.pBase = 0 ∧ fl.metaBase = 64 ∧ fl.io.usePaged = 0 ∧
      Memory.WellFormed w s₀ ∧ FastLayoutReady w fl s₀ ∧
      (∀ a, 64 ≤ a → s₀.mem a = 0) ∧ fl.io.StateInvWithSlack s₀.mem 0 0 := by
  let N := whpThreshold 1
  let qB := quotBitsWhp N N
  let frBd := 64 + ((60000 * N * Dynamic.logLogFactor N) + 121) + (N * (qB + valBits 2) + 3)
  let mkFl (w : ℕ) : FastEpochLayout :=
    ⟨1, N, 2, w, N, 64, 0, ⟨0, 0, ⟨w, qB, valBits 2, 0, 0, 0, N, 0, 0, 0, 0,
      64 + epochMetaWordsWhp 1 w N⟩⟩⟩
  let pLo (k : ℕ) := if k = 2 then 0 else (mkFl 0).paramWord k
  let w := max (frBd + 1) ((Finset.range 29).sup pLo + 1)
  let fl := mkFl w
  let frW := 64 + epochMetaWordsWhp 1 w N + packedWords N (qB + valBits 2) w
  have hfr_w : frBd < w := Nat.lt_of_succ_le (le_max_left _ _)
  have hceil (A : ℕ) : (A + w - 1) / w ≤ A + 1 :=
    Nat.div_le_of_le_mul (Nat.sub_le_of_le_add (by nlinarith))
  have ⟨hfrW_lt, hN_lt_w⟩ : frW < w ∧ N < w := by
    have := (epochMetaWordsWhp_le_bits 1 w N).trans (Nat.add_le_add_right (hceil _) 120)
    have : packedWords N (qB + valBits 2) w ≤ _ := Nat.add_le_add_right (hceil _) 2
    have := Nat.mul_le_mul_left (60000 * N) (Dynamic.one_le_logLogFactor N)
    exact ⟨by omega, by omega⟩
  have ⟨hwN, hvB⟩ : N < 2 ^ w ∧ valBits 2 ≤ 1 := ⟨hN_lt_w.trans Nat.lt_two_pow_self, by decide⟩
  have hqb_w : qB ≤ w := ((Nat.sub_le (Nat.clog 2 N) (bWhp N)).trans
    (Nat.clog_mono_right 2 (Nat.le_succ N))).trans (globalPtrBits_le_w le_rfl hwN)
  have hend := offEpochEnd_eq_epochMetaWordsWhp (c := 1) (w := w) (N := N) le_rfl
  have ⟨h64_end, h64_18, h64_pd⟩ : 64 + offEpochEnd 1 w N ≤ w ∧
      64 + 18 ≤ 64 + offEpochEnd 1 w N ∧ 64 + offPageDir 1 w N ≤ 64 + offEpochEnd 1 w N :=
    ⟨by omega, by wram_omega, by wram_omega⟩
  have hdisj : ∀ a < 64 + offEpochEnd 1 w N, a ∉ fl.io.ownedSet := fun a h m => by
    simp only [SlotIoLayout.ownedSet, PageArenaLayout.itemSet, fl, mkFl, ↓reduceIte,
      Set.mem_Ico] at m
    omega
  have hv : fl.Valid w frW :=
    ⟨le_rfl, le_rfl, hwN, Nat.zero_lt_two, rfl, le_rfl, Nat.le_add_right _ _,
      hfrW_lt.trans Nat.lt_two_pow_self,
      ⟨by omega, rfl, hqb_w, hvB.trans (by omega), fun _ h => absurd rfl h,
        fun h => absurd rfl h⟩,
      le_rfl, rfl, le_rfl, rfl, rfl,
      fun _ _ h => hdisj _ (Nat.lt_of_lt_of_le h (Nat.le_add_right _ _)),
      fun _ h => hdisj _ (h.elim (fun h => h.2.trans_le h64_18) fun h => h.2.trans_le h64_pd)⟩
  let s₀ : Memory.State := ⟨fun a => if a < 64 then fl.paramWord a else 0, frW⟩
  have hm0 {a} (ha : 64 ≤ a) : s₀.mem a = 0 := by simp only [s₀, Nat.not_lt.mpr ha, ↓reduceIte]
  have hdt : BitPackedDoubleTabulation.offBot w (cTabWhp 1) (dTabWhp 1) (bCharWhp N) ≤
      offFpHash 1 w N := (Nat.le_add_right _ _).trans (Nat.le_add_left _ _)
  have hparam_le : ∀ k < 64, fl.paramWord k ≤ w := fun k hk => by
    have hle : k < 29 → k ≠ 2 → (mkFl 0).paramWord k ≤ w := fun h29 h2 => by
      simpa only [pLo, h2, ↓reduceIte] using (Finset.le_sup (f := pLo)
        (Finset.mem_range.mpr h29)).trans (Nat.le_of_succ_le (le_max_right _ _))
    dsimp only [fl, mkFl] at hle ⊢
    clear_value N qB frBd w frW
    interval_cases k
    all_goals
      dsimp only [FastEpochLayout.paramWord] at hle ⊢
      simp only [FastEpochLayout.dtOffBot] at hle ⊢
      first | omega | wram_omega
  exact ⟨w, fl, s₀, rfl, rfl, rfl,
    ⟨hv.fits_frontier, fun a => if ha : a < 64 then
      by simpa only [Fits, s₀, ha, ↓reduceIte] using (hparam_le a ha).trans_lt Nat.lt_two_pow_self
      else by simpa only [Fits, s₀, ha, ↓reduceIte] using Nat.two_pow_pos w⟩,
    ⟨hv, fun k hk => by simp only [s₀, fl, mkFl, Nat.zero_add, hk, ↓reduceIte],
      hm0 (Nat.le_add_right 64 _) ▸ Nat.two_pow_pos _,
      hm0 (Nat.le_add_right 64 _) ▸ Nat.two_pow_pos _⟩,
    fun _ => hm0, by simp only [SlotIoLayout.StateInvWithSlack, fl, mkFl, ↓reduceIte, Nat.zero_le]⟩

/-- Construct a concrete `FastEpochLayout.Valid` witness with `pBase = 0`, `metaBase = 64`,
non-paged slot I/O (`usePaged = 0`), and `64 ≤ bktHashBase, fpHashBase`. -/
theorem FastEpochLayout.exists_valid_witness :
    ∃ (w : ℕ) (fl : FastEpochLayout) (frW : ℕ),
      fl.pBase = 0 ∧ fl.metaBase = 64 ∧ fl.io.usePaged = 0 ∧
      64 ≤ fl.bktHashBase ∧ 64 ≤ fl.fpHashBase ∧ fl.Valid w frW := by
  obtain ⟨w, fl, s₀, hp, hmb, hup, _, hr, _, _⟩ := FastEpochLayout.exists_ready_wellFormed_witness
  exact ⟨w, fl, s₀.frontier, hp, hmb, hup, by wram_omega, by wram_omega, hr.1⟩

private example :
    ∃ (w : ℕ) (fl : FastEpochLayout) (s : Memory.State),
      FastProgPre w fl.pBase s ∧
      fl.sysL.Valid w ∧ fl.fbL.Valid w ∧ fl.btL.Valid fl.w ∧ fl.trieL.Valid ∧
      (fl.trieL.toBufRt 0).Valid w ∧ (fl.trieL.toBufRt 1).Valid w ∧
      Disjoint (fl.trieL.toBufRt 0).ownedSet (fl.trieL.toBufRt 1).ownedSet := by
  obtain ⟨w, fl, s, _, _, _, _, hr, _, _⟩ := FastEpochLayout.exists_ready_wellFormed_witness
  have hv := hr.1
  exact ⟨w, fl, s, ⟨fl, rfl, hr⟩, hv.sys_valid, hv.fb_valid, hv.bt_valid, hv.trie_valid,
    hv.trie_valid_w 0, hv.trie_valid_w 1,
    EpochTrieLayout.toBufRt_disjoint hv.trie_valid (by decide) (by decide) (by decide)⟩

end Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp

end
