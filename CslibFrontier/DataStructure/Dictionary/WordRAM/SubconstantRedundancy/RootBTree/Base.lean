/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpSwarProg
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop

/-!
# Bitstream-Backed SWAR B+-Tree Base Operations on the Word RAM

Intermediate Word-RAM realization step toward `#5349` ([LiLiangYuZhou2024];
[arXiv:2310.20536v1, Sections 5.2, 5.3, and 5.6](https://arxiv.org/html/2310.20536v1#S5)).
Compiles the bounded-height top-down SWAR B+-tree primitives of
`CslibFrontier.DataStructure.Dictionary.SuccinctWhpSwarBTree` (`hMaxBTree = 42`) inside a unified
bitstream (`BTreeSliceEnv`, `extractBTreeSlice`, `BTreeEnvValid`, `BTreeSliceRep`) into
parameter-free (`¬ReadsWidth`) `Memory.Prog` subroutines certified with `Memory.FramedTriple` and
`Realizes .exact`: node I/O (`readBTreeNodeGenProg`, `writeBTreeNodeGenProg`), slice reset
(`btreeResetGenProg`), bounded root-to-leaf descent (`descendToLeafLoopProg`), exact lookup
(`btreeLookupGenProg`), lazy leaf deletion (`btreeDeleteGenProg`), and in-place value update
(`btreeUpdateGenProg`), leaving insertion, proactive splitting, and root-table integration under
`#5349`. Unlike the word-aligned B+-tree nodes of `ResizableSuccinctWhp.LargeBTreeProg` and
`SuccinctWhpSwarProg`, `RootBTree` packs slices and nodes at arbitrary bitstream offset
`sliceBitOff` over `Bitstream.readBitsAt` / `writeBitsAt` for subconstant-redundancy shared root
layouts.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootBTree.BTreeSliceEnv`,
  `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootBTree.BTreeSliceEnv.writeRegion`
  : 7-word bitstream B+-tree slice descriptor and enclosing write region.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootBTree.btreeKeysBits`,
  `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootBTree.btreeValsBits`,
  `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootBTree.btreeNodeBits`,
  `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootBTree.btreeSliceBits`,
  `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootBTree.btreeNodeOff`,
  `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootBTree.btreeNodeKeysOff`,
  `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootBTree.btreeNodeValsOff`:
  bit widths and bit offsets within a bitstream slice.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootBTree.extractBTreeNode`,
  `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootBTree.extractBTreeSlice`,
  `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootBTree.BTreeEnvValid`,
  `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootBTree.BTreeSliceRep`:
  pure node/slice extraction, parameter and frontier validity structure, and height-bounded
  partial-map representation invariant.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootBTree.readBTreeNodeGenProg`,
  `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootBTree.writeBTreeNodeGenProg`,
  `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootBTree.BTreeNodePre`,
  `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootBTree.btreeResetGenProg`,
  `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootBTree.BTreeResetPre`,
  `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootBTree.descendToLeafLoopProg`,
  `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootBTree.DescendToLeafLoopPre`:
  node I/O, empty-slice reset, and bounded descent programs and safety domains.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootBTree.btreeLookupGenProg`,
  `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootBTree.BTreeQueryPre`,
  `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootBTree.btreeDeleteGenProg`,
  `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootBTree.btreeUpdateGenProg`,
  `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootBTree.BTreeUpdatePre`:
  `O(1)` worst-case lookup, lazy deletion, and value-update programs and preconditions.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootBTree.extractBTreeSlice_congr`:
  slice region congruence for arbitrary shared bitstream slices.
* `RootBTree.readBTreeNodeGenProg_framedTriple`, `RootBTree.realizes_readBTreeNodeGen`,
  `RootBTree.writeBTreeNodeGenProg_framedTriple`, `RootBTree.realizes_writeBTreeNodeGen`: framed
  specifications and `Realizes .exact` certificates for bitstream node I/O.
* `RootBTree.btreeResetGenProg_framedTriple`, `RootBTree.realizes_btreeResetGen`,
  `RootBTree.descendToLeafLoopProg_framedTriple`, `RootBTree.realizes_descendToLeafLoop`: reset
  (`cost = 8`) and iterative descent (`cost ≤ 6 * fuel`) framed triples and certificates.
* `RootBTree.btreeLookupGenProg_framedTriple`, `RootBTree.realizes_btreeLookupGen`,
  `RootBTree.btreeDeleteGenProg_framedTriple`, `RootBTree.realizes_btreeDeleteGen`,
  `RootBTree.btreeUpdateGenProg_framedTriple`, `RootBTree.realizes_btreeUpdateGen`: exact lookup
  (`cost ≤ 262`), deletion (`cost ≤ 274`), and value update (`cost ≤ 274`) certificates preserving
  `BTreeSliceRep`.

## Implementation notes

* `BTreeEnvValid.two_fits`, `BTreeEnvValid.keysBits_lt`, `BTreeEnvValid.slice_header_fits`,
  `slice_header_lt_totalBits`, `disjoint_slice_imp_disjoint_node`,
  `nodeValsOff_lt`, `nodeKeysOff_lt`, `nodeOff_lt`, `node_meta_bitAccess`,
  `node_keys_bitAccess`, `node_vals_bitAccess`, `node_field_fits`,
  `clientState_writeBTreeNodeGenProg_frontier`, and `writeBitsAt_ft_bind` expose the bitstream
  geometry, word-fit, `BitAccessPre`, frontier-preservation, and sequential write-bind obligations
  shared with downstream `RootBTree` modules.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
* [M. A. Bender, M. Farach-Colton, J. Kuszmaul, W. Kuszmaul,
  *Modern Hashing Made Simple*, Section 4][BenderFarachColtonKuszmaulKuszmaul2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootBTree

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.WordRAM.Realization.WordEncoding (encode)
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.SuccinctWhp
open Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream

/-! ## Section 1: Bitstream B+-tree slice layout, extraction, and validity -/

/-- Runtime 7-word descriptor for a bitstream-backed SWAR `BTreeSlice`. -/
structure BTreeSliceEnv where
  /-- Machine word width `w`. -/
  w : ℕ
  /-- Base word address of the enclosing bitstream. -/
  streamBase : ℕ
  /-- Starting bit offset of `alloc` (`root` and the slice nodes follow contiguously). -/
  sliceBitOff : ℕ
  /-- Fingerprint bit width `fpBits` (`W_key = fpBits + 2`). -/
  fpBits : ℕ
  /-- Value / child-index lane bit width `W_val`. -/
  valLaneBits : ℕ
  /-- Node metadata bit width `nodeMetaBits` (`4 * tMin ≤ 2 ^ nodeMetaBits`). -/
  nodeMetaBits : ℕ
  /-- Minimum degree parameter `tMin` (`3 ≤ tMin`). -/
  tMin : ℕ
  deriving DecidableEq

/-- Faithful 7-word embedding for `WordEncoding BTreeSliceEnv`. -/
word_enc_structure encBTreeSliceEnv : BTreeSliceEnv where
  w : wordWords, streamBase : wordWords, sliceBitOff : wordWords,
  fpBits : wordWords, valLaneBits : wordWords, nodeMetaBits : wordWords, tMin : wordWords

instance : WordEncoding BTreeSliceEnv := ⟨7, encBTreeSliceEnv⟩

/-- Packed `keysWord` bit width `2 * tMin * (fpBits + 2)` of one `BTreeNode`. -/
@[expose, wram_arith] def btreeKeysBits (e : BTreeSliceEnv) : ℕ :=
  2 * e.tMin * (e.fpBits + 2)

/-- Packed `valsWord` bit width `2 * tMin * valLaneBits` of one `BTreeNode`. -/
@[expose, wram_arith] def btreeValsBits (e : BTreeSliceEnv) : ℕ :=
  2 * e.tMin * e.valLaneBits

/-- Total bit width `nodeMetaBits + btreeKeysBits e + btreeValsBits e` of one `BTreeNode`. -/
@[expose, wram_arith] def btreeNodeBits (e : BTreeSliceEnv) : ℕ :=
  e.nodeMetaBits + btreeKeysBits e + btreeValsBits e

/-- Total bitstream width `2 * valLaneBits + nSlice * btreeNodeBits e` of an `nSlice`-node
`BTreeSlice`. -/
@[expose, wram_arith] def btreeSliceBits (e : BTreeSliceEnv) (nSlice : ℕ) : ℕ :=
  2 * e.valLaneBits + nSlice * btreeNodeBits e

/-- Starting bit offset of node `v` inside `e`. -/
@[expose, wram_arith] def btreeNodeOff (e : BTreeSliceEnv) (v : ℕ) : ℕ :=
  e.sliceBitOff + 2 * e.valLaneBits + v * btreeNodeBits e

/-- Starting bit offset of `keysWord` of node `v` inside `e`. -/
@[expose, wram_arith] def btreeNodeKeysOff (e : BTreeSliceEnv) (v : ℕ) : ℕ :=
  btreeNodeOff e v + e.nodeMetaBits

/-- Starting bit offset of `valsWord` of node `v` inside `e`. -/
@[expose, wram_arith] def btreeNodeValsOff (e : BTreeSliceEnv) (v : ℕ) : ℕ :=
  btreeNodeOff e v + e.nodeMetaBits + btreeKeysBits e

/-- Word region covered by writes into a `totalBits`-bit `packedWords` stream at `e.streamBase`. -/
@[expose, region_simps] def BTreeSliceEnv.writeRegion (e : BTreeSliceEnv) (totalBits : ℕ) :
    Set ℕ :=
  Set.Ico e.streamBase (e.streamBase + packedWords totalBits 1 e.w)

/-- Pure extraction of node `v` from memory `mem`. -/
@[expose] def extractBTreeNode (e : BTreeSliceEnv) (mem : ℕ → ℕ) (v : ℕ) : BTreeNode where
  metaWord := readBitsAt e.streamBase (btreeNodeOff e v) e.nodeMetaBits e.w mem
  keysWord := readBitsAt e.streamBase (btreeNodeKeysOff e v) (btreeKeysBits e) e.w mem
  valsWord := readBitsAt e.streamBase (btreeNodeValsOff e v) (btreeValsBits e) e.w mem

/-- Pure extraction of the bounded-capacity (`nSlice`) `BTreeSlice` stored at `e.sliceBitOff`. -/
@[expose] def extractBTreeSlice (e : BTreeSliceEnv) (nSlice : ℕ) (mem : ℕ → ℕ) : BTreeSlice where
  alloc := readBitsAt e.streamBase e.sliceBitOff e.valLaneBits e.w mem
  root := readBitsAt e.streamBase (e.sliceBitOff + e.valLaneBits) e.valLaneBits e.w mem
  nodes := fun v => if v < nSlice then extractBTreeNode e mem v else ⟨0, 0, 0⟩

/-- `extractBTreeSlice` depends only on `readBitsAt` values inside
`[e.sliceBitOff, e.sliceBitOff + btreeSliceBits e nSlice)`. -/
theorem extractBTreeSlice_congr {e : BTreeSliceEnv} {nSlice : ℕ} {mem mem' : ℕ → ℕ}
    (heq : ∀ off width, e.sliceBitOff ≤ off →
      off + width ≤ e.sliceBitOff + btreeSliceBits e nSlice →
      readBitsAt e.streamBase off width e.w mem' =
        readBitsAt e.streamBase off width e.w mem) :
    extractBTreeSlice e nSlice mem' = extractBTreeSlice e nSlice mem := by
  refine BTreeSlice.ext (heq _ _ le_rfl (by wram_omega))
    (heq _ _ (Nat.le_add_right _ _) (by wram_omega)) fun v => ?_
  dsimp only [extractBTreeSlice]
  split_ifs with hv
  · have hmul : v * btreeNodeBits e + btreeNodeBits e ≤ nSlice * btreeNodeBits e :=
      Nat.succ_mul v _ ▸ Nat.mul_le_mul_right _ hv
    dsimp only [extractBTreeNode]
    congr 1 <;> exact heq _ _ (by wram_omega) (by wram_omega)
  · rfl

/-- Environment, bit-width, and frontier validity for an `nSlice`-node `BTreeSliceEnv` inside a
`totalBits`-bit `packedWords` stream at word width `w`. -/
structure BTreeEnvValid (w totalBits nSlice : ℕ) (e : BTreeSliceEnv)
    (s : Memory.State) : Prop where
  /-- Enclosing machine word width matches `e.w`. -/
  w_eq : w = e.w
  /-- Minimum degree parameter `tMin` is at least `3`. -/
  tMin_ge : 3 ≤ e.tMin
  /-- Slice node capacity is positive (`1 ≤ nSlice`). -/
  nSlice_pos : 1 ≤ nSlice
  /-- Node metadata field accommodates `4 * tMin` states. -/
  four_tMin_le_pow : 4 * e.tMin ≤ 2 ^ e.nodeMetaBits
  /-- SWAR capacity `2 * tMin` fits in the `(fpBits + 2)`-bit key lane. -/
  two_tMin_lt_pow : 2 * e.tMin < 2 ^ (e.fpBits + 2)
  /-- Slice capacity `nSlice` fits in a `valLaneBits`-bit value/child lane. -/
  nSlice_lt_pow : nSlice < 2 ^ e.valLaneBits
  /-- Metadata width fits in one machine word. -/
  nodeMetaBits_le : e.nodeMetaBits ≤ w
  /-- Double `keysWord` width fits in one machine word for SWAR operations. -/
  two_keysBits_le : 2 * (2 * e.tMin) * (e.fpBits + 2) ≤ w
  /-- Double `valsWord` width fits in one machine word (`2 * tMin` value lanes < `w`). -/
  two_valsBits_lt : 2 * e.tMin * e.valLaneBits < w
  /-- Slice bit range lies inside `[0, totalBits)`. -/
  sliceEnd_le_totalBits : e.sliceBitOff + btreeSliceBits e nSlice ≤ totalBits
  /-- Slice end bit offset fits in a `w`-bit word. -/
  sliceEnd_lt_pow : e.sliceBitOff + btreeSliceBits e nSlice < 2 ^ w
  /-- Padded `packedWords` stream fits below `s.frontier`. -/
  frontier_le : e.streamBase + packedWords totalBits 1 w ≤ s.frontier

namespace BTreeEnvValid

variable {w totalBits nSlice : ℕ} {e : BTreeSliceEnv} {s : Memory.State}

/-- Transport `BTreeEnvValid` along a non-decreasing memory frontier (`s.frontier ≤ t.frontier`). -/
theorem of_frontier (hv : BTreeEnvValid w totalBits nSlice e s) {t : Memory.State}
    (hfr : s.frontier ≤ t.frontier) : BTreeEnvValid w totalBits nSlice e t :=
  { hv with frontier_le := hv.frontier_le.trans hfr }

/-- Positive fingerprint width (`1 ≤ e.fpBits`) derived from `two_tMin_lt_pow` and `tMin_ge`. -/
theorem fpBits_pos (hv : BTreeEnvValid w totalBits nSlice e s) : 1 ≤ e.fpBits :=
  Nat.pos_of_ne_zero fun h0 => Nat.not_lt.mpr
    ((by decide : 2 ^ (0 + 2) ≤ 2 * 3).trans (Nat.mul_le_mul_left 2 hv.tMin_ge))
    (h0 ▸ hv.two_tMin_lt_pow)

/-- Positive value/child lane width (`1 ≤ e.valLaneBits`) derived from `nSlice_lt_pow`. -/
theorem valLaneBits_pos (hv : BTreeEnvValid w totalBits nSlice e s) : 1 ≤ e.valLaneBits :=
  Nat.pos_of_ne_zero fun h0 =>
    absurd (h0 ▸ hv.nSlice_lt_pow : nSlice < 2 ^ 0) (Nat.not_lt.mpr hv.nSlice_pos)

/-- Positive node metadata width (`1 ≤ e.nodeMetaBits`) derived from `four_tMin_le_pow`. -/
theorem nodeMetaBits_pos (hv : BTreeEnvValid w totalBits nSlice e s) : 1 ≤ e.nodeMetaBits :=
  Nat.pos_of_ne_zero fun h0 => Nat.not_le.mpr
    ((by decide : 2 ^ 0 < 4 * 3).trans_le (Nat.mul_le_mul_left 4 hv.tMin_ge))
    (h0 ▸ hv.four_tMin_le_pow)

/-- Minimum machine word width (`36 ≤ w`) derived from `two_keysBits_le`, `tMin_ge`, and
`fpBits_pos`. -/
theorem w_ge (hv : BTreeEnvValid w totalBits nSlice e s) : 36 ≤ w :=
  (Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left 2 hv.tMin_ge))
    (Nat.add_le_add_right hv.fpBits_pos 2)).trans hv.two_keysBits_le

/-- Positive machine word width (`0 < w`). -/
theorem w_pos (hv : BTreeEnvValid w totalBits nSlice e s) : 0 < w :=
  Nat.lt_of_lt_of_le (by decide) hv.w_ge

/-- Packed `keysWord` width fits in `w`. -/
theorem keysBits_le (hv : BTreeEnvValid w totalBits nSlice e s) : btreeKeysBits e ≤ w :=
  (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ Nat.two_pos)).trans hv.two_keysBits_le

/-- Packed `valsWord` width is strictly less than `w`. -/
theorem valsBits_lt (hv : BTreeEnvValid w totalBits nSlice e s) : btreeValsBits e < w :=
  hv.two_valsBits_lt

/-- Value lane width `e.valLaneBits` is strictly less than `w`. -/
theorem valLaneBits_lt (hv : BTreeEnvValid w totalBits nSlice e s) : e.valLaneBits < w :=
  (Nat.le_mul_of_pos_left _ (Nat.mul_pos Nat.two_pos (Nat.zero_lt_of_lt hv.tMin_ge))).trans_lt
    hv.two_valsBits_lt

/-- Value lane width fits in `w`. -/
theorem valLaneBits_le (hv : BTreeEnvValid w totalBits nSlice e s) : e.valLaneBits ≤ w :=
  hv.valLaneBits_lt.le

/-- Key lane width `e.fpBits + 2` is strictly less than `w`. -/
theorem fpBits_add_two_lt (hv : BTreeEnvValid w totalBits nSlice e s) : e.fpBits + 2 < w :=
  (Nat.lt_add_of_pos_left (Nat.add_pos_right _ Nat.two_pos)).trans_le
    (((Nat.two_mul (e.fpBits + 2)).symm ▸ Nat.mul_le_mul_right (e.fpBits + 2)
      ((by decide : 2 ≤ 2 * (2 * 3)).trans
        (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left 2 hv.tMin_ge)))).trans hv.two_keysBits_le)

/-- Key lane width fits in `w`. -/
theorem fpBits_add_two_le (hv : BTreeEnvValid w totalBits nSlice e s) : e.fpBits + 2 ≤ w :=
  hv.fpBits_add_two_lt.le

/-- `2 * e.tMin < 2 ^ w`. -/
theorem two_tMin_lt (hv : BTreeEnvValid w totalBits nSlice e s) : 2 * e.tMin < 2 ^ w :=
  hv.two_tMin_lt_pow.trans_le (Nat.pow_le_pow_right Nat.two_pos hv.fpBits_add_two_le)

/-- `nSlice < 2 ^ w`. -/
theorem nSlice_lt (hv : BTreeEnvValid w totalBits nSlice e s) : nSlice < 2 ^ w :=
  hv.nSlice_lt_pow.trans_le (Nat.pow_le_pow_right Nat.two_pos hv.valLaneBits_le)

/-- `btreeNodeBits e < 2 ^ w`. -/
theorem nodeBits_lt (hv : BTreeEnvValid w totalBits nSlice e s) : btreeNodeBits e < 2 ^ w :=
  (((Nat.le_mul_of_pos_left _ hv.nSlice_pos).trans (Nat.le_add_left _ _)).trans
    (Nat.le_add_left _ _)).trans_lt hv.sliceEnd_lt_pow

/-- Constant height bound `hMaxBTree` fits in a `w`-bit word. -/
theorem hMaxBTree_lt (hv : BTreeEnvValid w totalBits nSlice e s) : hMaxBTree < 2 ^ w :=
  (hMaxBTree_eq ▸ by decide : hMaxBTree < 2 ^ 36).trans_le
    (Nat.pow_le_pow_right Nat.two_pos hv.w_ge)

/-- Constant `2` fits in a `w`-bit word. -/
theorem two_fits (hv : BTreeEnvValid w totalBits nSlice e s) : Fits w 2 :=
  (by decide : 2 < 2 ^ 36).trans_le (Nat.pow_le_pow_right Nat.two_pos hv.w_ge)

/-- `btreeKeysBits e < w`. -/
theorem keysBits_lt (hv : BTreeEnvValid w totalBits nSlice e s) : btreeKeysBits e < w :=
  (Nat.lt_add_of_pos_left (Nat.mul_pos (Nat.mul_pos Nat.two_pos (Nat.zero_lt_of_lt hv.tMin_ge))
    (Nat.add_pos_right _ Nat.two_pos))).trans_le
    ((Nat.two_mul (btreeKeysBits e)).symm ▸
      (Nat.mul_assoc 2 (2 * e.tMin) (e.fpBits + 2)).symm ▸ hv.two_keysBits_le)

/-- Slice header bit offsets `e.sliceBitOff + e.valLaneBits` and
`e.sliceBitOff + 2 * e.valLaneBits` fit in a `w`-bit word. -/
theorem slice_header_fits (hv : BTreeEnvValid w totalBits nSlice e s) :
    Fits w (e.sliceBitOff + e.valLaneBits) ∧ Fits w (e.sliceBitOff + 2 * e.valLaneBits) :=
  ⟨by wram_omega [hv.sliceEnd_lt_pow], by wram_omega [hv.sliceEnd_lt_pow]⟩

end BTreeEnvValid

/-- Height-bounded representation invariant equating a slice `sl = extractBTreeSlice e nSlice mem`
within capacity `nSlice` to a partial map `mapFn : ℕ → Option ℕ`. -/
@[expose] def BTreeSliceRep (e : BTreeSliceEnv) (nSlice : ℕ) (sl : BTreeSlice)
    (mapFn : ℕ → Option ℕ) : Prop :=
  sl.alloc ≤ nSlice ∧
  ((sl.alloc = 0 ∧ mapFn = fun _ => none) ∨
    (1 ≤ sl.alloc ∧ ∃ T : BTreeTree,
      T.rootIdx = sl.root ∧
      T.height < hMaxBTree ∧
      ValidSubtree true e.fpBits e.valLaneBits e.tMin sl.alloc sl.nodes
        0 (2 ^ e.fpBits - 1) mapFn T))

/-! ## Section 2: Node I/O (`readBTreeNodeGenProg`, `writeBTreeNodeGenProg`) and reset -/

/-- Parameter-free `Memory.Prog` reading `BTreeNode` at index `v` inside `e`. -/
def readBTreeNodeGenProg : BTreeSliceEnv × ℕ → Memory.Prog BTreeNode
  | (e, v) => do
    let off0 := btreeNodeOff e v
    let m ← readBitsAtGenProg ⟨e.streamBase, off0, e.nodeMetaBits, e.w⟩
    let k ← readBitsAtGenProg ⟨e.streamBase, off0 + e.nodeMetaBits, btreeKeysBits e, e.w⟩
    let val ← readBitsAtGenProg
      ⟨e.streamBase, off0 + e.nodeMetaBits + btreeKeysBits e, btreeValsBits e, e.w⟩
    pure ⟨m, k, val⟩

/-- Shared precondition for `readBTreeNodeGenProg` and `writeBTreeNodeGenProg` (`d = (e, v)`). -/
@[expose] def BTreeNodePre (w : ℕ) : BTreeSliceEnv × ℕ → Memory.State → Prop
  | (e, v), s => ∃ totalBits nSlice, BTreeEnvValid w totalBits nSlice e s ∧ v < nSlice

private theorem nodeValsOff_end_le {nSlice v : ℕ} (e : BTreeSliceEnv) (hv_lt : v < nSlice) :
    btreeNodeValsOff e v + btreeValsBits e ≤ e.sliceBitOff + btreeSliceBits e nSlice := by
  have hmul : v * btreeNodeBits e + btreeNodeBits e ≤ nSlice * btreeNodeBits e :=
    Nat.succ_mul v _ ▸ Nat.mul_le_mul_right _ hv_lt
  wram_omega

/-- Bit intervals disjoint from `[e.sliceBitOff, e.sliceBitOff + btreeSliceBits e nSlice)` are
disjoint from node `v`'s bit interval whenever `v < nSlice`. -/
theorem disjoint_slice_imp_disjoint_node {nSlice v off width : ℕ} {e : BTreeSliceEnv}
    (hv_lt : v < nSlice)
    (hdisj : off + width ≤ e.sliceBitOff ∨ e.sliceBitOff + btreeSliceBits e nSlice ≤ off) :
    off + width ≤ btreeNodeOff e v ∨ btreeNodeOff e v + btreeNodeBits e ≤ off := by
  wram_omega [nodeValsOff_end_le e hv_lt]

/-- Bit offset `btreeNodeValsOff e v` is strictly below `totalBits` whenever `v < nSlice`. -/
theorem nodeValsOff_lt {w totalBits nSlice v : ℕ} {e : BTreeSliceEnv}
    {s : Memory.State} (hv : BTreeEnvValid w totalBits nSlice e s) (hv_lt : v < nSlice) :
    btreeNodeValsOff e v < totalBits :=
  (Nat.lt_add_of_pos_right (Nat.mul_pos (Nat.mul_pos Nat.two_pos (Nat.zero_lt_of_lt hv.tMin_ge))
    hv.valLaneBits_pos)).trans_le ((nodeValsOff_end_le e hv_lt).trans hv.sliceEnd_le_totalBits)

/-- Header fields `alloc` and `root` sit strictly before `totalBits` under `BTreeEnvValid`. -/
theorem slice_header_lt_totalBits {w totalBits nSlice : ℕ} {e : BTreeSliceEnv}
    {s : Memory.State} (hv : BTreeEnvValid w totalBits nSlice e s) :
    e.sliceBitOff + 2 * e.valLaneBits < totalBits :=
  (Nat.add_lt_add_left (Nat.lt_add_of_pos_right (Nat.mul_pos hv.nSlice_pos
    (by wram_omega [hv.nodeMetaBits_pos]))) e.sliceBitOff).trans_le hv.sliceEnd_le_totalBits

/-- Bit offset `btreeNodeKeysOff e v` is strictly below `totalBits` whenever `v < nSlice`. -/
theorem nodeKeysOff_lt {w totalBits nSlice v : ℕ} {e : BTreeSliceEnv}
    {s : Memory.State} (hv : BTreeEnvValid w totalBits nSlice e s) (hv_lt : v < nSlice) :
    btreeNodeKeysOff e v < totalBits :=
  Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (nodeValsOff_lt hv hv_lt)

/-- Bit offset `btreeNodeOff e v` is strictly below `totalBits` whenever `v < nSlice`. -/
theorem nodeOff_lt {w totalBits nSlice v : ℕ} {e : BTreeSliceEnv}
    {s : Memory.State} (hv : BTreeEnvValid w totalBits nSlice e s) (hv_lt : v < nSlice) :
    btreeNodeOff e v < totalBits :=
  Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (nodeKeysOff_lt hv hv_lt)

/-- `BitAccessPre` obligation for reading node `v`'s `metaWord`. -/
theorem node_meta_bitAccess {totalBits nSlice v : ℕ} {e : BTreeSliceEnv}
    {s s' : Memory.State} (hv : BTreeEnvValid e.w totalBits nSlice e s) (hv_lt : v < nSlice)
    (hfr : s'.frontier = s.frontier) :
    BitAccessPre e.w ⟨e.streamBase, btreeNodeOff e v, e.nodeMetaBits, e.w⟩ s' :=
  ⟨totalBits, rfl, hv.w_pos, hv.nodeMetaBits_le, nodeOff_lt hv hv_lt, hfr ▸ hv.frontier_le⟩

/-- `BitAccessPre` obligation for reading node `v`'s `keysWord`. -/
theorem node_keys_bitAccess {totalBits nSlice v : ℕ} {e : BTreeSliceEnv}
    {s s' : Memory.State} (hv : BTreeEnvValid e.w totalBits nSlice e s) (hv_lt : v < nSlice)
    (hfr : s'.frontier = s.frontier) :
    BitAccessPre e.w ⟨e.streamBase, btreeNodeOff e v + e.nodeMetaBits, btreeKeysBits e, e.w⟩ s' :=
  ⟨totalBits, rfl, hv.w_pos, hv.keysBits_le, nodeKeysOff_lt hv hv_lt, hfr ▸ hv.frontier_le⟩

/-- `BitAccessPre` obligation for reading node `v`'s `valsWord`. -/
theorem node_vals_bitAccess {totalBits nSlice v : ℕ} {e : BTreeSliceEnv}
    {s s' : Memory.State} (hv : BTreeEnvValid e.w totalBits nSlice e s) (hv_lt : v < nSlice)
    (hfr : s'.frontier = s.frontier) :
    BitAccessPre e.w
      ⟨e.streamBase, btreeNodeOff e v + e.nodeMetaBits + btreeKeysBits e, btreeValsBits e, e.w⟩
      s' :=
  ⟨totalBits, rfl, hv.w_pos, hv.valsBits_lt.le, nodeValsOff_lt hv hv_lt, hfr ▸ hv.frontier_le⟩

/-- Any offset at or below the end of node `v` fits in an `e.w`-bit word. -/
theorem node_field_fits {totalBits nSlice v : ℕ} {e : BTreeSliceEnv} {s : Memory.State}
    (hv : BTreeEnvValid e.w totalBits nSlice e s) (hv_lt : v < nSlice) {x : ℕ}
    (hx : x ≤ btreeNodeValsOff e v + btreeValsBits e) : Fits e.w x :=
  (hx.trans (nodeValsOff_end_le e hv_lt)).trans_lt hv.sliceEnd_lt_pow

/-- Exact read-only `Memory.FramedTriple` specification of `readBTreeNodeGenProg`. -/
theorem readBTreeNodeGenProg_framedTriple {w totalBits nSlice v : ℕ} {e : BTreeSliceEnv}
    {s : Memory.State} (hv : BTreeEnvValid w totalBits nSlice e s) (hv_lt : v < nSlice) :
    Memory.FramedTriple w s (readBTreeNodeGenProg (e, v)) 6 ∅ fun r t =>
      r = extractBTreeNode e s.mem v ∧ t = s := by
  rcases hv.w_eq with rfl
  unfold readBTreeNodeGenProg
  exact readBitsAtGenProg_framedTriple_bind (c₂ := 4) hv.w_pos _ _ _ (nodeOff_lt hv hv_lt)
    hv.frontier_le <|
    readBitsAtGenProg_framedTriple_bind (c₂ := 2) hv.w_pos _ _ _ (nodeKeysOff_lt hv hv_lt)
      hv.frontier_le <|
      readBitsAtGenProg_framedTriple_bind (c₂ := 0) hv.w_pos _ _ _ (nodeValsOff_lt hv hv_lt)
        hv.frontier_le <| .pure ⟨rfl, rfl⟩

/-- Uniform `Realizes .exact` certificate for `readBTreeNodeGenProg`. -/
theorem realizes_readBTreeNodeGen :
    Realizes .exact readBTreeNodeGenProg encode encode BTreeNodePre (fun _ _ => 0) := by
  realize [realizes_readBitsAtGen] cases ⟨e, v⟩
  all_goals
    clear hwords hmem
    obtain ⟨totalBits, nSlice, hv, hv_lt⟩ := h
    rcases hv.w_eq with rfl
    try simp only [clientState_readBitsAtGenProg] at *
    first
    | exact node_meta_bitAccess hv hv_lt rfl
    | exact node_keys_bitAccess hv hv_lt rfl
    | exact node_vals_bitAccess hv hv_lt rfl
    | exact Fits.of_le hv.two_tMin_lt (by omega)
    | exact Fits.of_le (hv.fpBits_add_two_lt.trans Nat.lt_two_pow_self) (by omega)
    | exact node_field_fits hv hv_lt (by
        dsimp only [btreeNodeValsOff, btreeNodeOff, btreeKeysBits, btreeValsBits]
        omega)

/-- Parameter-free `Memory.Prog` writing `nd : BTreeNode` into node slot `v` of `e`. -/
def writeBTreeNodeGenProg : (BTreeSliceEnv × ℕ) × BTreeNode → Memory.Prog Unit
  | ((e, v), nd) => do
    let off0 := btreeNodeOff e v
    writeBitsAtGenProg (⟨e.streamBase, off0, e.nodeMetaBits, e.w⟩, nd.metaWord)
    writeBitsAtGenProg (⟨e.streamBase, off0 + e.nodeMetaBits, btreeKeysBits e, e.w⟩, nd.keysWord)
    writeBitsAtGenProg
      (⟨e.streamBase, off0 + e.nodeMetaBits + btreeKeysBits e, btreeValsBits e, e.w⟩, nd.valsWord)

/-- `writeBTreeNodeGenProg` leaves `s.frontier` unchanged. -/
theorem clientState_writeBTreeNodeGenProg_frontier (a : (BTreeSliceEnv × ℕ) × BTreeNode)
    (s : Memory.State) :
    ((Memory.spec 0).clientState s (writeBTreeNodeGenProg a)).frontier = s.frontier := by
  rcases a with ⟨⟨e, v⟩, nd⟩
  simp only [writeBTreeNodeGenProg, StateTransitionSpec.clientState_bind,
    clientState_writeBitsAtGenProg]

/-- Compose a `writeBitsAtGenProg` step into a `Memory.FramedTriple` continuation over
`e.writeRegion totalBits`, propagating `Memory.WellFormed`. -/
theorem writeBitsAt_ft_bind {totalBits c₂ bitPos width val : ℕ} {e : BTreeSliceEnv}
    {s : Memory.State} {α : Type} {k : Unit → Memory.Prog α} {Q : α → Memory.State → Prop}
    (hkw : width ≤ e.w) (hpos : bitPos < totalBits) (hwf : Memory.WellFormed e.w s)
    (hfr : e.streamBase + packedWords totalBits 1 e.w ≤ s.frontier)
    (hk : Memory.WellFormed e.w
        { mem := writeBitsAt e.streamBase bitPos width e.w s.mem val, frontier := s.frontier } →
      Memory.FramedTriple e.w
        { mem := writeBitsAt e.streamBase bitPos width e.w s.mem val, frontier := s.frontier }
        (k ()) c₂ (e.writeRegion totalBits) Q) :
    Memory.FramedTriple e.w s
      (writeBitsAtGenProg (⟨e.streamBase, bitPos, width, e.w⟩, val) >>= k)
      (4 + c₂) (e.writeRegion totalBits) Q :=
  (writeBitsAtGenProg_framedTriple_unit hkw hpos hwf hfr).call_eq Set.Subset.rfl
    (hk (hwf.writeBitsAt hkw val))

private def writeBTreeNodeMem (e : BTreeSliceEnv) (mem : ℕ → ℕ) (v : ℕ) (nd : BTreeNode) :
    ℕ → ℕ :=
  let m1 := writeBitsAt e.streamBase (btreeNodeOff e v) e.nodeMetaBits e.w mem nd.metaWord
  let m2 := writeBitsAt e.streamBase (btreeNodeKeysOff e v) (btreeKeysBits e) e.w m1 nd.keysWord
  writeBitsAt e.streamBase (btreeNodeValsOff e v) (btreeValsBits e) e.w m2 nd.valsWord

private theorem writeBTreeNodeMem_disjoint {w totalBits nSlice v off width : ℕ}
    {e : BTreeSliceEnv} {s : Memory.State} (hv : BTreeEnvValid w totalBits nSlice e s)
    (nd : BTreeNode)
    (hdisj : off + width ≤ btreeNodeOff e v ∨ btreeNodeOff e v + btreeNodeBits e ≤ off) :
    readBitsAt e.streamBase off width w (writeBTreeNodeMem e s.mem v nd) =
      readBitsAt e.streamBase off width w s.mem := by
  rcases hv.w_eq with rfl
  dsimp only [writeBTreeNodeMem]
  rw [readBitsAt_writeBitsAt_of_disjoint hv.w_pos (by wram_omega),
    readBitsAt_writeBitsAt_of_disjoint hv.w_pos (by wram_omega),
    readBitsAt_writeBitsAt_of_disjoint hv.w_pos (by wram_omega)]

private theorem writeBTreeNodeMem_eq_extract {w totalBits nSlice v : ℕ} {e : BTreeSliceEnv}
    {s : Memory.State} (hv : BTreeEnvValid w totalBits nSlice e s) (hv_lt : v < nSlice)
    {nd : BTreeNode} (hm : nd.metaWord < 2 ^ e.nodeMetaBits)
    (hk : nd.keysWord < 2 ^ btreeKeysBits e)
    (hva : nd.valsWord < 2 ^ btreeValsBits e) :
    let mem' := writeBTreeNodeMem e s.mem v nd
    extractBTreeSlice e nSlice mem' =
      { extractBTreeSlice e nSlice s.mem with
        nodes := Function.update (extractBTreeSlice e nSlice s.mem).nodes v nd } ∧
    (∀ off width, (off + width ≤ btreeNodeOff e v ∨ btreeNodeOff e v + btreeNodeBits e ≤ off) →
      readBitsAt e.streamBase off width w mem' = readBitsAt e.streamBase off width w s.mem) ∧
    (∀ a, a ∉ e.writeRegion totalBits → mem' a = s.mem a) := by
  rcases hv.w_eq with rfl
  have hmem_fr := fun off wid =>
    writeBTreeNodeMem_disjoint hv (v := v) nd (off := off) (width := wid)
  refine ⟨BTreeSlice.ext (hmem_fr _ _ (Or.inl (by wram_omega)))
    (hmem_fr _ _ (Or.inl (by wram_omega))) fun u => ?_, hmem_fr, fun a ha => ?_⟩
  · by_cases huv : u = v
    · subst huv
      dsimp only [extractBTreeSlice, extractBTreeNode, writeBTreeNodeMem]
      rw [ite_eq_left hv_lt, Function.update_self]
      congr 1
      · rw [readBitsAt_writeBitsAt_of_disjoint hv.w_pos (Or.inr (by wram_omega)),
          readBitsAt_writeBitsAt_of_disjoint hv.w_pos (Or.inr (by wram_omega)),
          readBitsAt_writeBitsAt_self _ _ _ _ _ hm]
      · rw [readBitsAt_writeBitsAt_of_disjoint hv.w_pos (Or.inr (by wram_omega)),
          readBitsAt_writeBitsAt_self _ _ _ _ _ hk]
      · exact readBitsAt_writeBitsAt_self _ _ _ _ _ hva
    · simp only [Function.update_of_ne huv, extractBTreeSlice]
      split_ifs with hu_lt
      · have hd_uv : btreeNodeOff e v + btreeNodeBits e ≤ btreeNodeOff e u ∨
            btreeNodeOff e u + btreeNodeBits e ≤ btreeNodeOff e v :=
          (Nat.lt_or_gt_of_ne huv).elim
            (fun h => Or.inr (by
              wram_omega [Nat.succ_mul u (btreeNodeBits e) ▸ Nat.mul_le_mul_right _ h]))
            (fun h => Or.inl (by
              wram_omega [Nat.succ_mul v (btreeNodeBits e) ▸ Nat.mul_le_mul_right _ h]))
        dsimp only [extractBTreeNode]
        congr 1 <;> exact hmem_fr _ _ (by wram_omega)
      · rfl
  · rw [writeBTreeNodeMem, writeBitsAt_outside hv.w_pos (nodeValsOff_lt hv hv_lt) _ _ ha,
      writeBitsAt_outside hv.w_pos (nodeKeysOff_lt hv hv_lt) _ _ ha,
      writeBitsAt_outside hv.w_pos (nodeOff_lt hv hv_lt) _ _ ha]

/-- `Memory.FramedTriple` specification of `writeBTreeNodeGenProg`, preserving all bits outside
node `v` and updating `extractBTreeSlice` at node `v`. -/
theorem writeBTreeNodeGenProg_framedTriple {w totalBits nSlice v : ℕ} {e : BTreeSliceEnv}
    {s : Memory.State} (hv : BTreeEnvValid w totalBits nSlice e s)
    (hwf : Memory.WellFormed w s) (hv_lt : v < nSlice)
    {nd : BTreeNode} (hm : nd.metaWord < 2 ^ e.nodeMetaBits)
    (hk : nd.keysWord < 2 ^ btreeKeysBits e)
    (hva : nd.valsWord < 2 ^ btreeValsBits e) :
    Memory.FramedTriple w s (writeBTreeNodeGenProg ((e, v), nd)) 12 (e.writeRegion totalBits)
      fun _ t =>
        Memory.WellFormed w t ∧
        t.frontier = s.frontier ∧
        extractBTreeSlice e nSlice t.mem =
          { extractBTreeSlice e nSlice s.mem with
            nodes := Function.update (extractBTreeSlice e nSlice s.mem).nodes v nd } ∧
        (∀ off width, (off + width ≤ btreeNodeOff e v ∨ btreeNodeOff e v + btreeNodeBits e ≤ off) →
          readBitsAt e.streamBase off width w t.mem = readBitsAt e.streamBase off width w s.mem) ∧
        (∀ a, a ∉ e.writeRegion totalBits → t.mem a = s.mem a) := by
  rcases hv.w_eq with rfl
  unfold writeBTreeNodeGenProg
  refine writeBitsAt_ft_bind (c₂ := 8) hv.nodeMetaBits_le (nodeOff_lt hv hv_lt) hwf hv.frontier_le
    fun hwf1 => writeBitsAt_ft_bind (c₂ := 4) hv.keysBits_le (nodeKeysOff_lt hv hv_lt) hwf1
      hv.frontier_le fun hwf2 =>
        (writeBitsAtGenProg_framedTriple rfl hv.valsBits_lt.le (nodeValsOff_lt hv hv_lt) hwf2
          hv.frontier_le).mono le_rfl fun _ t ht => ?_
  subst ht
  exact ⟨hwf2.writeBitsAt hv.valsBits_lt.le nd.valsWord, rfl,
    writeBTreeNodeMem_eq_extract hv hv_lt hm hk hva⟩

/-- Uniform `Realizes .exact` certificate for `writeBTreeNodeGenProg`. -/
theorem realizes_writeBTreeNodeGen :
    Realizes .exact writeBTreeNodeGenProg encode encode
      (fun w ((e, v), _) s => BTreeNodePre w (e, v) s) (fun _ _ => 0) := by
  realize [realizes_writeBitsAtGen] cases ⟨⟨e, v⟩, nd⟩
  all_goals
    clear hwords hmem
    obtain ⟨totalBits, nSlice, hv, hv_lt⟩ := h
    rcases hv.w_eq with rfl
    try simp only [clientState_writeBitsAtGenProg] at *
    first
    | exact node_meta_bitAccess hv hv_lt rfl
    | exact node_keys_bitAccess hv hv_lt rfl
    | exact node_vals_bitAccess hv hv_lt rfl
    | exact Fits.of_le hv.two_tMin_lt (by omega)
    | exact Fits.of_le (hv.fpBits_add_two_lt.trans Nat.lt_two_pow_self) (by omega)
    | exact node_field_fits hv hv_lt (by
        dsimp only [btreeNodeValsOff, btreeNodeOff, btreeKeysBits, btreeValsBits]
        omega)

/-- Reset a `BTreeSlice` to the unallocated empty state (`alloc = 0`, `root = 0`) in `O(1)` time. -/
def btreeResetGenProg : BTreeSliceEnv → Memory.Prog Unit
  | e => do
    writeBitsAtGenProg (⟨e.streamBase, e.sliceBitOff, e.valLaneBits, e.w⟩, 0)
    writeBitsAtGenProg (⟨e.streamBase, e.sliceBitOff + e.valLaneBits, e.valLaneBits, e.w⟩, 0)

/-- Precondition for `btreeResetGenProg` at word width `w`. -/
@[expose] def BTreeResetPre (w : ℕ) : BTreeSliceEnv → Memory.State → Prop
  | e, s => ∃ totalBits nSlice, BTreeEnvValid w totalBits nSlice e s

/-- `Memory.FramedTriple` specification of `btreeResetGenProg` establishing an empty valid slice. -/
theorem btreeResetGenProg_framedTriple {w totalBits nSlice : ℕ} {e : BTreeSliceEnv}
    {s : Memory.State} (hv : BTreeEnvValid w totalBits nSlice e s)
    (hwf : Memory.WellFormed w s) :
    Memory.FramedTriple w s (btreeResetGenProg e) 8 (e.writeRegion totalBits) fun _ t =>
      Memory.WellFormed w t ∧
      t.frontier = s.frontier ∧
      (extractBTreeSlice e nSlice t.mem).alloc = 0 ∧
      (extractBTreeSlice e nSlice t.mem).root = 0 ∧
      BTreeSliceRep e nSlice (extractBTreeSlice e nSlice t.mem) (fun _ => none) ∧
      (∀ off width,
        (off + width ≤ e.sliceBitOff ∨ e.sliceBitOff + btreeSliceBits e nSlice ≤ off) →
        readBitsAt e.streamBase off width w t.mem = readBitsAt e.streamBase off width w s.mem) ∧
      (∀ a, a ∉ e.writeRegion totalBits → t.mem a = s.mem a) := by
  have hhd := slice_header_lt_totalBits hv
  rcases hv.w_eq with rfl
  have ho0 : e.sliceBitOff < totalBits := (Nat.le_add_right _ _).trans_lt hhd
  have ho1 : e.sliceBitOff + e.valLaneBits < totalBits :=
    (Nat.add_le_add_left (Nat.le_mul_of_pos_left _ Nat.two_pos) _).trans_lt hhd
  unfold btreeResetGenProg
  refine writeBitsAt_ft_bind (c₂ := 4) hv.valLaneBits_le ho0 hwf hv.frontier_le fun hwf1 =>
    (writeBitsAtGenProg_framedTriple rfl hv.valLaneBits_le ho1 hwf1 hv.frontier_le).mono
      le_rfl fun _ t ht => ?_
  subst ht
  dsimp only
  have ha0 := (readBitsAt_writeBitsAt_of_disjoint (k := e.valLaneBits) hv.w_pos (Or.inr le_rfl)
    (writeBitsAt e.streamBase e.sliceBitOff e.valLaneBits e.w s.mem 0) 0).trans
    (readBitsAt_writeBitsAt_self _ _ _ _ _ (Nat.two_pow_pos _))
  exact ⟨hwf1.writeBitsAt hv.valLaneBits_le 0, rfl, ha0,
    readBitsAt_writeBitsAt_self _ _ _ _ _ (Nat.two_pow_pos _),
    ⟨(le_of_eq ha0).trans (Nat.zero_le nSlice), Or.inl ⟨ha0, rfl⟩⟩,
    fun off width hdisj =>
      (readBitsAt_writeBitsAt_of_disjoint hv.w_pos (by wram_omega) _ _).trans
        (readBitsAt_writeBitsAt_of_disjoint hv.w_pos (by wram_omega) _ _),
    fun a ha =>
      (writeBitsAt_outside hv.w_pos ho1 _ _ ha).trans (writeBitsAt_outside hv.w_pos ho0 _ _ ha)⟩

/-- Uniform `Realizes .exact` certificate for `btreeResetGenProg`. -/
theorem realizes_btreeResetGen :
    Realizes .exact btreeResetGenProg encode encode BTreeResetPre (fun _ _ => 0) := by
  set_option realize.tidy true in
  realize [realizes_writeBitsAtGen]
  all_goals
    obtain ⟨totalBits, nSlice, hv⟩ := h
    have hhd := slice_header_lt_totalBits hv
    rcases hv.w_eq with rfl
    simp only [clientState_writeBitsAtGenProg] at *
    first
    | exact ⟨totalBits, rfl, hv.w_pos, hv.valLaneBits_le, (Nat.le_add_right _ _).trans_lt hhd,
        hv.frontier_le⟩
    | exact ⟨totalBits, rfl, hv.w_pos, hv.valLaneBits_le,
        (Nat.add_le_add_left (Nat.le_mul_of_pos_left _ Nat.two_pos) _).trans_lt hhd, hv.frontier_le⟩
    | exact hv.slice_header_fits.1

/-! ## Section 3: Iterative bounded root-to-leaf descent (`descendToLeafLoopProg`) -/

private def descendToLeafStepGenProg : BTreeSliceEnv × (ℕ × ℕ) → Memory.Prog (ℕ × ℕ)
  | (e, (cur, q)) => do
    let metaWord ← readBitsAtGenProg ⟨e.streamBase, btreeNodeOff e cur, e.nodeMetaBits, e.w⟩
    if metaWord % 2 = 1 then
      pure (cur, q)
    else do
      let cnt ← pure (metaWord / 2)
      let keysWord ← readBitsAtGenProg
        ⟨e.streamBase, btreeNodeKeysOff e cur, btreeKeysBits e, e.w⟩
      let valsWord ← readBitsAtGenProg
        ⟨e.streamBase, btreeNodeValsOff e cur, btreeValsBits e, e.w⟩
      let r ← swarRankScalarProg ((e.fpBits, e.tMin), ((cnt, q), keysWord))
      let nxt ← laneGetGenProg ((e.valLaneBits, valsWord), r)
      pure (nxt, q)

private def DescendToLeafStepPre (w : ℕ) : BTreeSliceEnv × (ℕ × ℕ) → Memory.State → Prop
  | (e, (cur, q)), s =>
    ∃ totalBits nSlice,
      BTreeEnvValid w totalBits nSlice e s ∧
      cur < nSlice ∧
      q < 2 ^ e.fpBits ∧
      let nd := extractBTreeNode e s.mem cur
      (nd.metaWord % 2 ≠ 1 →
        let cnt := metaCount nd.metaWord
        cnt < 2 * e.tMin ∧
        nd.keysWord < 2 ^ (cnt * (e.fpBits + 2)) ∧
        ∀ j < cnt, laneGet (e.fpBits + 2) nd.keysWord j < 2 ^ e.fpBits)

private theorem realizes_descendToLeafStepGen :
    Realizes .exact descendToLeafStepGenProg encode encode DescendToLeafStepPre (fun _ _ => 0) := by
  realize [realizes_readBitsAtGen, realizesBounded_swarRankScalar.toRealizes,
    realizesBounded_laneGetGen.toRealizes] cases ⟨e, cur, q⟩
  all_goals
    clear hwords hmem
    obtain ⟨totalBits, nSlice, hv, hcur_ns, hq_lt, hbr⟩ := h
    rcases hv.w_eq with rfl
    simp only [clientResult_readBitsAtGenProg, clientState_readBitsAtGenProg,
      clientResult_swarRankScalarProg] at *
    first
    | exact Fits.of_le hv.two_fits (by omega)
    | exact Fits.of_le hv.two_tMin_lt (by omega)
    | exact Fits.of_le (hv.fpBits_add_two_lt.trans Nat.lt_two_pow_self) (by omega)
    | exact node_field_fits hv hcur_ns (by
        dsimp only [btreeNodeValsOff, btreeNodeOff, btreeKeysBits, btreeValsBits]
        omega)
    | exact hq_lt
    | exact node_meta_bitAccess hv hcur_ns rfl
    | exact node_keys_bitAccess hv hcur_ns rfl
    | exact node_vals_bitAccess hv hcur_ns rfl
    | exact Nat.le_of_succ_le hv.tMin_ge
    | exact (Nat.mul_assoc 2 2 e.tMin).symm ▸ hv.two_keysBits_le
    | exact hv.valLaneBits_lt
    | (obtain ⟨hbr1, hbr2, hbr3⟩ := hbr hc
       first
       | exact hbr1
       | exact hbr2
       | exact hbr3
       | exact Fits.of_le (hv.valsBits_lt.trans Nat.lt_two_pow_self)
           (Nat.mul_le_mul_right _ ((swarRank_le_cnt _ _ _ _ _).trans_lt hbr1).le))

/-- Iterative root-to-leaf descent loop (`((e, (cur₀, q)), fuel) ↦ (leafIdx, q)`). -/
def descendToLeafLoopProg : (BTreeSliceEnv × (ℕ × ℕ)) × ℕ → Memory.Prog (ℕ × ℕ)
  | ((e, st₀), fuel) => iterate descendToLeafStepGenProg e fuel st₀

/-- Loop safety precondition for `descendToLeafLoopProg` (`d = ((e, st₀), fuel)`). -/
def DescendToLeafLoopPre (w : ℕ) : (BTreeSliceEnv × (ℕ × ℕ)) × ℕ → Memory.State → Prop
  | ((e, st₀), fuel), s =>
    iterationSafe descendToLeafStepGenProg DescendToLeafStepPre w e fuel st₀ s

/-- Uniform `Realizes .exact` certificate for `descendToLeafLoopProg`. -/
theorem realizes_descendToLeafLoop :
    Realizes .exact descendToLeafLoopProg encode encode DescendToLeafLoopPre (fun _ _ => 0) :=
  Realizes.iterate₀ encode encode realizes_descendToLeafStepGen fun ⟨e, cur, q⟩ s => by
    simp only [descendToLeafStepGenProg, memoryCost_bind', clientResult_readBitsAtGenProg,
      clientState_readBitsAtGenProg, memoryCost_readBitsAtGenProg]
    omega

private theorem descendToLeafStep_ft {w totalBits nSlice q : ℕ} {e : BTreeSliceEnv}
    {s : Memory.State} {mapFn : ℕ → Option ℕ} {T : BTreeTree} {isR : Bool} {lo hi : ℕ}
    (hv : BTreeEnvValid w totalBits nSlice e s)
    (halloc_le : (extractBTreeSlice e nSlice s.mem).alloc ≤ nSlice)
    (hq_lo : lo ≤ q) (hq_hi : q ≤ hi) (hhi : hi < 2 ^ e.fpBits)
    (hT : ValidSubtree isR e.fpBits e.valLaneBits e.tMin
      (extractBTreeSlice e nSlice s.mem).alloc
      (extractBTreeSlice e nSlice s.mem).nodes lo hi mapFn T) :
    let sl := extractBTreeSlice e nSlice s.mem
    DescendToLeafStepPre w (e, (T.rootIdx, q)) s ∧
    Memory.FramedTriple w s (descendToLeafStepGenProg (e, (T.rootIdx, q))) 6 ∅ fun res t =>
      t = s ∧
      res.2 = q ∧
      (∀ f, descendToLeaf e.fpBits e.valLaneBits e.tMin sl.nodes (f + 1) T.rootIdx q =
        descendToLeaf e.fpBits e.valLaneBits e.tMin sl.nodes f res.1 q) ∧
      ∃ (isR' : Bool) (lo' hi' : ℕ) (T' : BTreeTree),
        res.1 = T'.rootIdx ∧ lo' ≤ q ∧ q ≤ hi' ∧ hi' < 2 ^ e.fpBits ∧
        ValidSubtree isR' e.fpBits e.valLaneBits e.tMin sl.alloc sl.nodes lo' hi' mapFn T' := by
  intro sl
  have hcur_ns : T.rootIdx < nSlice :=
    (hT.leafCount_le_card_nodeSet.1 T.rootIdx T.rootIdx_mem_nodeSet).trans_le halloc_le
  have hnd_eq : sl.nodes T.rootIdx = extractBTreeNode e s.mem T.rootIdx := ite_eq_left hcur_ns
  rcases hv.w_eq with rfl
  cases T with
  | leaf idx cnt =>
    have hmod1 : (extractBTreeNode e s.mem idx).metaWord % 2 = 1 :=
      (hnd_eq ▸ hT.2.1) ▸ (by omega : (1 + 2 * cnt) % 2 = 1)
    refine ⟨⟨totalBits, nSlice, hv, hcur_ns, hq_hi.trans_lt hhi, fun hne => absurd hmod1 hne⟩, ?_⟩
    unfold descendToLeafStepGenProg
    refine readBitsAtGenProg_framedTriple_bind (c₂ := 4) hv.w_pos _ _ _ (nodeOff_lt hv hcur_ns)
      hv.frontier_le ?_
    rw [BTreeTree.rootIdx, ite_eq_left (by exact hmod1)]
    exact .pure ⟨rfl, rfl, fun f => by
      cases f <;> simp only [sl, descendToLeaf, hT.2.1, metaIsLeaf_mkNodeMeta, ↓reduceIte],
      isR, lo, hi, .leaf idx cnt, rfl, hq_lo, hq_hi, hhi, hT⟩
  | branch idx cnt cs =>
    dsimp only [sl, BTreeTree.rootIdx] at hnd_eq
    have ht3 := hv.tMin_ge
    have ⟨_, hmeta, _, _, hkw_lt, _, _, hhi_last, hmono, _, _, _, hcs⟩ := hT
    have hmod0 : (extractBTreeNode e s.mem idx).metaWord % 2 ≠ 1 := by
      simp only [← hnd_eq, hmeta, mkNodeMeta, Bool.false_eq_true, ↓reduceIte]
      omega
    obtain ⟨hr_le, hclo_q, hq_chi, _⟩ :=
      branch_child_routing (Nat.le_of_succ_le ht3) hv.two_tMin_lt_pow hT hhi hq_lo hq_hi
    let r_fin : Fin (cnt + 1) := ⟨swarRank e.fpBits (2 * e.tMin) cnt q
      (sl.nodes idx).keysWord, Nat.lt_succ_of_le hr_le⟩
    refine ⟨⟨totalBits, nSlice, hv, hcur_ns, hq_hi.trans_lt hhi, fun _ => ?_⟩, ?_⟩
    · dsimp only [sl, BTreeTree.rootIdx]
      rw [← hnd_eq, hmeta, metaCount_mkNodeMeta]
      exact ⟨by omega, hkw_lt, fun j hj => (eq_or_lt_of_le (by omega : j ≤ cnt - 1)).elim
        (· ▸ hhi_last.trans hhi) fun h =>
          ((hmono j (cnt - 1) h (by omega)).trans hhi_last).trans hhi⟩
    · unfold descendToLeafStepGenProg
      refine readBitsAtGenProg_framedTriple_bind (c₂ := 4) hv.w_pos _ _ _ (nodeOff_lt hv hcur_ns)
        hv.frontier_le ?_
      rw [BTreeTree.rootIdx, ite_eq_right (by exact hmod0), pure_bind]
      refine readBitsAtGenProg_framedTriple_bind (c₂ := 2) hv.w_pos _ _ _
        (nodeKeysOff_lt hv hcur_ns) hv.frontier_le <|
        readBitsAtGenProg_framedTriple_bind (c₂ := 0) hv.w_pos _ _ _
          (nodeValsOff_lt hv hcur_ns) hv.frontier_le ?_
      rw [swarRankScalarProg_eq_pure, pure_bind, laneGetGenProg_eq_pure, pure_bind]
      have hrt_eq : laneGet e.valLaneBits (extractBTreeNode e s.mem idx).valsWord
          (swarRank e.fpBits (2 * e.tMin) ((extractBTreeNode e s.mem idx).metaWord / 2) q
            (extractBTreeNode e s.mem idx).keysWord) = (cs r_fin).rootIdx := by
        rw [← hnd_eq, hmeta,
          show mkNodeMeta false cnt / 2 = cnt from metaCount_mkNodeMeta false cnt]
        exact (hcs r_fin).1
      exact .pure ⟨rfl, rfl, fun f => by
          simp only [sl, descendToLeaf, hmeta, metaIsLeaf_mkNodeMeta, metaCount_mkNodeMeta,
            Bool.false_eq_true, ↓reduceIte]
          exact congrArg (fun u => descendToLeaf _ _ _ _ f u q) ((hcs r_fin).1.trans hrt_eq.symm),
        false, childLo (e.fpBits + 2) lo (sl.nodes idx).keysWord r_fin.val,
        childHi (e.fpBits + 2) hi cnt (sl.nodes idx).keysWord r_fin.val, cs r_fin, hrt_eq,
        hclo_q, hq_chi, (childHi_le hhi_last.le hmono).trans_lt hhi, (hcs r_fin).2⟩

/-- `Memory.FramedTriple` specification for `descendToLeafLoopProg`. -/
theorem descendToLeafLoopProg_framedTriple {w totalBits nSlice fuel q : ℕ} {e : BTreeSliceEnv}
    {s : Memory.State} {mapFn : ℕ → Option ℕ} {T₀ : BTreeTree}
    (hv : BTreeEnvValid w totalBits nSlice e s)
    (halloc_le : (extractBTreeSlice e nSlice s.mem).alloc ≤ nSlice)
    (hq_lt : q < 2 ^ e.fpBits)
    (hT : ValidSubtree true e.fpBits e.valLaneBits e.tMin
      (extractBTreeSlice e nSlice s.mem).alloc
      (extractBTreeSlice e nSlice s.mem).nodes 0 (2 ^ e.fpBits - 1) mapFn T₀) :
    let sl := extractBTreeSlice e nSlice s.mem
    let prog := descendToLeafLoopProg ((e, (T₀.rootIdx, q)), fuel)
    DescendToLeafLoopPre w ((e, (T₀.rootIdx, q)), fuel) s ∧
    Memory.FramedTriple w s prog (6 * fuel) ∅ fun res t =>
      t = s ∧
      res = (descendToLeaf e.fpBits e.valLaneBits e.tMin sl.nodes fuel T₀.rootIdx q, q) := by
  intro sl prog
  refine Memory.FramedTriple.iterate
    (fun k st t =>
      t = s ∧ st.2 = q ∧
      (∀ f, descendToLeaf e.fpBits e.valLaneBits e.tMin sl.nodes (k + f) T₀.rootIdx q =
        descendToLeaf e.fpBits e.valLaneBits e.tMin sl.nodes f st.1 q) ∧
      ∃ (isR : Bool) (lo hi : ℕ) (T : BTreeTree),
        st.1 = T.rootIdx ∧ lo ≤ q ∧ q ≤ hi ∧ hi < 2 ^ e.fpBits ∧
        ValidSubtree isR e.fpBits e.valLaneBits e.tMin sl.alloc sl.nodes lo hi mapFn T)
    ⟨rfl, rfl, fun f => by rw [Nat.zero_add], true, 0, 2 ^ e.fpBits - 1, T₀, rfl,
      Nat.zero_le q, Nat.le_sub_one_of_lt hq_lt, Nat.sub_one_lt (Nat.two_pow_pos _).ne', hT⟩
    (fun k _ ⟨cur, q'⟩ t ⟨ht_eq, hq_eq, hdesc, isR, lo, hi, T, hcur_rt, hq_lo, hq_hi, hhi_t, hv_T⟩
        _ => by
      subst ht_eq hq_eq hcur_rt
      obtain ⟨hpre, hft⟩ := descendToLeafStep_ft hv halloc_le hq_lo hq_hi hhi_t hv_T
      exact ⟨hpre, hft.mono le_rfl fun res t' ⟨ht', hq', hd', hT'⟩ =>
        ⟨ht', hq', fun f => by rw [Nat.add_assoc, Nat.add_comm 1 f, hdesc (f + 1), hd' f], hT'⟩⟩)
    fun res t ⟨ht_eq, hq_eq, hdesc, _⟩ _ =>
      ⟨ht_eq, Prod.ext (Nat.add_zero _ ▸ hdesc 0).symm hq_eq⟩

/-! ## Section 4: `O(1)` lookup, lazy deletion, and value update (`btreeLocateHitGenProg`) -/

private abbrev BTreeLocateHit := ℕ × ℕ × ℕ × BTreeNode
private abbrev BTreeLocateHit.hitFlag (x : BTreeLocateHit) : ℕ := x.1
private abbrev BTreeLocateHit.leafIdx (x : BTreeLocateHit) : ℕ := x.2.1
private abbrev BTreeLocateHit.rank (x : BTreeLocateHit) : ℕ := x.2.2.1
private abbrev BTreeLocateHit.node (x : BTreeLocateHit) : BTreeNode := x.2.2.2

private def btreeLocateHitGenProg : BTreeSliceEnv × ℕ → Memory.Prog BTreeLocateHit
  | (e, q) => do
    let alloc ← readBitsAtGenProg ⟨e.streamBase, e.sliceBitOff, e.valLaneBits, e.w⟩
    let z0 ← pure 0
    if alloc = z0 then
      pure ⟨0, 0, 0, ⟨0, 0, 0⟩⟩
    else do
      let root ← readBitsAtGenProg
        ⟨e.streamBase, e.sliceBitOff + e.valLaneBits, e.valLaneBits, e.w⟩
      let desc ← descendToLeafLoopProg ((e, (root, q)), hMaxBTree)
      let nd ← readBTreeNodeGenProg (e, desc.1)
      let cnt ← pure (nd.metaWord / 2)
      let r ← swarRankScalarProg ((e.fpBits, e.tMin), ((cnt, q), nd.keysWord))
      if r < cnt then do
        let kAtR ← laneGetGenProg ((e.fpBits + 2, nd.keysWord), r)
        if kAtR = q then
          pure ⟨1, desc.1, r, nd⟩
        else
          pure ⟨0, desc.1, r, nd⟩
      else
        pure ⟨0, desc.1, r, nd⟩

/-- Shared precondition for `btreeLookupGenProg` and `btreeDeleteGenProg` (`d = (e, q)`). -/
@[expose] def BTreeQueryPre (w : ℕ) : BTreeSliceEnv × ℕ → Memory.State → Prop
  | (e, q), s =>
    ∃ totalBits nSlice mapFn,
      BTreeEnvValid w totalBits nSlice e s ∧
      BTreeSliceRep e nSlice (extractBTreeSlice e nSlice s.mem) mapFn ∧
      q < 2 ^ e.fpBits

/-- Precondition for `btreeUpdateGenProg` (`d = (e, (q, newVal))`). -/
@[expose] def BTreeUpdatePre (w : ℕ) : BTreeSliceEnv × (ℕ × ℕ) → Memory.State → Prop
  | (e, (q, newVal)), s =>
    ∃ totalBits nSlice mapFn,
      BTreeEnvValid w totalBits nSlice e s ∧
      BTreeSliceRep e nSlice (extractBTreeSlice e nSlice s.mem) mapFn ∧
      q < 2 ^ e.fpBits ∧
      newVal < 2 ^ e.valLaneBits

private theorem btreeLocateHit_nonempty_extract {w totalBits nSlice q : ℕ} {e : BTreeSliceEnv}
    {s : Memory.State} {mapFn : ℕ → Option ℕ} {T : BTreeTree}
    (hv : BTreeEnvValid w totalBits nSlice e s)
    (halloc_le : (extractBTreeSlice e nSlice s.mem).alloc ≤ nSlice)
    (hpos : 1 ≤ (extractBTreeSlice e nSlice s.mem).alloc)
    (hrt : T.rootIdx = (extractBTreeSlice e nSlice s.mem).root) (hht : T.height < hMaxBTree)
    (hq_lt : q < 2 ^ e.fpBits)
    (hT : ValidSubtree true e.fpBits e.valLaneBits e.tMin
      (extractBTreeSlice e nSlice s.mem).alloc
      (extractBTreeSlice e nSlice s.mem).nodes 0 (2 ^ e.fpBits - 1) mapFn T) :
    let sl := extractBTreeSlice e nSlice s.mem
    let leafIdx := descendToLeaf e.fpBits e.valLaneBits e.tMin sl.nodes hMaxBTree sl.root q
    let nd := extractBTreeNode e s.mem leafIdx
    let cnt := metaCount nd.metaWord
    let r := swarRank e.fpBits (2 * e.tMin) cnt q nd.keysWord
    leafIdx < sl.alloc ∧ leafIdx < nSlice ∧ nd = sl.nodes leafIdx ∧
    cnt ≤ 2 * e.tMin - 1 ∧ nd.metaWord < 2 ^ e.nodeMetaBits ∧
    nd.keysWord < 2 ^ (cnt * (e.fpBits + 2)) ∧ nd.valsWord < 2 ^ (cnt * e.valLaneBits) ∧
    (∀ j < cnt, laneGet (e.fpBits + 2) nd.keysWord j < 2 ^ e.fpBits) ∧
    (r < cnt ∧ laneGet (e.fpBits + 2) nd.keysWord r = q →
      mapFn q = some (laneGet e.valLaneBits nd.valsWord r)) ∧
    (¬(r < cnt ∧ laneGet (e.fpBits + 2) nd.keysWord r = q) → mapFn q = none) := by
  intro sl leafIdx nd cnt r
  have ht2 := Nat.le_of_succ_le hv.tMin_ge
  have hhi : 2 ^ e.fpBits - 1 < 2 ^ e.fpBits := Nat.sub_one_lt (Nat.two_pow_pos _).ne'
  obtain ⟨cntL, loL, hiL, hhiL_le, hv_leaf⟩ := descendToLeaf_leaf ht2 hv.two_tMin_lt_pow hT hhi
    (Nat.zero_le q) (Nat.le_sub_one_of_lt hq_lt) hht.le
  rw [hrt] at hv_leaf
  have hl_ns : leafIdx < nSlice := hv_leaf.1.trans_le halloc_le
  have hnd_eq : nd = sl.nodes leafIdx := (ite_eq_left hl_ns).symm
  have hb1 := (hv_leaf.node_bits_lt (Nat.le_of_succ_le ht2) hv.four_tMin_le_pow _
    (BTreeTree.rootIdx_mem_nodeSet _)).1
  dsimp only [BTreeTree.rootIdx] at hb1
  have hlk := btreeLookup_eq_of_subtree ht2 hv.two_tMin_lt_pow hpos hrt hT hht.le hq_lt
  obtain ⟨hl_alloc, hmeta, hcnt_le, hkw, hvw, hbounds, _, _⟩ := hv_leaf
  rw [← hnd_eq] at hmeta hbounds hb1 hkw hvw
  have hcnt_eq : cnt = cntL := by simp only [cnt, hmeta, metaCount_mkNodeMeta]
  dsimp only [sl, leafIdx] at hnd_eq
  simp only [btreeLookup, Nat.ne_of_gt hpos, ↓reduceIte, ← hnd_eq] at hlk
  exact ⟨hl_alloc, hl_ns, hnd_eq, hcnt_eq.symm ▸ hcnt_le, hb1, hcnt_eq.symm ▸ hkw,
    hcnt_eq.symm ▸ hvw, fun j hj => ((hbounds j (hcnt_eq ▸ hj)).2.trans hhiL_le).trans_lt hhi,
    fun ⟨h1, h2⟩ => by
      simpa only [cnt, r, h1, h2, decide_true, beq_self_eq_true, Bool.and_self, ↓reduceIte] using
        hlk.symm,
    fun hmiss => ((ite_eq_right
      (by simpa only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] using hmiss)).symm.trans
        hlk).symm⟩

private def BTreeLocateMiss (e : BTreeSliceEnv) (sl : BTreeSlice) (mapFn : ℕ → Option ℕ)
    (q : ℕ) : Prop :=
  mapFn q = none ∧
  btreeDelete e.fpBits e.valLaneBits e.tMin sl q = sl ∧
  ∀ newVal, btreeUpdate e.fpBits e.valLaneBits e.tMin sl q newVal = sl

private def BTreeLocateHitBody (e : BTreeSliceEnv) (nSlice : ℕ) (sl : BTreeSlice)
    (mapFn : ℕ → Option ℕ) (q : ℕ) (loc : BTreeLocateHit) : Prop :=
  let nd := loc.node
  let cnt := metaCount nd.metaWord
  loc.leafIdx < sl.alloc ∧
  loc.leafIdx < nSlice ∧
  nd = sl.nodes loc.leafIdx ∧
  loc.rank < cnt ∧
  cnt ≤ 2 * e.tMin - 1 ∧
  nd.metaWord < 2 ^ e.nodeMetaBits ∧
  nd.keysWord < 2 ^ (cnt * (e.fpBits + 2)) ∧
  nd.valsWord < 2 ^ (cnt * e.valLaneBits) ∧
  mapFn q = some (laneGet e.valLaneBits nd.valsWord loc.rank) ∧
  btreeDelete e.fpBits e.valLaneBits e.tMin sl q =
    { sl with
      nodes := Function.update sl.nodes loc.leafIdx
        ⟨mkNodeMeta true (cnt - 1),
          wordDeleteAt (e.fpBits + 2) loc.rank nd.keysWord,
          wordDeleteAt e.valLaneBits loc.rank nd.valsWord⟩ } ∧
  ∀ newVal, btreeUpdate e.fpBits e.valLaneBits e.tMin sl q newVal =
    { sl with
      nodes := Function.update sl.nodes loc.leafIdx
        ⟨nd.metaWord, nd.keysWord,
          wordUpdateAt e.valLaneBits loc.rank newVal nd.valsWord⟩ }

private theorem btreeLocateHit_ft {w totalBits nSlice q : ℕ} {e : BTreeSliceEnv}
    {s : Memory.State} {mapFn : ℕ → Option ℕ}
    (hv : BTreeEnvValid w totalBits nSlice e s)
    (hrep : BTreeSliceRep e nSlice (extractBTreeSlice e nSlice s.mem) mapFn)
    (hq_lt : q < 2 ^ e.fpBits) :
    let sl := extractBTreeSlice e nSlice s.mem
    Memory.FramedTriple w s (btreeLocateHitGenProg (e, q)) 262 ∅ fun loc t =>
      t = s ∧
      ((loc.hitFlag = 0 ∧ BTreeLocateMiss e sl mapFn q) ∨
        (loc.hitFlag = 1 ∧ BTreeLocateHitBody e nSlice sl mapFn q loc)) := by
  intro sl
  have hhd := slice_header_lt_totalBits hv
  rcases hv.w_eq with rfl
  obtain ⟨halloc_le, ⟨ha0, rfl⟩ | ⟨ha_pos, T, hrt, hht, hT⟩⟩ := hrep
  · unfold btreeLocateHitGenProg
    refine readBitsAtGenProg_framedTriple_bind (c₂ := 260) hv.w_pos _ _ _
      (by omega : e.sliceBitOff < totalBits) hv.frontier_le ?_
    rw [pure_bind, ite_eq_left (by exact ha0)]
    exact .pure ⟨rfl, Or.inl ⟨rfl, rfl, by simp only [btreeDelete, sl, ha0, ↓reduceIte],
      fun _ => by simp only [btreeUpdate, sl, ha0, ↓reduceIte]⟩⟩
  · have hha : sl.alloc ≠ 0 := Nat.ne_of_gt ha_pos
    have ⟨_, hloop⟩ := descendToLeafLoopProg_framedTriple (fuel := hMaxBTree) hv halloc_le hq_lt hT
    obtain ⟨hl_alloc, hl_ns, hnd_eq, hcnt_le, hm_lt, hkw_cnt, hvw_cnt, _, hmap_hit, hmap_miss⟩ :=
      btreeLocateHit_nonempty_extract hv halloc_le ha_pos hrt hht hq_lt hT
    rw [hrt, hMaxBTree_eq] at hloop
    unfold btreeLocateHitGenProg
    refine readBitsAtGenProg_framedTriple_bind (c₂ := 260) hv.w_pos _ _ _
      (by omega : e.sliceBitOff < totalBits) hv.frontier_le ?_
    rw [pure_bind, ite_eq_right (by exact hha)]
    refine readBitsAtGenProg_framedTriple_bind (c₂ := 258) hv.w_pos _ _ _
      (by omega : e.sliceBitOff + e.valLaneBits < totalBits) hv.frontier_le ?_
    rw [hMaxBTree_eq] at *
    refine (hloop.mono le_rfl fun _ _ h => h.symm).call_eq (c₂ := 6) Set.Subset.rfl <|
      (readBTreeNodeGenProg_framedTriple hv hl_ns).call_eq (c₂ := 0) Set.Subset.rfl ?_
    rw [pure_bind, swarRankScalarProg_eq_pure, pure_bind]
    split_ifs with hrc
    · rw [laneGetGenProg_eq_pure, pure_bind]
      split_ifs with hkq
      · exact .pure ⟨rfl, Or.inr ⟨rfl, hl_alloc, hl_ns, hnd_eq, hrc, hcnt_le, hm_lt, hkw_cnt,
          hvw_cnt, hmap_hit ⟨hrc, hkq⟩,
          by simp only [btreeDelete, sl, hMaxBTree_eq, hha, ↓reduceIte, ← hnd_eq, metaCount,
            decide_eq_true hrc, Bool.true_and, beq_iff_eq, hkq],
          fun _ => by simp only [btreeUpdate, sl, hMaxBTree_eq, hha, ↓reduceIte, ← hnd_eq,
            metaCount, decide_eq_true hrc, Bool.true_and, beq_iff_eq, hkq]⟩⟩
      · exact .pure ⟨rfl, Or.inl ⟨rfl, hmap_miss fun h => hkq h.2,
          by simp only [btreeDelete, sl, hMaxBTree_eq, hha, ↓reduceIte, ← hnd_eq, metaCount,
            Bool.and_eq_true, beq_iff_eq, hkq, and_false],
          fun _ => by simp only [btreeUpdate, sl, hMaxBTree_eq, hha, ↓reduceIte, ← hnd_eq,
            metaCount, Bool.and_eq_true, beq_iff_eq, hkq, and_false]⟩⟩
    · exact .pure ⟨rfl, Or.inl ⟨rfl, hmap_miss fun h => hrc h.1,
        by simp only [btreeDelete, sl, hMaxBTree_eq, hha, ↓reduceIte, ← hnd_eq, metaCount,
          decide_eq_false hrc, Bool.false_and, Bool.false_eq_true],
        fun _ => by simp only [btreeUpdate, sl, hMaxBTree_eq, hha, ↓reduceIte, ← hnd_eq,
          metaCount, decide_eq_false hrc, Bool.false_and, Bool.false_eq_true]⟩⟩

private theorem realizes_btreeLocateHitGen :
    Realizes .exact btreeLocateHitGenProg encode encode BTreeQueryPre (fun _ _ => 0) := by
  realize [realizes_readBitsAtGen, realizes_descendToLeafLoop, realizes_readBTreeNodeGen,
    realizesBounded_swarRankScalar.toRealizes, realizesBounded_laneGetGen.toRealizes] cases ⟨e, q⟩
  all_goals
    clear hwords hmem
    obtain ⟨totalBits, nSlice, mapFn, hv, hrep, hq_lt⟩ := h
    have hhd := slice_header_lt_totalBits hv
    rcases hv.w_eq with rfl
    try simp only [clientResult_readBitsAtGenProg, clientState_readBitsAtGenProg] at *
    try first
      | exact ⟨totalBits, rfl, hv.w_pos, hv.valLaneBits_le, (Nat.le_add_right _ _).trans_lt hhd,
          hv.frontier_le⟩
      | exact ⟨totalBits, rfl, hv.w_pos, hv.valLaneBits_le,
          (Nat.add_le_add_left (Nat.le_mul_of_pos_left _ Nat.two_pos) _).trans_lt hhd,
          hv.frontier_le⟩
      | exact hv.slice_header_fits.1
      | exact Fits.of_le hv.hMaxBTree_lt (by omega)
      | exact Fits.of_le hv.two_fits (by omega)
      | exact Fits.of_le (hv.fpBits_add_two_lt.trans Nat.lt_two_pow_self) (by omega)
      | exact hq_lt
      | exact Nat.le_of_succ_le hv.tMin_ge
      | exact (Nat.mul_assoc 2 2 e.tMin).symm ▸ hv.two_keysBits_le
      | exact hv.fpBits_add_two_lt
  all_goals
    obtain ⟨halloc_le, ⟨ha0, _⟩ | ⟨ha_pos, T, hrt, hht, hT⟩⟩ := hrep
    · exact absurd ha0 (by assumption)
    · obtain ⟨_, hl_ns, hnd_eq, hcnt_le, _, hkw_cnt, _, hlanes, _, _⟩ :=
        btreeLocateHit_nonempty_extract hv halloc_le ha_pos hrt hht hq_lt hT
      obtain ⟨hsafe, hloop⟩ := descendToLeafLoopProg_framedTriple (fuel := hMaxBTree)
        hv halloc_le hq_lt hT
      obtain ⟨_, -, _, hdl_st, hdl_res⟩ := framedTriple_iff_realization.mp hloop
      obtain ⟨_, -, _, hnd_res, hnd_st⟩ :=
        framedTriple_iff_realization.mp (readBTreeNodeGenProg_framedTriple hv hl_ns)
      rw [hrt] at hdl_st hdl_res
      simp only [show readBitsAt e.streamBase (e.sliceBitOff + e.valLaneBits) e.valLaneBits e.w
        s.mem = (extractBTreeSlice e nSlice s.mem).root from rfl,
        hdl_st, hdl_res, hnd_st, hnd_res, hnd_eq, clientResult_swarRankScalarProg] at *
      first
      | exact hrt ▸ hsafe
      | exact ⟨totalBits, nSlice, hv, hl_ns⟩
      | exact hcnt_le.trans_lt (Nat.sub_lt (Nat.mul_pos Nat.two_pos
          (Nat.zero_lt_of_lt hv.tMin_ge)) Nat.one_pos)
      | exact hkw_cnt
      | exact hlanes
      | exact Fits.of_le (hv.keysBits_le.trans_lt Nat.lt_two_pow_self)
          (Nat.mul_le_mul_right _ ((swarRank_le_cnt _ _ _ _ _).trans (hcnt_le.trans
            (Nat.sub_le _ _))))

private theorem btreeLocateHit_hit_facts {totalBits nSlice q : ℕ} {e : BTreeSliceEnv}
    {s : Memory.State} {mapFn : ℕ → Option ℕ}
    (hv : BTreeEnvValid e.w totalBits nSlice e s)
    (hrep : BTreeSliceRep e nSlice (extractBTreeSlice e nSlice s.mem) mapFn)
    (hq_lt : q < 2 ^ e.fpBits) :
    let loc := (Memory.spec 0).clientResult s (btreeLocateHitGenProg (e, q))
    loc.hitFlag ≠ 0 →
    (Memory.spec 0).clientState s (btreeLocateHitGenProg (e, q)) = s ∧
    BTreeLocateHitBody e nSlice (extractBTreeSlice e nSlice s.mem) mapFn q loc := fun hhit => by
  obtain ⟨loc, _, hres, hst, -, _, rfl, ⟨h0, _⟩ | ⟨_, hb⟩⟩ :=
    (btreeLocateHit_ft hv hrep hq_lt).exists_eq
  · exact absurd (hres ▸ h0) hhit
  · exact ⟨hst, hres ▸ hb⟩

/-- Parameter-free `O(1)` worst-case lookup program (`(1, val)` on hit, `(0, 0)` on miss). -/
def btreeLookupGenProg : BTreeSliceEnv × ℕ → Memory.Prog (ℕ × ℕ)
  | (e, q) => do
    let loc ← btreeLocateHitGenProg (e, q)
    if loc.hitFlag = 0 then
      pure (0, 0)
    else do
      let val ← laneGetGenProg ((e.valLaneBits, loc.node.valsWord), loc.rank)
      pure (1, val)

/-- Read-only `Memory.FramedTriple` specification of `btreeLookupGenProg` matching `mapFn q`. -/
theorem btreeLookupGenProg_framedTriple {w totalBits nSlice q : ℕ} {e : BTreeSliceEnv}
    {s : Memory.State} {mapFn : ℕ → Option ℕ}
    (hv : BTreeEnvValid w totalBits nSlice e s)
    (hrep : BTreeSliceRep e nSlice (extractBTreeSlice e nSlice s.mem) mapFn)
    (hq_lt : q < 2 ^ e.fpBits) :
    Memory.FramedTriple w s (btreeLookupGenProg (e, q)) 262 ∅ fun res t =>
      t = s ∧ res = match mapFn q with | some v => (1, v) | none => (0, 0) := by
  obtain ⟨loc, t', _, _, hloc_eq, _, rfl, hpost⟩ := (btreeLocateHit_ft hv hrep hq_lt).exists_eq
  unfold btreeLookupGenProg
  refine hloc_eq.call_eq (c₂ := 0) Set.Subset.rfl ?_
  rcases hpost with ⟨h0, hmap0, _, _⟩ | ⟨h1, _, _, _, _, _, _, _, _, hmap1, _, _⟩
  · rw [ite_eq_left h0, hmap0]
    exact .pure ⟨rfl, rfl⟩
  · rw [ite_eq_right (h1 ▸ Nat.one_ne_zero), laneGetGenProg_eq_pure, pure_bind, hmap1]
    exact .pure ⟨rfl, rfl⟩

/-- Uniform `Realizes .exact` certificate for `btreeLookupGenProg`. -/
theorem realizes_btreeLookupGen :
    Realizes .exact btreeLookupGenProg encode encode BTreeQueryPre (fun _ _ => 0) := by
  realize [realizes_btreeLocateHitGen, realizesBounded_laneGetGen.toRealizes] cases ⟨e, q⟩
  all_goals
    clear hwords hmem
    obtain ⟨totalBits, nSlice, mapFn, hv, hrep, hq_lt⟩ := h
    rcases hv.w_eq with rfl
    first
    | exact Fits.of_le hv.two_fits (by omega)
    | exact hv.valLaneBits_lt
    | (obtain ⟨_, _, _, _, hrc, hcnt_le, _⟩ := btreeLocateHit_hit_facts hv hrep hq_lt hc
       exact Fits.of_le (hv.valsBits_lt.trans Nat.lt_two_pow_self)
         (Nat.mul_le_mul_right _ (hrc.le.trans (hcnt_le.trans (Nat.sub_le _ _)))))

private theorem btreeMutate_framedTriple {w totalBits nSlice q : ℕ} {e : BTreeSliceEnv}
    {s : Memory.State} {mapFn mapFn' : ℕ → Option ℕ} {sl' : BTreeSlice}
    {body : BTreeLocateHit → Memory.Prog Unit}
    (hv : BTreeEnvValid w totalBits nSlice e s) (hwf : Memory.WellFormed w s)
    (hrep : BTreeSliceRep e nSlice (extractBTreeSlice e nSlice s.mem) mapFn)
    (hq_lt : q < 2 ^ e.fpBits)
    (hmiss : BTreeLocateMiss e (extractBTreeSlice e nSlice s.mem) mapFn q →
      sl' = extractBTreeSlice e nSlice s.mem ∧ mapFn' = mapFn)
    (hhit : ∀ loc, BTreeLocateHitBody e nSlice (extractBTreeSlice e nSlice s.mem) mapFn q loc →
      ∃ nd',
        body loc = writeBTreeNodeGenProg ((e, loc.leafIdx), nd') ∧
        nd'.metaWord < 2 ^ e.nodeMetaBits ∧
        nd'.keysWord < 2 ^ btreeKeysBits e ∧
        nd'.valsWord < 2 ^ btreeValsBits e ∧
        sl' = { extractBTreeSlice e nSlice s.mem with
          nodes := Function.update (extractBTreeSlice e nSlice s.mem).nodes loc.leafIdx nd' } ∧
        BTreeSliceRep e nSlice sl' mapFn') :
    Memory.FramedTriple w s
      (btreeLocateHitGenProg (e, q) >>= fun loc => if loc.hitFlag = 0 then pure () else body loc)
      274 (e.writeRegion totalBits) fun _ t =>
        Memory.WellFormed w t ∧ t.frontier = s.frontier ∧
        extractBTreeSlice e nSlice t.mem = sl' ∧
        BTreeSliceRep e nSlice (extractBTreeSlice e nSlice t.mem) mapFn' ∧
        (∀ off width,
          (off + width ≤ e.sliceBitOff ∨ e.sliceBitOff + btreeSliceBits e nSlice ≤ off) →
          readBitsAt e.streamBase off width w t.mem = readBitsAt e.streamBase off width w s.mem) ∧
        (∀ a, a ∉ e.writeRegion totalBits → t.mem a = s.mem a) := by
  obtain ⟨loc, _, _, _, hloc_eq, _, rfl, ⟨h0, hm⟩ | ⟨h1, hb⟩⟩ :=
    (btreeLocateHit_ft hv hrep hq_lt).exists_eq
  · refine hloc_eq.call_eq (c₂ := 12) (Set.empty_subset _) ?_
    rw [ite_eq_left h0]
    obtain ⟨hsl, hmf⟩ := hmiss hm
    exact .pure ⟨hwf, rfl, hsl.symm, hmf.symm ▸ hrep, fun _ _ _ => rfl, fun _ _ => rfl⟩
  · obtain ⟨nd', hbody, hm', hk', hv', hsl, hrep'⟩ := hhit loc hb
    refine hloc_eq.call_eq (c₂ := 12) (Set.empty_subset _) ?_
    rw [ite_eq_right (h1 ▸ Nat.one_ne_zero), hbody]
    exact (writeBTreeNodeGenProg_framedTriple hv hwf hb.2.1 hm' hk' hv').mono le_rfl
      fun _ t ⟨hwf', hfr', hslice, hdisj, hmem'⟩ =>
        ⟨hwf', hfr', hslice.trans hsl.symm, (hslice.trans hsl.symm).symm ▸ hrep',
          fun _ _ hd => hdisj _ _ (disjoint_slice_imp_disjoint_node hb.2.1 hd), hmem'⟩

/-- Parameter-free `O(1)` lazy leaf deletion program (`d = (e, q)`). -/
def btreeDeleteGenProg : BTreeSliceEnv × ℕ → Memory.Prog Unit
  | (e, q) => do
    let loc ← btreeLocateHitGenProg (e, q)
    if loc.hitFlag = 0 then
      pure ()
    else do
      let cnt ← pure (loc.node.metaWord / 2)
      let m' ← pure (1 + 2 * (cnt - 1))
      let k' ← wordDeleteAtGenProg ((e.fpBits + 2, loc.rank), loc.node.keysWord)
      let v' ← wordDeleteAtGenProg ((e.valLaneBits, loc.rank), loc.node.valsWord)
      writeBTreeNodeGenProg ((e, loc.leafIdx), ⟨m', k', v'⟩)

/-- `Memory.FramedTriple` specification of `btreeDeleteGenProg`, exposing the abstract `btreeDelete`
`extractBTreeSlice` equality, updating `mapFn` to `Function.update mapFn q none`, and
preserving `BTreeSliceRep` and disjoint bitstream bits. -/
theorem btreeDeleteGenProg_framedTriple {w totalBits nSlice q : ℕ} {e : BTreeSliceEnv}
    {s : Memory.State} {mapFn : ℕ → Option ℕ}
    (hv : BTreeEnvValid w totalBits nSlice e s) (hwf : Memory.WellFormed w s)
    (hrep : BTreeSliceRep e nSlice (extractBTreeSlice e nSlice s.mem) mapFn)
    (hq_lt : q < 2 ^ e.fpBits) :
    Memory.FramedTriple w s (btreeDeleteGenProg (e, q)) 274 (e.writeRegion totalBits) fun _ t =>
      Memory.WellFormed w t ∧
      t.frontier = s.frontier ∧
      extractBTreeSlice e nSlice t.mem =
        btreeDelete e.fpBits e.valLaneBits e.tMin (extractBTreeSlice e nSlice s.mem) q ∧
      BTreeSliceRep e nSlice (extractBTreeSlice e nSlice t.mem) (Function.update mapFn q none) ∧
      (∀ off width,
        (off + width ≤ e.sliceBitOff ∨ e.sliceBitOff + btreeSliceBits e nSlice ≤ off) →
        readBitsAt e.streamBase off width w t.mem = readBitsAt e.streamBase off width w s.mem) ∧
      (∀ a, a ∉ e.writeRegion totalBits → t.mem a = s.mem a) :=
  btreeMutate_framedTriple hv hwf hrep hq_lt
    (fun ⟨hmap0, hdel0, _⟩ => ⟨hdel0, funext fun x =>
      if hx : x = q then by simp only [hx, Function.update_self, hmap0]
      else Function.update_of_ne hx none mapFn⟩)
    fun loc ⟨hl_alloc, _, _, hrc, hcnt_le, _, hkw_cnt, hvw_cnt, _, hdel, _⟩ => by
      obtain ⟨halloc_le, ⟨ha0, _⟩ | ⟨ha_pos, T, hrt, hht, hT⟩⟩ := hrep
      · omega
      · obtain ⟨ha_eq, T', hrt', hht', _, hT'⟩ := btreeDelete_subtree_spec
          (Nat.le_of_succ_le hv.tMin_ge) hv.two_tMin_lt_pow ha_pos hrt hT hht.le hq_lt
        have hcnt_eq := Nat.sub_add_cancel (Nat.zero_lt_of_lt hrc)
        exact ⟨⟨1 + 2 * (metaCount loc.node.metaWord - 1),
            wordDeleteAt (e.fpBits + 2) loc.rank loc.node.keysWord,
            wordDeleteAt e.valLaneBits loc.rank loc.node.valsWord⟩,
          by simp only [wordDeleteAtGenProg_eq_pure, pure_bind, metaCount],
          (by omega : 1 + 2 * (metaCount loc.node.metaWord - 1) < 4 * e.tMin).trans_le
            hv.four_tMin_le_pow,
          (wordDeleteAt_lt (Nat.le_sub_one_of_lt hrc) (hcnt_eq.symm ▸ hkw_cnt)).trans_le
            (Nat.pow_le_pow_right Nat.two_pos (Nat.mul_le_mul_right _ (by omega))),
          (wordDeleteAt_lt (Nat.le_sub_one_of_lt hrc) (hcnt_eq.symm ▸ hvw_cnt)).trans_le
            (Nat.pow_le_pow_right Nat.two_pos (Nat.mul_le_mul_right _ (by omega))),
          hdel, ha_eq ▸ halloc_le, Or.inr ⟨ha_eq ▸ ha_pos, T', hrt', hht' ▸ hht, hT'⟩⟩

/-- Uniform `Realizes .exact` certificate for `btreeDeleteGenProg`. -/
theorem realizes_btreeDeleteGen :
    Realizes .exact btreeDeleteGenProg encode encode BTreeQueryPre (fun _ _ => 0) := by
  realize [realizes_btreeLocateHitGen, realizesBounded_wordDeleteAtGen.toRealizes,
    realizes_writeBTreeNodeGen] cases ⟨e, q⟩
  all_goals
    clear hwords hmem
    obtain ⟨totalBits, nSlice, mapFn, hv, hrep, hq_lt⟩ := h
    rcases hv.w_eq with rfl
    first
    | exact Fits.of_le hv.two_fits (by omega)
    | exact Fits.of_le (hv.fpBits_add_two_lt.trans Nat.lt_two_pow_self) (by omega)
    | (obtain ⟨hst, _, hl_ns, _, hrc, hcnt_le, hm_nd, hkw_cnt, hvw_cnt, _⟩ :=
         btreeLocateHit_hit_facts hv hrep hq_lt hc
       have hcnt_pos : 0 < _ / 2 := Nat.zero_lt_of_lt hrc
       have hcnt_eq := Nat.sub_add_cancel hcnt_pos
       first
       | exact hcnt_pos
       | exact hst.symm ▸ ⟨totalBits, nSlice, hv, hl_ns⟩
       | exact (by omega : 1 + 2 * (_ / 2 - 1) ≤ _).trans_lt
           (hm_nd.trans_le (Nat.pow_le_pow_right Nat.two_pos hv.nodeMetaBits_le))
       | exact ⟨metaCount _ - 1, Nat.add_pos_right _ Nat.two_pos, Nat.le_sub_one_of_lt hrc,
           hcnt_eq.symm ▸ (Nat.mul_le_mul_right _ (hcnt_le.trans (Nat.sub_le _ _))).trans_lt
             hv.keysBits_lt, hcnt_eq.symm ▸ hkw_cnt⟩
       | exact ⟨metaCount _ - 1, hv.valLaneBits_pos, Nat.le_sub_one_of_lt hrc,
           hcnt_eq.symm ▸ (Nat.mul_le_mul_right _ (hcnt_le.trans (Nat.sub_le _ _))).trans_lt
             hv.valsBits_lt, hcnt_eq.symm ▸ hvw_cnt⟩)

/-- Parameter-free `O(1)` in-place leaf value update program (`d = (e, (q, newVal))`). -/
def btreeUpdateGenProg : BTreeSliceEnv × (ℕ × ℕ) → Memory.Prog Unit
  | (e, (q, newVal)) => do
    let loc ← btreeLocateHitGenProg (e, q)
    if loc.hitFlag = 0 then
      pure ()
    else do
      let v' ← wordUpdateAtGenProg (((e.valLaneBits, loc.rank), newVal), loc.node.valsWord)
      writeBTreeNodeGenProg ((e, loc.leafIdx), ⟨loc.node.metaWord, loc.node.keysWord, v'⟩)

/-- `Memory.FramedTriple` specification of `btreeUpdateGenProg`, exposing the abstract `btreeUpdate`
`extractBTreeSlice` equality and preserving `BTreeSliceRep` and disjoint bitstream bits under
in-place conditional update of `mapFn q` to `some newVal`. -/
theorem btreeUpdateGenProg_framedTriple {w totalBits nSlice q newVal : ℕ} {e : BTreeSliceEnv}
    {s : Memory.State} {mapFn : ℕ → Option ℕ}
    (hv : BTreeEnvValid w totalBits nSlice e s) (hwf : Memory.WellFormed w s)
    (hrep : BTreeSliceRep e nSlice (extractBTreeSlice e nSlice s.mem) mapFn)
    (hq_lt : q < 2 ^ e.fpBits) (hval : newVal < 2 ^ e.valLaneBits) :
    let mapFn' := if (mapFn q).isSome then Function.update mapFn q (some newVal) else mapFn
    Memory.FramedTriple w s (btreeUpdateGenProg (e, (q, newVal))) 274 (e.writeRegion totalBits)
      fun _ t =>
        Memory.WellFormed w t ∧
        t.frontier = s.frontier ∧
        extractBTreeSlice e nSlice t.mem =
          btreeUpdate e.fpBits e.valLaneBits e.tMin (extractBTreeSlice e nSlice s.mem) q newVal ∧
        BTreeSliceRep e nSlice (extractBTreeSlice e nSlice t.mem) mapFn' ∧
        (∀ off width,
          (off + width ≤ e.sliceBitOff ∨ e.sliceBitOff + btreeSliceBits e nSlice ≤ off) →
          readBitsAt e.streamBase off width w t.mem = readBitsAt e.streamBase off width w s.mem) ∧
        (∀ a, a ∉ e.writeRegion totalBits → t.mem a = s.mem a) :=
  btreeMutate_framedTriple hv hwf hrep hq_lt
    (fun ⟨hmap0, _, hupd0⟩ => ⟨hupd0 newVal, by
      simp only [hmap0, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]⟩)
    fun loc ⟨hl_alloc, _, _, hrc, hcnt_le, hm_nd, hkw_cnt, hvw_cnt, _, _, hupd⟩ => by
      obtain ⟨halloc_le, ⟨ha0, _⟩ | ⟨ha_pos, T, hrt, hht, hT⟩⟩ := hrep
      · omega
      · obtain ⟨ha_eq, T', hrt', hht', _, hT'⟩ := btreeUpdate_subtree_spec
          (Nat.le_of_succ_le hv.tMin_ge) hv.two_tMin_lt_pow ha_pos hrt hT hht.le hq_lt hval
        exact ⟨⟨loc.node.metaWord, loc.node.keysWord,
            wordUpdateAt e.valLaneBits loc.rank newVal loc.node.valsWord⟩,
          by rw [wordUpdateAtGenProg_eq_pure, pure_bind], hm_nd,
          hkw_cnt.trans_le (Nat.pow_le_pow_right Nat.two_pos
            (Nat.mul_le_mul_right _ (hcnt_le.trans (Nat.sub_le _ _)))),
          (wordUpdateAt_lt hrc hval hvw_cnt).trans_le (Nat.pow_le_pow_right Nat.two_pos
            (Nat.mul_le_mul_right _ (hcnt_le.trans (Nat.sub_le _ _)))),
          hupd newVal, ha_eq ▸ halloc_le, Or.inr ⟨ha_eq ▸ ha_pos, T', hrt', hht' ▸ hht, hT'⟩⟩

/-- Uniform `Realizes .exact` certificate for `btreeUpdateGenProg`. -/
theorem realizes_btreeUpdateGen :
    Realizes .exact btreeUpdateGenProg encode encode BTreeUpdatePre (fun _ _ => 0) := by
  realize [realizes_btreeLocateHitGen, realizesBounded_wordUpdateAtGen.toRealizes,
    realizes_writeBTreeNodeGen] cases ⟨e, q, newVal⟩
  all_goals
    clear hwords hmem
    obtain ⟨totalBits, nSlice, mapFn, hv, hrep, hq_lt, hval⟩ := h
    rcases hv.w_eq with rfl
    first
    | exact ⟨totalBits, nSlice, mapFn, hv, hrep, hq_lt⟩
    | (obtain ⟨hst, _, hl_ns, _, hrc, hcnt_le, _, _, hvw_cnt, _⟩ :=
         btreeLocateHit_hit_facts hv hrep hq_lt hc
       first
       | exact ⟨metaCount _, hv.valLaneBits_pos, hrc,
           (Nat.mul_le_mul_right _ (hcnt_le.trans (Nat.sub_le _ _))).trans_lt hv.valsBits_lt,
           hval, hvw_cnt⟩
       | exact hst.symm ▸ ⟨totalBits, nSlice, hv, hl_ns⟩)

private abbrev witnessEnv : BTreeSliceEnv := ⟨128, 0, 0, 4, 6, 4, 3⟩

private theorem witnessEnv_valid (mem : ℕ → ℕ) :
    BTreeEnvValid 128 1500 4 witnessEnv { mem, frontier := 30 } :=
  (by constructor <;> decide :
    BTreeEnvValid 128 1500 4 witnessEnv { mem := fun _ => 0, frontier := 30 }).of_frontier le_rfl

private example :
    ∃ (e : BTreeSliceEnv) (s : Memory.State),
      BTreeResetPre 128 e s ∧
      ∃ s',
        Memory.FramedTriple 128 s (btreeResetGenProg e) 8 (e.writeRegion 1500)
          (fun _ t => t = s') ∧
        BTreeQueryPre 128 (e, 3) s' ∧
        Memory.FramedTriple 128 s' (btreeLookupGenProg (e, 3)) 262 ∅
          (fun r t => r = (0, 0) ∧ t = s') := by
  let s : Memory.State := { mem := fun _ => 0, frontier := 30 }
  have hv := witnessEnv_valid (fun _ => 0)
  obtain ⟨_, t', _, _, hft, _, _, hfr', _, _, hrep', _, _⟩ :=
    (btreeResetGenProg_framedTriple hv ⟨by decide, fun _ => Nat.two_pow_pos 128⟩).exists_eq
  have hv' := hv.of_frontier hfr'.symm.le
  exact ⟨witnessEnv, s, ⟨1500, 4, hv⟩, t', hft.mono le_rfl fun _ _ h => h.2,
    ⟨1500, 4, fun _ => none, hv', hrep', by decide⟩,
    (btreeLookupGenProg_framedTriple (q := 3) hv' hrep' (by decide)).mono
      le_rfl fun _ _ h => ⟨h.2, h.1⟩⟩

private theorem btree_nonempty_witness :
    ∃ s : Memory.State,
      BTreeEnvValid 128 1500 4 witnessEnv s ∧ Memory.WellFormed 128 s ∧
      BTreeSliceRep witnessEnv 4 (extractBTreeSlice witnessEnv 4 s.mem)
        (fun q => if q = 3 then some 5 else none) := by
  let s0 : Memory.State :=
    { mem := writeBitsAt 0 6 6 128 (writeBitsAt 0 0 6 128 (fun _ => 0) 1) 0, frontier := 30 }
  let s1 : Memory.State :=
    { mem := writeBTreeNodeMem witnessEnv s0.mem 0 ⟨3, 3, 5⟩, frontier := 30 }
  have hwf0 : Memory.WellFormed 128 s0 :=
    ((Memory.WellFormed.writeBitsAt (base := 0) (bitPos := 0)
      (⟨by decide, fun _ => Nat.two_pow_pos 128⟩ :
        Memory.WellFormed 128 { mem := fun _ => 0, frontier := 30 })
      (by decide : 6 ≤ 128) 1).writeBitsAt (base := 0) (bitPos := 6) (by decide : 6 ≤ 128) 0)
  have hwf1 : Memory.WellFormed 128 s1 :=
    ((hwf0.writeBitsAt (base := 0) (bitPos := btreeNodeOff witnessEnv 0) (by decide : 4 ≤ 128)
      3).writeBitsAt (base := 0) (bitPos := btreeNodeKeysOff witnessEnv 0) (by decide : 36 ≤ 128)
      3).writeBitsAt (by decide) 5
  obtain ⟨hslice, -, -⟩ := writeBTreeNodeMem_eq_extract (witnessEnv_valid s0.mem)
    (by decide : 0 < 4) (nd := ⟨3, 3, 5⟩) (by decide) (by decide) (by decide)
  have ha1 : (extractBTreeSlice witnessEnv 4 s1.mem).alloc = 1 :=
    (congrArg BTreeSlice.alloc hslice).trans
      ((readBitsAt_writeBitsAt_of_disjoint (by decide : 0 < 128) (Or.inr le_rfl) _ _).trans
        (readBitsAt_writeBitsAt_self 0 0 6 128 _ (by decide : 1 < 2 ^ 6)))
  have hr0 : (extractBTreeSlice witnessEnv 4 s1.mem).root = 0 :=
    (congrArg BTreeSlice.root hslice).trans
      (readBitsAt_writeBitsAt_self 0 6 6 128 _ (by decide : 0 < 2 ^ 6))
  have hnd0 : (extractBTreeSlice witnessEnv 4 s1.mem).nodes 0 = ⟨3, 3, 5⟩ := by
    rw [hslice]
    simp only [Function.update_self]
  refine ⟨s1, witnessEnv_valid s1.mem, hwf1, ha1.symm ▸ by decide, Or.inr ⟨ha1.symm ▸ by decide,
    .leaf 0 1, hr0.symm, hMaxBTree_eq ▸ by decide,
    ha1.symm ▸ by decide, hnd0 ▸ by decide, by decide, hnd0 ▸ by decide, hnd0 ▸ by decide,
    fun | 0, _ => hnd0 ▸ by decide | _ + 1, hj => by omega,
    fun _ _ _ _ => by omega, fun q _ _ => ?_⟩⟩
  by_cases hq : q = 3
  · exact Or.inl ⟨0, by decide, hq ▸ hnd0 ▸ by decide, by
      simp only [hq, ↓reduceIte, hnd0]
      decide⟩
  · exact Or.inr ⟨fun
      | 0, _ => hnd0 ▸ (by simpa only [show laneGet 6 3 0 = 3 from by decide] using Ne.symm hq)
      | _ + 1, hr => by omega,
      by simp only [hq, ↓reduceIte]⟩

private example :
    ∃ (e : BTreeSliceEnv) (s1 s2 s3 : Memory.State),
      BTreeQueryPre 128 (e, 3) s1 ∧
      Memory.FramedTriple 128 s1 (btreeLookupGenProg (e, 3)) 262 ∅
        (fun r t => r = (1, 5) ∧ t = s1) ∧
      BTreeUpdatePre 128 (e, (3, 9)) s1 ∧
      Memory.FramedTriple 128 s1 (btreeUpdateGenProg (e, (3, 9))) 274 (e.writeRegion 1500)
        (fun _ t => t = s2) ∧ s2.mem ≠ s1.mem ∧
      Memory.FramedTriple 128 s2 (btreeLookupGenProg (e, 3)) 262 ∅
        (fun r t => r = (1, 9) ∧ t = s2) ∧
      BTreeQueryPre 128 (e, 3) s2 ∧
      Memory.FramedTriple 128 s2 (btreeDeleteGenProg (e, 3)) 274 (e.writeRegion 1500)
        (fun _ t => t = s3) ∧
      Memory.FramedTriple 128 s3 (btreeLookupGenProg (e, 3)) 262 ∅
        (fun r t => r = (0, 0) ∧ t = s3) ∧
      (∀ off width,
        (off + width ≤ e.sliceBitOff ∨ e.sliceBitOff + btreeSliceBits e 4 ≤ off) →
        readBitsAt e.streamBase off width 128 s3.mem =
          readBitsAt e.streamBase off width 128 s1.mem) := by
  obtain ⟨s1, hv1, hwf1, hrep1⟩ := btree_nonempty_witness
  obtain ⟨_, s2, _, _, hupd, _, hwf2, hfr2, -, hrep2, hdisj1, _⟩ :=
    (btreeUpdateGenProg_framedTriple (q := 3) (newVal := 9)
      hv1 hwf1 hrep1 (by decide) (by decide : 9 < 2 ^ 6)).exists_eq
  have hv2 := hv1.of_frontier hfr2.symm.le
  obtain ⟨_, s3, _, _, hdel, _, _, hfr3, -, hrep3, hdisj2, _⟩ :=
    (btreeDeleteGenProg_framedTriple (q := 3) hv2 hwf2 hrep2 (by decide)).exists_eq
  have hv3 := hv2.of_frontier hfr3.symm.le
  have hlk1 := btreeLookupGenProg_framedTriple (q := 3) hv1 hrep1 (by decide)
  have hlk2 := btreeLookupGenProg_framedTriple (q := 3) hv2 hrep2 (by decide)
  have hne : s2.mem ≠ s1.mem := fun hmem => by
    have h2 := hlk2.post.2
    rw [Memory.State.ext hmem hfr2, hlk1.post.2] at h2
    simp only [↓reduceIte, Function.update_self, Option.isSome_some] at h2
    exact (by decide : (1, 5) ≠ (1, 9)) h2
  exact ⟨witnessEnv, s1, s2, s3, ⟨1500, 4, _, hv1, hrep1, by decide⟩,
    hlk1.mono le_rfl fun _ _ h => ⟨h.2, h.1⟩,
    ⟨1500, 4, _, hv1, hrep1, by decide, by decide⟩, hupd.mono le_rfl fun _ _ h => h.2, hne,
    hlk2.mono le_rfl fun _ _ ⟨ht, hr⟩ =>
      ⟨by simpa only [↓reduceIte, Function.update_self, Option.isSome_some] using hr, ht⟩,
    ⟨1500, 4, _, hv2, hrep2, by decide⟩, hdel.mono le_rfl fun _ _ h => h.2,
    (btreeLookupGenProg_framedTriple (q := 3) hv3 hrep3 (by decide)).mono le_rfl fun _ _ ⟨ht, hr⟩ =>
      ⟨by simpa only [Function.update_self] using hr, ht⟩,
    fun off width hd => (hdisj2 off width hd).trans (hdisj1 off width hd)⟩

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootBTree

end
