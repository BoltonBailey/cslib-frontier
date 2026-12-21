/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsLevelDesc
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootPool.Base
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.StrideOmega

/-!
# Subtree Slot-Code Packing and Runtime Bit-Offset Decoding (`decodeSlotProg`)

Intermediate Word-RAM realization step toward `#5349` ([LiLiangYuZhou2024],
[arXiv:2310.20536v1, Section 5](https://arxiv.org/html/2310.20536v1#S5)). Provides the compact
`3 * qB`-bit subtree slot codes `(ℓ, r, s)` and parameter-free Word-RAM decoders resolving active
codes (`1 ≤ ℓ ≤ depth + 1`) to physical bit offsets inside `streamBase`:

1. **Compact slot-code arithmetic (`packSlotCode`, `slotCodeSlot`, `slotCodeRelNode`,
   `slotCodeLevel`)**: reversible `3 * qB`-bit packing (`0` reserved as sentinel) with round-trip
   `slotCode_packSlotCode` and injectivity `packSlotCode_inj`.
2. **Root-pool slot decoder (`decodePoolSlotProg`)**: resolves a logical root-pool slot `(u₁, s)`
   in `cost ≤ 4` read-only memory operations (`readDirFieldGenProg`), matching
   `decodePoolSlotOff` (`RootPool.poolSlotOf`).
3. **Full slot-code decoder (`decodeSlotProg`)**: extracts `(ℓ, r, s)` via bit masking/shifts and
   dispatches between the level-1 root pool (`ℓ ≤ 1`), internal levels (`1 < ℓ < depth` via
   `readLevelDescGenProg`), leaf slots (`ℓ = depth`), and strict-ancestor external table entries
   (`depth < ℓ` via `readExtSlotLvl`/`readExtSlotIdx`) in `cost ≤ 52` read-only memory operations.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.ValPerm.packSlotCode`,
  `slotCodeSlot`, `slotCodeRelNode`, `slotCodeLevel`: `3 * qB`-bit slot-code codec.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.ValPerm.SlotDecodeCfg`,
  `encSlotDecodeCfg`: `24`-word runtime descriptor and `WordEncoding`.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.ValPerm.decodePoolSlotOff`,
  `PoolSlotValid`, `readExtSlotLvl`, `readExtSlotIdx`, `decodeSlotOff`: pure bit-offset decoders
  and per-slot validity predicates.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.ValPerm.SlotDecodeLayout`,
  `ValidActiveSlotCode`, `DecodePoolSlotPre`, `DecodeSlotPre`: layout, active-code, and safety
  predicates.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.ValPerm.decodePoolSlotProg`,
  `decodeSlotProg`: parameter-free `Memory.Prog` decoders.

## Main results

* `packSlotCode_lt`, `slotCode_packSlotCode`, `packSlotCode_inj`: width bound, decoding round-trip,
  and injectivity for `packSlotCode`.
* `realizes_decodePoolSlot`, `decodePoolSlot_framedTriple`: `Realizes .exact` (`work = 0`) and
  `Memory.FramedTriple` (`cost ≤ 4`, read-only `∅`) for `decodePoolSlotProg`.
* `realizes_decodeSlot`, `decodeSlot_framedTriple`: `Realizes .exact` (`work = 0`) and
  `Memory.FramedTriple` (`cost ≤ 52`, read-only `∅`) for `decodeSlotProg`.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.ValPerm

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsCoordSpec
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsLevelDesc
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootPool

/-! ## Section 1: Compact Slot-Code Packing -/

/-- Pack `(ℓ, r, s)` into a `3 * qB`-bit subtree slot code (`0` when `ℓ = r = s = 0` is reserved
as the fresh-insert sentinel code). -/
@[expose] def packSlotCode (qB ℓ r s : ℕ) : ℕ :=
  s + (r <<< qB) + (ℓ <<< (2 * qB))

/-- Extract the slot index `s < 2 ^ qB` from a compact slot code. -/
@[expose] def slotCodeSlot (qB code : ℕ) : ℕ :=
  code % 2 ^ qB

/-- Extract the relative node index `r < 2 ^ qB` from a compact slot code. -/
@[expose] def slotCodeRelNode (qB code : ℕ) : ℕ :=
  (code / 2 ^ qB) % 2 ^ qB

/-- Extract the tree level `ℓ` (`0` for fresh sentinel, `1 ≤ ℓ ≤ depth` for subtree slots,
`depth < ℓ` for external strict-ancestor slots). -/
@[expose] def slotCodeLevel (qB code : ℕ) : ℕ :=
  code / 2 ^ (2 * qB)

private theorem slotCode_low_lt {qB r s : ℕ} (hr : r < 2 ^ qB) (hs : s < 2 ^ qB) :
    s + r * 2 ^ qB < 2 ^ (2 * qB) := by
  have hp2 : 2 ^ (2 * qB) = 2 ^ qB * 2 ^ qB := by rw [two_mul, Nat.pow_add]
  have hm : (r + 1) * 2 ^ qB ≤ 2 ^ qB * 2 ^ qB := Nat.mul_le_mul_right _ hr
  rw [Nat.add_mul, Nat.one_mul, ← hp2] at hm
  omega

/-- Strict `3 * qB`-bit width bound for `packSlotCode` when `ℓ, r, s < 2 ^ qB`. -/
theorem packSlotCode_lt {qB ℓ r s : ℕ} (hℓ : ℓ < 2 ^ qB) (hr : r < 2 ^ qB) (hs : s < 2 ^ qB) :
    packSlotCode qB ℓ r s < 2 ^ (3 * qB) := by
  dsimp only [packSlotCode]
  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq]
  have hp3 : 2 ^ (3 * qB) = 2 ^ qB * 2 ^ (2 * qB) := by
    rw [show 3 * qB = qB + 2 * qB by omega, Nat.pow_add]
  have hsr := slotCode_low_lt hr hs
  have hm : (ℓ + 1) * 2 ^ (2 * qB) ≤ 2 ^ qB * 2 ^ (2 * qB) := Nat.mul_le_mul_right _ hℓ
  rw [Nat.add_mul, Nat.one_mul, ← hp3] at hm
  omega

/-- Round-trip extraction identities for `slotCodeSlot`, `slotCodeRelNode`, and
`slotCodeLevel` on `packSlotCode`. -/
theorem slotCode_packSlotCode {qB ℓ r s : ℕ} (hr : r < 2 ^ qB) (hs : s < 2 ^ qB) :
    slotCodeSlot qB (packSlotCode qB ℓ r s) = s ∧
    slotCodeRelNode qB (packSlotCode qB ℓ r s) = r ∧
    slotCodeLevel qB (packSlotCode qB ℓ r s) = ℓ := by
  dsimp only [packSlotCode, slotCodeSlot, slotCodeRelNode, slotCodeLevel]
  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq]
  have hp2 : 2 ^ (2 * qB) = 2 ^ qB * 2 ^ qB := by rw [two_mul, Nat.pow_add]
  have hsr := slotCode_low_lt hr hs
  have hcomb : s + r * 2 ^ qB + ℓ * 2 ^ (2 * qB) = s + (r + ℓ * 2 ^ qB) * 2 ^ qB := by
    rw [hp2, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
  refine ⟨?_, ?_, ?_⟩
  · rw [hcomb, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hs]
  · rw [hcomb, Nat.add_mul_div_right _ _ (Nat.two_pow_pos qB), Nat.div_eq_of_lt hs, zero_add,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
  · rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos (2 * qB)), Nat.div_eq_of_lt hsr, zero_add]

/-- Injectivity of `packSlotCode qB ℓ r s` when `r, s < 2 ^ qB`. -/
theorem packSlotCode_inj {qB ℓ₁ r₁ s₁ ℓ₂ r₂ s₂ : ℕ}
    (hr₁ : r₁ < 2 ^ qB) (hs₁ : s₁ < 2 ^ qB) (hr₂ : r₂ < 2 ^ qB) (hs₂ : s₂ < 2 ^ qB)
    (heq : packSlotCode qB ℓ₁ r₁ s₁ = packSlotCode qB ℓ₂ r₂ s₂) :
    ℓ₁ = ℓ₂ ∧ r₁ = r₂ ∧ s₁ = s₂ := by
  obtain ⟨hs1, hr1, hℓ1⟩ := slotCode_packSlotCode (ℓ := ℓ₁) hr₁ hs₁
  obtain ⟨hs2, hr2, hℓ2⟩ := slotCode_packSlotCode (ℓ := ℓ₂) hr₂ hs₂
  exact ⟨hℓ1.symm.trans (heq ▸ hℓ2), hr1.symm.trans (heq ▸ hr2), hs1.symm.trans (heq ▸ hs2)⟩

/-! ## Section 2: `SlotDecodeCfg`, Pure Bit-Offset Spec, and Layout Validity -/

/-- Runtime descriptor for decoding compact `3 * shiftBits`-bit slot codes
`packSlotCode shiftBits ℓ r s` (`1 ≤ ℓ ≤ depth` for subtree slots rooted at `subRoot`, plus
`ℓ = depth + 1` for external strict-ancestor slots in `extTabBitOff`) into physical bit offsets
inside `streamBase`. -/
structure SlotDecodeCfg where
  /-- Per-component bit width `qB` of `(ℓ, r, s)`. -/
  shiftBits : ℕ
  /-- Subtree depth `depth` (`ℓ = depth` selects leaf slots). -/
  depth : ℕ
  /-- Owning level-1 root index `u₁ < pool.numRoots`. -/
  rootU1 : ℕ
  /-- Subtree root node index inside level `cumBranchBits1`. -/
  subRoot : ℕ
  /-- Cumulative branch-bit offset of `subRoot`'s level. -/
  cumBranchBits1 : ℕ
  /-- Leaf branching shift from `cumBranchBits1` to the leaf level. -/
  leafSubShift : ℕ
  /-- Starting bit offset of the `LevelDesc` descriptor table. -/
  descBaseOff : ℕ
  /-- Uniform bit width `descFieldBits` of each `LevelDesc` and external-table field. -/
  descFieldBits : ℕ
  /-- Starting bit offset of the external strict-ancestor slot table. -/
  extTabBitOff : ℕ
  /-- Number of entries in the external strict-ancestor slot table. -/
  extTabCap : ℕ
  /-- Starting bit offset of the internal subtree payload region. -/
  payloadBaseOff : ℕ
  /-- Starting bit offset of the leaf-slot payload array. -/
  leafSlotsBaseOff : ℕ
  /-- Number of logical slots per leaf bucket. -/
  leafN : ℕ
  /-- Stride `mSp` in bits of each leaf value slot. -/
  mSp : ℕ
  /-- Embedded shared root-pool environment (`10` words). -/
  pool : RootPoolEnv
  deriving DecidableEq

/-- Machine word width `w` projected from `d.pool`. -/
abbrev SlotDecodeCfg.w (d : SlotDecodeCfg) : ℕ := d.pool.w

/-- Bitstream base word address projected from `d.pool`. -/
abbrev SlotDecodeCfg.streamBase (d : SlotDecodeCfg) : ℕ := d.pool.streamBase

/-- Full value bit width `⌈log₂ V⌉` projected from `d.pool`. -/
abbrev SlotDecodeCfg.valBitsFull (d : SlotDecodeCfg) : ℕ := d.pool.valBits

/-- Faithful `24`-word register encoding of `SlotDecodeCfg`. -/
word_enc_structure encSlotDecodeCfg : SlotDecodeCfg where
  shiftBits : wordWords, depth : wordWords, rootU1 : wordWords, subRoot : wordWords,
  cumBranchBits1 : wordWords, leafSubShift : wordWords, descBaseOff : wordWords,
  descFieldBits : wordWords, extTabBitOff : wordWords, extTabCap : wordWords,
  payloadBaseOff : wordWords, leafSlotsBaseOff : wordWords, leafN : wordWords,
  mSp : wordWords, pool : encRootPoolEnv

instance : WordEncoding SlotDecodeCfg := ⟨24, encSlotDecodeCfg⟩

/-- Pure physical bit offset of logical slot `s` in root `u1` of `p`. -/
@[expose] def decodePoolSlotOff (p : RootPoolEnv) (u1 s : ℕ) (mem : ℕ → ℕ) : ℕ :=
  p.valPoolBitOff + poolSlotOf p mem u1 s * p.valBits

/-- Per-slot directory bounds certificate for `decodePoolSlotOff p u1 s mem`. -/
@[expose] def PoolSlotValid (p : RootPoolEnv) (u1 s : ℕ) (mem : ℕ → ℕ) : Prop :=
  let q_b := readDirField p mem (dirSlabCntIdx u1)
  let slabLim := q_b * p.slabSize
  s ≤ p.tableCap1 ∧ slabLim ≤ p.tableCap1 ∧
  (s < slabLim →
    readDirField p mem (dirRootSlabIdx p u1 (s / p.slabSize)) * p.slabSize +
      s % p.slabSize < p.poolCap) ∧
  (¬ s < slabLim →
    s - slabLim < 2 * p.slabSize ∧
    readDirField p mem (dirRootTailPosIdx p u1 (s - slabLim)) < p.poolCap)

/-- Pure reader for external-table entry `s`'s ancestor level `jExt`. -/
@[expose] def readExtSlotLvl (dec : SlotDecodeCfg) (mem : ℕ → ℕ) (s : ℕ) : ℕ :=
  readBitsAt dec.streamBase (dec.extTabBitOff + s * (4 * dec.descFieldBits))
    dec.descFieldBits dec.w mem

/-- Pure reader for external-table entry `s`'s slot index `sExt`. -/
@[expose] def readExtSlotIdx (dec : SlotDecodeCfg) (mem : ℕ → ℕ) (s : ℕ) : ℕ :=
  readBitsAt dec.streamBase
    (dec.extTabBitOff + s * (4 * dec.descFieldBits) + dec.descFieldBits)
    dec.descFieldBits dec.w mem

/-- Pure physical bit offset decoded from an active slot code `code`. -/
@[expose] def decodeSlotOff (dec : SlotDecodeCfg) (mem : ℕ → ℕ) (code : ℕ) : ℕ :=
  let qB := dec.shiftBits
  let s := slotCodeSlot qB code
  let r := slotCodeRelNode qB code
  let ℓ := slotCodeLevel qB code
  if ℓ ≤ 1 then
    decodePoolSlotOff dec.pool dec.rootU1 s mem
  else if ℓ < dec.depth then
    let dℓ := readLevelDescPure ⟨dec.streamBase, dec.descBaseOff, dec.descFieldBits, dec.w, ℓ⟩ mem
    let u := (dec.subRoot <<< (dℓ.cumBranchBits - dec.cumBranchBits1)) + r
    let basePay := dec.payloadBaseOff + dℓ.cumPayloadQuotBits +
      dℓ.cumPayloadSlots * dec.valBitsFull
    let slotB := dℓ.quotBits + dec.valBitsFull
    basePay + u * (dℓ.tableCap * slotB) + s * slotB + dℓ.quotBits
  else if ℓ = dec.depth then
    let u := (dec.subRoot <<< dec.leafSubShift) + r
    dec.leafSlotsBaseOff + (u * dec.leafN + s) * dec.mSp
  else
    let jExt := readExtSlotLvl dec mem s
    let sExt := readExtSlotIdx dec mem s
    if jExt ≤ 1 then
      decodePoolSlotOff dec.pool dec.rootU1 sExt mem
    else
      let dj := readLevelDescPure
        ⟨dec.streamBase, dec.descBaseOff, dec.descFieldBits, dec.w, jExt⟩ mem
      let u := dec.subRoot >>> (dec.cumBranchBits1 - dj.cumBranchBits)
      let basePay := dec.payloadBaseOff + dj.cumPayloadQuotBits +
        dj.cumPayloadSlots * dec.valBitsFull
      let slotB := dj.quotBits + dec.valBitsFull
      basePay + u * (dj.tableCap * slotB) + sExt * slotB + dj.quotBits

/-- Static layout bounds for `SlotDecodeCfg` within `[dec.streamBase, s.frontier)`. -/
structure SlotDecodeLayout (w totalBits : ℕ) (dec : SlotDecodeCfg) (s : Memory.State) : Prop where
  /-- Embedded root-pool environment is valid inside `[0, totalBits]`. -/
  pool_valid : RootPoolEnvValid w totalBits 0 dec.pool
  /-- Three `shiftBits`-wide components pack inside one machine word (`3 * qB ≤ w`). -/
  three_shiftBits_le : 3 * dec.shiftBits ≤ w
  /-- Level descriptor and external-table fields have positive width (`1 ≤ descFieldBits`). -/
  descFieldBits_pos : 1 ≤ dec.descFieldBits
  /-- Level descriptor and external-table fields fit in a machine word. -/
  descFieldBits_le : dec.descFieldBits ≤ w
  /-- Level-descriptor table `(0 .. depth)` fits inside `[0, totalBits]`. -/
  desc_bd : dec.descBaseOff + (dec.depth + 1) * (24 * dec.descFieldBits) ≤ totalBits
  /-- External strict-ancestor slot table fits inside `[0, totalBits]`. -/
  extTab_bd : dec.extTabBitOff + dec.extTabCap * (4 * dec.descFieldBits) ≤ totalBits
  /-- Owning level-1 root index lies in `[0, dec.pool.numRoots)`. -/
  rootU1_lt : dec.rootU1 < dec.pool.numRoots
  /-- Total bitstream bit length fits strictly inside a `w`-bit register. -/
  fit_totalBits : Fits w totalBits
  /-- Padded bitstream words lie within `s.frontier`. -/
  streamEnd_le_frontier : dec.streamBase + BitPackedArray.packedWords totalBits 1 w ≤ s.frontier

/-- Per-code arithmetic and bounds certificate for a valid active slot code. -/
structure ValidActiveSlotCode (w totalBits : ℕ) (dec : SlotDecodeCfg) (mem : ℕ → ℕ)
    (code : ℕ) : Prop where
  /-- Decoded physical bit offset lies strictly below `totalBits`. -/
  off_lt : decodeSlotOff dec mem code < totalBits
  /-- Root-pool slot validity when `ℓ ≤ 1`. -/
  lvl1_ok : slotCodeLevel dec.shiftBits code ≤ 1 →
    PoolSlotValid dec.pool dec.rootU1 (slotCodeSlot dec.shiftBits code) mem
  /-- Internal-level `Fits` bounds when `2 ≤ ℓ < depth`. -/
  inner_ok : 2 ≤ slotCodeLevel dec.shiftBits code → slotCodeLevel dec.shiftBits code < dec.depth →
    let ℓ := slotCodeLevel dec.shiftBits code
    let r := slotCodeRelNode dec.shiftBits code
    let dℓ := readLevelDescPure ⟨dec.streamBase, dec.descBaseOff, dec.descFieldBits, dec.w, ℓ⟩ mem
    dec.cumBranchBits1 ≤ dℓ.cumBranchBits ∧
    Fits w ((dec.subRoot <<< (dℓ.cumBranchBits - dec.cumBranchBits1)) + r) ∧
    Fits w (dℓ.quotBits + dec.valBitsFull) ∧
    Fits w (dℓ.tableCap * (dℓ.quotBits + dec.valBitsFull))
  /-- Leaf-level `Fits` bounds when `2 ≤ ℓ` and `ℓ = depth`. -/
  leaf_ok : 2 ≤ slotCodeLevel dec.shiftBits code →
    slotCodeLevel dec.shiftBits code = dec.depth →
    let r := slotCodeRelNode dec.shiftBits code
    let s := slotCodeSlot dec.shiftBits code
    let u := (dec.subRoot <<< dec.leafSubShift) + r
    Fits w u ∧ Fits w (u * dec.leafN + s)
  /-- External-table bounds when `2 ≤ ℓ` and `depth < ℓ`. -/
  ext_ok : 2 ≤ slotCodeLevel dec.shiftBits code →
    dec.depth < slotCodeLevel dec.shiftBits code →
    let s := slotCodeSlot dec.shiftBits code
    let jExt := readExtSlotLvl dec mem s
    let sExt := readExtSlotIdx dec mem s
    s < dec.extTabCap ∧
    (jExt ≤ 1 → PoolSlotValid dec.pool dec.rootU1 sExt mem) ∧
    (2 ≤ jExt →
      let dj := readLevelDescPure
        ⟨dec.streamBase, dec.descBaseOff, dec.descFieldBits, dec.w, jExt⟩ mem
      jExt ≤ dec.depth ∧
      dj.cumBranchBits ≤ dec.cumBranchBits1 ∧
      Fits w (dj.quotBits + dec.valBitsFull) ∧
      Fits w (dj.tableCap * (dj.quotBits + dec.valBitsFull)))

/-! ## Section 3: Root-Pool Slot Decoder (`decodePoolSlotProg`) -/

private theorem dirRootSlabIdx_eq {p : RootPoolEnv} (hss : 1 ≤ p.slabSize) (u1 j : ℕ) :
    dirRootSlabIdx p u1 j = 2 + p.numRoots + u1 * (p.tableCap1 / p.slabSize + 1) + j := by
  dsimp only [dirRootSlabIdx, dirRootSlabOff, maxRootSlabs]
  rw [max_eq_left hss]

private theorem dirRootTailPosIdx_eq {p : RootPoolEnv} (hss : 1 ≤ p.slabSize) (u1 ord : ℕ) :
    dirRootTailPosIdx p u1 ord =
      2 + p.numRoots + p.numRoots * (p.tableCap1 / p.slabSize + 1) +
        2 * (p.poolCap / p.slabSize + 1) + u1 * (2 * p.slabSize) + ord := by
  dsimp only [dirRootTailPosIdx, dirRootTailPosOff, dirSlabOwnerOrdOff, dirSlabOwnerRootOff,
    dirRootSlabOff, maxRootSlabs, maxPoolSlabs]
  rw [max_eq_left hss]
  omega

private theorem dirRootSlabIdx_lt {p : RootPoolEnv} {u1 j : ℕ}
    (hss : 1 ≤ p.slabSize) (hru : u1 < p.numRoots) (hj : j < p.tableCap1 / p.slabSize + 1) :
    dirRootSlabIdx p u1 j < poolDirFields p := by
  have hmax : max p.slabSize 1 = p.slabSize := max_eq_left hss
  dsimp only [dirRootSlabIdx, dirRootSlabOff, poolDirFields, dirTailOwnerOrdOff,
    dirTailOwnerRootOff, dirRootTailPosOff, dirSlabOwnerOrdOff, dirSlabOwnerRootOff,
    maxRootSlabs, tailDirCap]
  rw [hmax]
  stride_omega

private theorem dirRootTailIdx_lt {p : RootPoolEnv} {u1 ord : ℕ}
    (hss : 1 ≤ p.slabSize) (hru : u1 < p.numRoots) (hord : ord < 2 * p.slabSize) :
    dirRootTailPosIdx p u1 ord < poolDirFields p := by
  have hmax : max p.slabSize 1 = p.slabSize := max_eq_left hss
  dsimp only [dirRootTailPosIdx, poolDirFields, dirTailOwnerOrdOff, dirTailOwnerRootOff,
    dirRootTailPosOff, dirSlabOwnerOrdOff, dirSlabOwnerRootOff, dirRootSlabOff,
    maxRootSlabs, maxPoolSlabs, tailDirCap]
  rw [hmax]
  stride_omega

private theorem poolDir_aux_lt {p : RootPoolEnv} (hu_pos : 0 < p.numRoots) (hK : 1 ≤ p.slabSize) :
    p.tableCap1 / p.slabSize + 1 < poolDirFields p ∧
    p.poolCap / p.slabSize + 1 < poolDirFields p ∧
    2 + p.numRoots + p.numRoots * (p.tableCap1 / p.slabSize + 1) +
      2 * (p.poolCap / p.slabSize + 1) < poolDirFields p ∧
    2 * p.slabSize < poolDirFields p := by
  have hmax : max p.slabSize 1 = p.slabSize := max_eq_left hK
  dsimp only [poolDirFields, dirTailOwnerOrdOff, dirTailOwnerRootOff, dirRootTailPosOff,
    dirSlabOwnerOrdOff, dirSlabOwnerRootOff, dirRootSlabOff, maxRootSlabs, maxPoolSlabs,
    tailDirCap]
  rw [hmax, Nat.add_assoc (2 + p.numRoots + p.numRoots * (p.tableCap1 / p.slabSize + 1)),
    ← Nat.two_mul]
  refine ⟨?_, by omega, by stride_omega, ?_⟩ <;> stride_omega

/-- Decode logical slot `s` of root `u1` in `p` into its physical bit offset (`4` memory ops). -/
@[irreducible] def decodePoolSlotProg : (RootPoolEnv × ℕ) × ℕ → Memory.Prog ℕ
  | ((p, u1), s) => do
    let q_b ← readDirFieldGenProg (p, dirSlabCntIdx u1)
    let slabLim := q_b * p.slabSize
    let mrs := p.tableCap1 / p.slabSize + 1
    if s < slabLim then do
      let j := s / p.slabSize
      let off := s % p.slabSize
      let sl ← readDirFieldGenProg (p, 2 + p.numRoots + u1 * mrs + j)
      pure (p.valPoolBitOff + (sl * p.slabSize + off) * p.valBits)
    else do
      let ord := s - slabLim
      let mps := p.poolCap / p.slabSize + 1
      let offTail := 2 + p.numRoots + p.numRoots * mrs + 2 * mps
      let t ← readDirFieldGenProg (p, offTail + u1 * (2 * p.slabSize) + ord)
      pure (p.valPoolBitOff + (p.poolCap - 1 - t) * p.valBits)

/-- Safety precondition for `decodePoolSlotProg`. -/
@[expose] def DecodePoolSlotPre (w : ℕ) : (RootPoolEnv × ℕ) × ℕ → Memory.State → Prop
  | ((p, u1), s), st =>
    ∃ totalBits V, RootPoolEnvValid w totalBits V p ∧
      p.streamBase + BitPackedArray.packedWords totalBits 1 w ≤ st.frontier ∧
      u1 < p.numRoots ∧ PoolSlotValid p u1 s st.mem

private theorem valSlotBitOff_lt_pow {w totalBits V : ℕ} {p : RootPoolEnv} {idx : ℕ}
    (hv : RootPoolEnvValid w totalBits V p) (hidx : idx < p.poolCap) :
    p.valPoolBitOff + idx * p.valBits < 2 ^ w := by
  have hlt : p.valPoolBitOff + idx * p.valBits < totalBits := by
    by_cases hv0 : p.valBits = 0
    · simpa only [hv0, Nat.mul_zero, Nat.add_zero] using hv.hval_pos
    · have hm : (idx + 1) * p.valBits ≤ poolValBits p := Nat.mul_le_mul_right p.valBits hidx
      have := hv.hval_tot
      rw [Nat.succ_mul] at hm
      omega
  exact hlt.trans_le hv.htotal_pow

private theorem poolSlot_coord_fits {w u1 sl_s : ℕ} {p : RootPoolEnv}
    (hwords : ∀ i, Fits w (WordEncoding.encode ((p, u1), sl_s) i)) :
    p.valPoolBitOff < 2 ^ w ∧ p.numRoots < 2 ^ w ∧ p.tableCap1 < 2 ^ w ∧
    p.poolCap < 2 ^ w ∧ p.slabSize < 2 ^ w ∧ p.valBits < 2 ^ w ∧ Fits w u1 :=
  ⟨rootPool_coord_fit_left hwords 3, rootPool_coord_fit_left hwords 4,
   rootPool_coord_fit_left hwords 5, rootPool_coord_fit_left hwords 6,
   rootPool_coord_fit_left hwords 7, rootPool_coord_fit_left hwords 9, hwords 10⟩

/-- Uniform parameter-free `Realizes .exact` certificate for `decodePoolSlotProg`. -/
theorem realizes_decodePoolSlot : Realizes .exact decodePoolSlotProg
    (WordEncoding.encode (α := (RootPoolEnv × ℕ) × ℕ)) (WordEncoding.encode (α := ℕ))
    DecodePoolSlotPre (fun _ _ => 0) := by
  unfold decodePoolSlotProg
  realize [realizes_readDirFieldGen]
  all_goals
    rcases d with ⟨⟨p, u1⟩, sl_s⟩
    dsimp only at *
    obtain ⟨tb, V, hv, hfr, hru, hs_tc, hsl_tc, hslab, htail⟩ := h
    have hdir_pow := rootPool_dirFields_lt_pow hv
    have h2_lt := rootPool_two_lt_pow hv
    obtain ⟨h3, h4, htc_w, hpc_w, h7, h9, hu_w⟩ := poolSlot_coord_fits hwords
    have hcnt := dir_slabCnt_lt_poolDirFields hru
    obtain ⟨hmrs_lt, hmps_lt, hoffTail_lt, htw_lt⟩ :=
      poolDir_aux_lt (Nat.lt_of_le_of_lt (Nat.zero_le u1) hru) hv.hslab
    repeat rw [clientState_readDirFieldGenProg] at *
    repeat rw [clientResult_readDirFieldGenProg] at *
    dsimp only [ReadDirFieldPre, dirSlabCntIdx, dirSlabCntOff] at *
    try first
      | fits [hcnt, hmrs_lt, hmps_lt, hoffTail_lt, htw_lt, hdir_pow]
      | exact Nat.ne_of_gt hv.hslab
      | exact ⟨tb, V, hv, hfr, hcnt⟩
      | fits [hsl_tc, htc_w]
      | fits [hs_tc, htc_w]
  all_goals
    by_cases hlt_sl : sl_s < readDirField p s.mem (2 + u1) * p.slabSize
    · first
      | exact absurd hlt_sl (by assumption)
      | (have hsl_ok := hslab hlt_sl
         have hidx_lt := dirRootSlabIdx_lt hv.hslab hru
           (Nat.lt_succ_of_le (Nat.div_le_div_right hs_tc))
         rw [dirRootSlabIdx_eq hv.hslab] at hidx_lt hsl_ok
         have hsl_le : readDirField p s.mem (2 + p.numRoots +
             u1 * (p.tableCap1 / p.slabSize + 1) + sl_s / p.slabSize) < p.poolCap :=
           ((Nat.le_mul_of_pos_right _ hv.hslab).trans (Nat.le_add_right _ _)).trans_lt hsl_ok
         first
           | exact ⟨tb, V, hv, hfr, hidx_lt⟩
           | fits [hidx_lt, hdir_pow, hsl_ok, hsl_le, hpc_w, hmrs_lt, hs_tc, htc_w, h2_lt,
               valSlotBitOff_lt_pow hv hsl_ok, hv.hslab, h3, h4, h7, h9, hu_w])
    · first
      | exact absurd (by assumption) hlt_sl
      | (obtain ⟨hord, ht_lt⟩ := htail hlt_sl
         have hidx_lt := dirRootTailIdx_lt hv.hslab hru hord
         rw [dirRootTailPosIdx_eq hv.hslab] at hidx_lt ht_lt
         have hsub_lt : p.poolCap - 1 - readDirField p s.mem (2 + p.numRoots +
             p.numRoots * (p.tableCap1 / p.slabSize + 1) + 2 * (p.poolCap / p.slabSize + 1) +
             u1 * (2 * p.slabSize) + (sl_s - readDirField p s.mem (2 + u1) * p.slabSize)) <
             p.poolCap := by omega
         first
           | exact ⟨tb, V, hv, hfr, hidx_lt⟩
           | fits [hidx_lt, hdir_pow, ht_lt, hsub_lt, hpc_w, htw_lt, hs_tc, htc_w, h2_lt,
               valSlotBitOff_lt_pow hv hsub_lt, h3, h4, h7, h9, hu_w]
           | omega)

/-- `Memory.FramedTriple` specification for `decodePoolSlotProg` (`cost ≤ 4`, read-only `∅`). -/
theorem decodePoolSlot_framedTriple {w totalBits V : ℕ} {p : RootPoolEnv} {u1 sl_s : ℕ}
    {s : Memory.State} (hv : RootPoolEnvValid w totalBits V p)
    (hfr : p.streamBase + BitPackedArray.packedWords totalBits 1 w ≤ s.frontier)
    (hru : u1 < p.numRoots) (hpv : PoolSlotValid p u1 sl_s s.mem) :
    Memory.FramedTriple w s (decodePoolSlotProg ((p, u1), sl_s)) 4 ∅ fun r t =>
      r = decodePoolSlotOff p u1 sl_s s.mem ∧ t = s := by
  have hcnt := dir_slabCnt_lt_poolDirFields hru
  have h1 := readDirField_framedTriple hv hfr hcnt
  obtain ⟨hpv_lim, -, -, hpv_tail⟩ := hpv
  unfold decodePoolSlotProg
  dsimp only [decodePoolSlotOff, poolSlotOf] at *
  by_cases hlt : sl_s < readDirField p s.mem (dirSlabCntIdx u1) * p.slabSize
  · have hidx := dirRootSlabIdx_lt hv.hslab hru (Nat.lt_succ_of_le (Nat.div_le_div_right hpv_lim))
    rw [dirRootSlabIdx_eq hv.hslab] at hidx ⊢
    have h2 := readDirField_framedTriple hv hfr hidx
    rw [ite_eq_left hlt]
    framed_triple [ite_eq_left hlt]
  · have hidx := dirRootTailIdx_lt hv.hslab hru (hpv_tail hlt).1
    have h2 := readDirField_framedTriple hv hfr hidx
    rw [dirRootTailPosIdx_eq hv.hslab] at h2 ⊢
    rw [ite_eq_right hlt]
    framed_triple [ite_eq_right hlt]

/-! ## Section 4: Full Slot-Code Decoder (`decodeSlotProg`) -/

/-- Decode an active compact slot code `code` into its physical bit offset inside `dec.streamBase`
(`≤ 52` memory operations, read-only). -/
@[irreducible] def decodeSlotProg : SlotDecodeCfg × ℕ → Memory.Prog ℕ
  | (dec, code) => do
    let qB := dec.shiftBits
    let maskQ ← pure ((1 <<< qB) - 1)
    let s := code &&& maskQ
    let r := (code >>> qB) &&& maskQ
    let ℓ := code >>> (2 * qB)
    if ℓ ≤ 1 then
      decodePoolSlotProg ((dec.pool, dec.rootU1), s)
    else if ℓ < dec.depth then do
      let dℓ ← readLevelDescGenProg ⟨dec.streamBase, dec.descBaseOff, dec.descFieldBits, dec.w, ℓ⟩
      let u := (dec.subRoot <<< (dℓ.cumBranchBits - dec.cumBranchBits1)) + r
      let basePay := dec.payloadBaseOff + dℓ.cumPayloadQuotBits +
        dℓ.cumPayloadSlots * dec.valBitsFull
      let slotB := dℓ.quotBits + dec.valBitsFull
      pure (basePay + u * (dℓ.tableCap * slotB) + s * slotB + dℓ.quotBits)
    else if ℓ = dec.depth then do
      let u := (dec.subRoot <<< dec.leafSubShift) + r
      pure (dec.leafSlotsBaseOff + (u * dec.leafN + s) * dec.mSp)
    else do
      let offExt := dec.extTabBitOff + s * (4 * dec.descFieldBits)
      let jExt ← readBitsAtGenProg ⟨dec.streamBase, offExt, dec.descFieldBits, dec.w⟩
      let sExt ← readBitsAtGenProg
        ⟨dec.streamBase, offExt + dec.descFieldBits, dec.descFieldBits, dec.w⟩
      if jExt ≤ 1 then
        decodePoolSlotProg ((dec.pool, dec.rootU1), sExt)
      else do
        let dj ← readLevelDescGenProg
          ⟨dec.streamBase, dec.descBaseOff, dec.descFieldBits, dec.w, jExt⟩
        let u := dec.subRoot >>> (dec.cumBranchBits1 - dj.cumBranchBits)
        let basePay := dec.payloadBaseOff + dj.cumPayloadQuotBits +
          dj.cumPayloadSlots * dec.valBitsFull
        let slotB := dj.quotBits + dec.valBitsFull
        pure (basePay + u * (dj.tableCap * slotB) + sExt * slotB + dj.quotBits)

/-- Safety precondition for `decodeSlotProg`. -/
@[expose] def DecodeSlotPre (w : ℕ) : SlotDecodeCfg × ℕ → Memory.State → Prop
  | (dec, code), s =>
    ∃ totalBits, SlotDecodeLayout w totalBits dec s ∧ ValidActiveSlotCode w totalBits dec s.mem code

private theorem slotCode_mask_eqs (qB code : ℕ) :
    (code &&& ((1 <<< qB) - 1)) = slotCodeSlot qB code ∧
    ((code >>> qB) &&& ((1 <<< qB) - 1)) = slotCodeRelNode qB code ∧
    (code >>> (2 * qB)) = slotCodeLevel qB code ∧
    (code &&& (2 ^ qB - 1)) = slotCodeSlot qB code ∧
    ((code >>> qB) &&& (2 ^ qB - 1)) = slotCodeRelNode qB code := by
  have hsh : (1 <<< qB) = 2 ^ qB := by rw [Nat.shiftLeft_eq, one_mul]
  have hs0 : (code &&& (2 ^ qB - 1)) = slotCodeSlot qB code :=
    (Nat.and_two_pow_sub_one_eq_mod code qB).trans rfl
  have hr0 : ((code >>> qB) &&& (2 ^ qB - 1)) = slotCodeRelNode qB code := by
    rw [Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod]
    rfl
  exact ⟨by rwa [hsh], by rwa [hsh], Nat.shiftRight_eq_div_pow code (2 * qB), hs0, hr0⟩

private theorem desc_w_pos {w totalBits : ℕ} {dec : SlotDecodeCfg} {s : Memory.State}
    (hdl : SlotDecodeLayout w totalBits dec s) :
    0 < w ∧ 2 < 2 ^ w ∧ w < 2 ^ w ∧ 2 ^ dec.shiftBits < 2 ^ w := by
  have h24 : 24 ≤ totalBits := by
    have hm := Nat.mul_le_mul_left (dec.depth + 1)
      (Nat.mul_le_mul_left 24 hdl.descFieldBits_pos)
    have := Nat.le_mul_of_pos_left (24 * 1) (Nat.succ_pos dec.depth)
    have := hdl.desc_bd
    omega
  have hlt : 24 < 2 ^ w := h24.trans_lt hdl.fit_totalBits
  have hw5 : 5 ≤ w := by
    by_contra h5
    have hle4 : w ≤ 4 := by omega
    have hpow := (Nat.pow_le_pow_right Nat.two_pos hle4).trans_eq (by decide : 2 ^ 4 = 16)
    omega
  have hqB : dec.shiftBits < w := by
    have := hdl.three_shiftBits_le
    omega
  exact ⟨by omega, lt_of_lt_of_le (by decide : 2 < 2 ^ 5) (Nat.pow_le_pow_right Nat.two_pos hw5),
    Nat.lt_two_pow_self, Nat.pow_lt_pow_right Nat.one_lt_two hqB⟩

private theorem slotCfg_field_fits {w : ℕ} {dec : SlotDecodeCfg} {code : ℕ}
    (hwords : ∀ i, Fits w (WordEncoding.encode (dec, code) i)) :
    Fits w dec.subRoot ∧ Fits w dec.cumBranchBits1 ∧ Fits w dec.payloadBaseOff ∧
    Fits w dec.leafSlotsBaseOff ∧ Fits w dec.leafN ∧ Fits w dec.mSp ∧
    Fits w dec.valBitsFull ∧ Fits w code :=
  ⟨hwords 3, hwords 4, hwords 10, hwords 11, hwords 12, hwords 13, hwords 23, hwords 24⟩

private theorem levelDescPre_of_layout {w totalBits : ℕ} {dec : SlotDecodeCfg} {s : Memory.State}
    (hdl : SlotDecodeLayout w totalBits dec s) {ℓ : ℕ} (hℓ : ℓ ≤ dec.depth) :
    let dℓ := readLevelDescPure ⟨dec.streamBase, dec.descBaseOff, dec.descFieldBits, dec.w, ℓ⟩ s.mem
    LevelDescAccessPre w ⟨dec.streamBase, dec.descBaseOff, dec.descFieldBits, dec.w, ℓ⟩ s ∧
    (dℓ.cumBranchBits < 2 ^ w ∧ dℓ.cumPayloadQuotBits < 2 ^ w ∧
      dℓ.cumPayloadSlots < 2 ^ w ∧ dℓ.tableCap < 2 ^ w ∧ dℓ.quotBits < 2 ^ w) ∧
    dec.descBaseOff + (ℓ + 1) * (24 * dec.descFieldBits) ≤ totalBits := by
  have hdb : dec.descBaseOff + (ℓ + 1) * (24 * dec.descFieldBits) ≤ totalBits := by
    have hm := Nat.mul_le_mul_right (24 * dec.descFieldBits) (Nat.add_le_add_right hℓ 1)
    exact (Nat.add_le_add_left hm _).trans hdl.desc_bd
  have hlt_pow : ∀ o, readBitsAt dec.streamBase o dec.descFieldBits dec.w s.mem < 2 ^ w :=
    fun o => (readBitsAt_lt _ _ _ _ _).trans_le
      (Nat.pow_le_pow_right Nat.two_pos hdl.descFieldBits_le)
  exact ⟨⟨totalBits, hdl.pool_valid.hw, hdl.descFieldBits_pos, hdl.descFieldBits_le, hdb,
    hdb.trans_lt hdl.fit_totalBits, hdl.streamEnd_le_frontier⟩,
    ⟨hlt_pow _, hlt_pow _, hlt_pow _, hlt_pow _, hlt_pow _⟩, hdb⟩

private theorem extTabSlot_bounds {w totalBits : ℕ} {dec : SlotDecodeCfg} {s : Memory.State}
    (hdl : SlotDecodeLayout w totalBits dec s) {sl : ℕ} (hsl : sl < dec.extTabCap) :
    dec.extTabBitOff + sl * (4 * dec.descFieldBits) < totalBits ∧
    dec.extTabBitOff + sl * (4 * dec.descFieldBits) + dec.descFieldBits < totalBits ∧
    4 * dec.descFieldBits < 2 ^ w ∧
    readExtSlotLvl dec s.mem sl < 2 ^ w ∧ readExtSlotIdx dec s.mem sl < 2 ^ w := by
  have hm_ext := Nat.mul_le_mul_right (4 * dec.descFieldBits) hsl
  rw [Nat.succ_mul] at hm_ext
  have h1 : 4 * dec.descFieldBits ≤ dec.extTabCap * (4 * dec.descFieldBits) :=
    Nat.le_mul_of_pos_left _ (Nat.lt_of_le_of_lt (Nat.zero_le _) hsl)
  have hpow := Nat.pow_le_pow_right Nat.two_pos hdl.descFieldBits_le
  have het := hdl.extTab_bd
  have hp := hdl.descFieldBits_pos
  have htb : totalBits < 2 ^ w := hdl.fit_totalBits
  exact ⟨by omega, by omega, by omega,
    (readBitsAt_lt _ _ _ _ _).trans_le hpow, (readBitsAt_lt _ _ _ _ _).trans_le hpow⟩

private theorem off_inner_lt {w totalBits : ℕ} {dec : SlotDecodeCfg} {mem : ℕ → ℕ}
    {code : ℕ} (hvc : ValidActiveSlotCode w totalBits dec mem code)
    (h1 : ¬ slotCodeLevel dec.shiftBits code ≤ 1)
    (hlt : slotCodeLevel dec.shiftBits code < dec.depth) :
    let ℓ := slotCodeLevel dec.shiftBits code
    let r := slotCodeRelNode dec.shiftBits code
    let s := slotCodeSlot dec.shiftBits code
    let dℓ := readLevelDescPure
      ⟨dec.streamBase, dec.descBaseOff, dec.descFieldBits, dec.w, ℓ⟩ mem
    dec.payloadBaseOff + dℓ.cumPayloadQuotBits + dℓ.cumPayloadSlots * dec.valBitsFull +
      (dec.subRoot * 2 ^ (dℓ.cumBranchBits - dec.cumBranchBits1) + r) *
        (dℓ.tableCap * (dℓ.quotBits + dec.valBitsFull)) +
      s * (dℓ.quotBits + dec.valBitsFull) + dℓ.quotBits < totalBits := by
  have hoff := hvc.off_lt
  dsimp only [decodeSlotOff] at hoff
  rw [ite_eq_right h1, ite_eq_left hlt, Nat.shiftLeft_eq] at hoff
  exact hoff

private theorem off_leaf_lt {w totalBits : ℕ} {dec : SlotDecodeCfg} {mem : ℕ → ℕ}
    {code : ℕ} (hvc : ValidActiveSlotCode w totalBits dec mem code)
    (h1 : ¬ slotCodeLevel dec.shiftBits code ≤ 1)
    (hlt : ¬ slotCodeLevel dec.shiftBits code < dec.depth)
    (heq : slotCodeLevel dec.shiftBits code = dec.depth) :
    let u := dec.subRoot * 2 ^ dec.leafSubShift + slotCodeRelNode dec.shiftBits code
    dec.leafSlotsBaseOff + (u * dec.leafN + slotCodeSlot dec.shiftBits code) * dec.mSp <
      totalBits := by
  have hoff := hvc.off_lt
  dsimp only [decodeSlotOff] at hoff
  rw [ite_eq_right h1, ite_eq_right hlt, ite_eq_left heq, Nat.shiftLeft_eq] at hoff
  exact hoff

private theorem off_ext_lt {w totalBits : ℕ} {dec : SlotDecodeCfg} {mem : ℕ → ℕ}
    {code : ℕ} (hvc : ValidActiveSlotCode w totalBits dec mem code)
    (h1 : ¬ slotCodeLevel dec.shiftBits code ≤ 1)
    (hlt : ¬ slotCodeLevel dec.shiftBits code < dec.depth)
    (heq : ¬ slotCodeLevel dec.shiftBits code = dec.depth)
    (hj1 : ¬ readBitsAt dec.streamBase
      (dec.extTabBitOff + slotCodeSlot dec.shiftBits code * (4 * dec.descFieldBits))
      dec.descFieldBits dec.w mem ≤ 1) :
    let s := slotCodeSlot dec.shiftBits code
    let jExt := readBitsAt dec.streamBase (dec.extTabBitOff + s * (4 * dec.descFieldBits))
      dec.descFieldBits dec.w mem
    let sExt := readBitsAt dec.streamBase
      (dec.extTabBitOff + s * (4 * dec.descFieldBits) + dec.descFieldBits)
      dec.descFieldBits dec.w mem
    let dj := readLevelDescPure
      ⟨dec.streamBase, dec.descBaseOff, dec.descFieldBits, dec.w, jExt⟩ mem
    dec.payloadBaseOff + dj.cumPayloadQuotBits + dj.cumPayloadSlots * dec.valBitsFull +
      (dec.subRoot >>> (dec.cumBranchBits1 - dj.cumBranchBits)) *
        (dj.tableCap * (dj.quotBits + dec.valBitsFull)) +
      sExt * (dj.quotBits + dec.valBitsFull) + dj.quotBits < totalBits := by
  have hoff := hvc.off_lt
  dsimp only [decodeSlotOff] at hoff
  rw [ite_eq_right h1, ite_eq_right hlt, ite_eq_right heq,
    ite_eq_right (show ¬ readExtSlotLvl dec mem (slotCodeSlot dec.shiftBits code) ≤ 1 from hj1)]
    at hoff
  exact hoff

private theorem readLevelDesc_result (loc : LevelDescLoc) (s : Memory.State) :
    (Memory.spec 0).clientResult s (readLevelDescGenProg loc) =
      readLevelDescPure loc s.mem :=
  (readLevelDesc_state_and_cost loc s).right.right

/-- Uniform parameter-free `Realizes .exact` certificate for `decodeSlotProg`. -/
theorem realizes_decodeSlot : Realizes .exact decodeSlotProg
    (WordEncoding.encode (α := SlotDecodeCfg × ℕ)) (WordEncoding.encode (α := ℕ))
    DecodeSlotPre (fun _ _ => 0) := by
  unfold decodeSlotProg
  realize [realizes_decodePoolSlot, realizes_readLevelDescGen, realizes_readBitsAtGen]
  all_goals
    rcases d with ⟨dec, code⟩
    try dsimp only at *
    obtain ⟨hf_sr, hf_cb1, hf_pb, hf_lb, hf_ln, hf_ms, hf_vf, hcode_w⟩ :=
      slotCfg_field_fits hwords
    obtain ⟨tb, hdl, hvc⟩ := h
    obtain ⟨hw, -, hw_lt, h2_sh⟩ := desc_w_pos hdl
    obtain ⟨-, -, hl_eq, hs_eq2, hr_eq2⟩ := slotCode_mask_eqs dec.shiftBits code
    try simp only [Nat.shiftLeft_eq, Nat.one_mul] at *
    simp only [hs_eq2, hr_eq2, hl_eq, clientState_readBitsAtGenProg,
      clientResult_readBitsAtGenProg, readLevelDesc_result] at *
    try dsimp only [DecodePoolSlotPre, BitAccessPre] at *
    first
      | exact Nat.one_le_two_pow
      | exact h2_sh
      | fits [hcode_w, hdl.fit_totalBits, hdl.three_shiftBits_le, hw_lt, h2_sh]
      | exact ⟨tb, 0, hdl.pool_valid, hdl.streamEnd_le_frontier, hdl.rootU1_lt,
          hvc.lvl1_ok (by omega)⟩
      | (have hlt_d : slotCodeLevel dec.shiftBits code < dec.depth := by assumption
         obtain ⟨hcb_ge, hu_fit, hsb_fit, hcs_fit⟩ := hvc.inner_ok (by omega) hlt_d
         obtain ⟨hld_pre, ⟨hb, hq1, hq2, htc, hqt⟩, _⟩ := levelDescPre_of_layout hdl hlt_d.le
         simp only [Nat.shiftLeft_eq] at hu_fit
         first
           | exact hld_pre
           | exact hcb_ge
           | exact hu_fit
           | exact hsb_fit
           | exact hcs_fit
           | fits [off_inner_lt hvc (by omega) hlt_d, hdl.fit_totalBits, hb, hq1, hq2, htc, hqt,
               hf_cb1, hf_sr, hf_pb, hf_vf, hu_fit, hsb_fit, hcs_fit])
      | (have hd_eq : slotCodeLevel dec.shiftBits code = dec.depth := by assumption
         obtain ⟨hu_fit, huns_fit⟩ := hvc.leaf_ok (by omega) hd_eq
         simp only [Nat.shiftLeft_eq] at hu_fit huns_fit
         first
           | exact hu_fit
           | exact huns_fit
           | fits [off_leaf_lt hvc (by omega) (by assumption) hd_eq, hdl.fit_totalBits,
               hf_lb, hf_ms, hf_ln, hu_fit, huns_fit])
      | (obtain ⟨hs_cap, hj1_ok, hj2_ok⟩ := hvc.ext_ok (by omega) (by omega : dec.depth < _)
         obtain ⟨hb0, hb1, h4dfd_w, hjExt_lt, hsExt_lt⟩ := extTabSlot_bounds hdl hs_cap
         dsimp only [readExtSlotLvl, readExtSlotIdx] at hj1_ok hj2_ok hjExt_lt hsExt_lt
         first
           | exact ⟨tb, hdl.pool_valid.hw, hw, hdl.descFieldBits_le, by omega,
               hdl.streamEnd_le_frontier⟩
           | fits [hb0, hb1, h4dfd_w, hjExt_lt, hdl.fit_totalBits]
           | exact ⟨tb, 0, hdl.pool_valid, hdl.streamEnd_le_frontier, hdl.rootU1_lt,
               hj1_ok (by omega)⟩
           | (obtain ⟨hj_le, hcb_le, hsb_fit, hcs_fit⟩ := hj2_ok (by omega)
              obtain ⟨hld_pre, ⟨hb, hq1, hq2, htc, hqt⟩, _⟩ := levelDescPre_of_layout hdl hj_le
              have hoff_ext :=
                off_ext_lt hvc (by omega) (by assumption) (by assumption) (by omega)
              first
                | exact hld_pre
                | exact hcb_le
                | fits [hoff_ext, hdl.fit_totalBits, hb, hq1, hq2, htc, hqt, hf_cb1, hf_sr,
                    hf_pb, hf_vf, hsExt_lt, hsb_fit, hcs_fit]))

/-- `Memory.FramedTriple` specification for `decodeSlotProg` (`cost ≤ 52`, read-only `∅`). -/
theorem decodeSlot_framedTriple {w totalBits : ℕ} {dec : SlotDecodeCfg} {code : ℕ}
    {s : Memory.State} (hdl : SlotDecodeLayout w totalBits dec s)
    (hvc : ValidActiveSlotCode w totalBits dec s.mem code) :
    Memory.FramedTriple w s (decodeSlotProg (dec, code)) 52 ∅ fun r t =>
      r = decodeSlotOff dec s.mem code ∧ t = s := by
  obtain ⟨hw, -⟩ := desc_w_pos hdl
  have hew := hdl.pool_valid.hw
  have hfb : 0 < dec.descFieldBits := Nat.lt_of_lt_of_le Nat.zero_lt_one hdl.descFieldBits_pos
  obtain ⟨hs_eq, hr_eq, hl_eq, -⟩ := slotCode_mask_eqs dec.shiftBits code
  unfold decodeSlotProg
  dsimp only [decodeSlotOff]
  rw [pure_bind, hs_eq, hr_eq, hl_eq]
  by_cases hℓ1 : slotCodeLevel dec.shiftBits code ≤ 1
  · rw [ite_eq_left hℓ1, ite_eq_left hℓ1]
    exact (decodePoolSlot_framedTriple hdl.pool_valid hdl.streamEnd_le_frontier hdl.rootU1_lt
      (hvc.lvl1_ok hℓ1)).mono (by omega) fun _ _ h => h
  · rw [ite_eq_right hℓ1, ite_eq_right hℓ1]
    by_cases hlt_d : slotCodeLevel dec.shiftBits code < dec.depth
    · rw [ite_eq_left hlt_d, ite_eq_left hlt_d]
      obtain ⟨_, _, hbd⟩ := levelDescPre_of_layout hdl hlt_d.le
      have hrd := readLevelDesc_framedTriple
        (loc := ⟨dec.streamBase, dec.descBaseOff, dec.descFieldBits, dec.w,
          slotCodeLevel dec.shiftBits code⟩)
        hew hfb hbd hw hdl.streamEnd_le_frontier (s := s)
      framed_triple
    · rw [ite_eq_right hlt_d, ite_eq_right hlt_d]
      by_cases heq_d : slotCodeLevel dec.shiftBits code = dec.depth
      · rw [ite_eq_left heq_d, ite_eq_left heq_d]
        exact Memory.FramedTriple.pure ⟨rfl, rfl⟩
      · rw [ite_eq_right heq_d, ite_eq_right heq_d]
        obtain ⟨hs_cap, hj1_ok, hj2_ok⟩ := hvc.ext_ok (by omega) (by omega)
        obtain ⟨hb0, hb1, _⟩ := extTabSlot_bounds hdl hs_cap
        set s0 := slotCodeSlot dec.shiftBits code
        set off0 := dec.extTabBitOff + s0 * (4 * dec.descFieldBits)
        have hr0 := readBitsAtGenProg_framedTriple (s := s)
          (a := ⟨dec.streamBase, off0, dec.descFieldBits, dec.w⟩)
          hew hw hb0 hdl.streamEnd_le_frontier
        have hr1 := readBitsAtGenProg_framedTriple (s := s)
          (a := ⟨dec.streamBase, off0 + dec.descFieldBits, dec.descFieldBits, dec.w⟩)
          hew hw hb1 hdl.streamEnd_le_frontier
        have hj1_eq : readExtSlotLvl dec s.mem s0 =
            readBitsAt dec.streamBase off0 dec.descFieldBits w s.mem :=
          congrArg (fun x => readBitsAt dec.streamBase off0 dec.descFieldBits x s.mem) hew
        have hs1_eq : readExtSlotIdx dec s.mem s0 =
            readBitsAt dec.streamBase (off0 + dec.descFieldBits) dec.descFieldBits w s.mem :=
          congrArg (fun x => readBitsAt dec.streamBase
            (off0 + dec.descFieldBits) dec.descFieldBits x s.mem) hew
        dsimp only at hr0 hr1
        rw [← hj1_eq] at hr0
        rw [← hs1_eq] at hr1
        by_cases hj1 : readExtSlotLvl dec s.mem s0 ≤ 1
        · have hpool := (decodePoolSlot_framedTriple hdl.pool_valid hdl.streamEnd_le_frontier
            hdl.rootU1_lt (hj1_ok hj1)).mono (by decide : 4 ≤ 48) fun _ _ h => h
          rw [ite_eq_left hj1]
          framed_triple [ite_eq_left hj1]
        · obtain ⟨hj_le, _⟩ := hj2_ok (by omega)
          obtain ⟨_, _, hbd⟩ := levelDescPre_of_layout hdl hj_le
          have hrd := readLevelDesc_framedTriple
            (loc := ⟨dec.streamBase, dec.descBaseOff, dec.descFieldBits, dec.w,
              readExtSlotLvl dec s.mem s0⟩)
            hew hfb hbd hw hdl.streamEnd_le_frontier (s := s)
          rw [ite_eq_right hj1]
          framed_triple [ite_eq_right hj1]

/-! ## Section 5: Unconditional Non-Vacuity & Execution Witness -/

private example :
    let pool : RootPoolEnv := ⟨8, 0, 0, 42, 1, 1, 2, 1, 2, 2⟩
    let dec : SlotDecodeCfg := ⟨2, 2, 0, 1, 2, 1, 46, 2, 190, 2, 206, 206, 2, 3, pool⟩
    let s₀ : Memory.State := ⟨fun _ => 0, 32⟩
    let cPool := packSlotCode 2 1 0 0
    let cLeaf := packSlotCode 2 2 1 1
    let cExt := packSlotCode 2 3 0 0
    SlotDecodeLayout 8 240 dec s₀ ∧
    DecodePoolSlotPre 8 ((pool, 0), 0) s₀ ∧
    DecodeSlotPre 8 (dec, cPool) s₀ ∧
    DecodeSlotPre 8 (dec, cLeaf) s₀ ∧
    DecodeSlotPre 8 (dec, cExt) s₀ ∧
    (Memory.spec 0).clientResult s₀ (decodePoolSlotProg ((pool, 0), 0)) = 44 ∧
    (Memory.spec 0).clientResult s₀ (decodeSlotProg (dec, cPool)) = 44 ∧
    (Memory.spec 0).clientResult s₀ (decodeSlotProg (dec, cLeaf)) = 227 ∧
    (Memory.spec 0).clientResult s₀ (decodeSlotProg (dec, cExt)) = 44 := by
  intro pool dec s₀ cPool cLeaf cExt
  have hp_val : RootPoolEnvValid 8 240 0 pool :=
    ⟨rfl, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide⟩
  have hdl : SlotDecodeLayout 8 240 dec s₀ :=
    ⟨hp_val, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide⟩
  have hpv : PoolSlotValid pool 0 0 s₀.mem :=
    ⟨by decide, by decide, fun h => absurd h (by decide), fun _ => ⟨by decide, by decide⟩⟩
  have hcPool : ValidActiveSlotCode 8 240 dec s₀.mem cPool :=
    ⟨by decide, fun _ => by
      rw [show slotCodeSlot dec.shiftBits cPool = 0 from by decide]
      exact hpv,
      fun h2 _ => absurd h2 (by decide), fun h2 _ => absurd h2 (by decide),
      fun h2 _ => absurd h2 (by decide)⟩
  have hcLeaf : ValidActiveSlotCode 8 240 dec s₀.mem cLeaf :=
    ⟨by decide, fun h1 => absurd h1 (by decide), fun _ hlt => absurd hlt (by decide),
      fun _ _ => ⟨by decide, by decide⟩, fun _ hgt => absurd hgt (by decide)⟩
  have hcExt : ValidActiveSlotCode 8 240 dec s₀.mem cExt :=
    ⟨by decide, fun h1 => absurd h1 (by decide), fun _ hlt => absurd hlt (by decide),
      fun _ hd => absurd hd (by decide),
      fun _ _ => ⟨by decide, fun _ => by
        rw [show readExtSlotIdx dec s₀.mem (slotCodeSlot dec.shiftBits cExt) = 0 from by decide]
        exact hpv, fun h2 => absurd h2 (by decide)⟩⟩
  obtain ⟨rP, -, hresP, -, -, -, hrP, -⟩ :=
    (decodePoolSlot_framedTriple hp_val (by decide) (by decide) hpv).exists_eq
  obtain ⟨r1, -, hres1, -, -, -, hr1, -⟩ := (decodeSlot_framedTriple hdl hcPool).exists_eq
  obtain ⟨r2, -, hres2, -, -, -, hr2, -⟩ := (decodeSlot_framedTriple hdl hcLeaf).exists_eq
  obtain ⟨r3, -, hres3, -, -, -, hr3, -⟩ := (decodeSlot_framedTriple hdl hcExt).exists_eq
  refine ⟨hdl, ⟨240, 0, hp_val, by decide, by decide, hpv⟩, ⟨240, hdl, hcPool⟩,
    ⟨240, hdl, hcLeaf⟩, ⟨240, hdl, hcExt⟩, hresP.trans (hrP.trans (by decide)),
    hres1.trans (hr1.trans (by decide)), hres2.trans (hr2.trans (by decide)),
    hres3.trans (hr3.trans (by decide))⟩

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.ValPerm

end
