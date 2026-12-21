/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.Realization.Basic
public import CslibFrontier.Computability.WordRAM.Realization.Structure
public import CslibFrontier.DataStructure.Dictionary.DynamicMatching
public import CslibFrontier.DataStructure.Dictionary.Minimap
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafSpillover
public import CslibFrontier.DataStructure.Memory.TripleFrame
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Foundations.Data.Nat.RadixUpdate
import CslibFrontier.Tactic.StrideOmega.Facts

/-!
# Leaf Minimap Lookup, Query, and Overwrite on the Word RAM

Intermediate Word-RAM realization step toward `#5349` ([LiLiangYuZhou2024]; [Patrascu2008]). Over
`Bitstream` and `LeafSpillover`, this module defines the shared lookup-table and leaf invariants
(`MinimapEnv`, `MinimapTablesRep`, `LeafMinimapRep`, `LeafCtxValid`) and compiles header lookup
(`minimapLookupHeaderGenProg`), full query (`minimapQueryGenProg`), and in-place overwrite
(`minimapOverwriteGenProg`) into parameter-free (`¬ReadsWidth`) `Memory.Prog` subroutines certified
via `Memory.FramedTriple` and `Realizes .exact`. Atomic key replacement with relocation
(`Minimap.replace`) is realized in `LeafMinimapReplace`; the full dynamic dictionary tree remains
open under `#5349`.

The bitstream layout, register records, and Word-RAM realizations are original formalization
infrastructure over `Minimap`.

## Main definitions

* `MinimapEnv`, `MinimapEnv.Valid`, `mmSubTabOff`, `mmLookupEndOff`, `MinimapTablesRep`: shared
  lookup-table parameters, validity predicate, contiguous offsets (`powK` and `subTab`), and
  invariant.
* `LeafLoc`, `MinimapLeafCtx`, `LeafEntry`, `MinimapLookupResult`, `MinimapQueryResult`,
  `LeafMinimapRep`, `LeafCtxValid`: leaf register records and invariants.
* `minimapLookupHeaderGenProg`, `MinimapLookupHeaderPre`, `minimapQueryGenProg`, `MinimapQueryPre`,
  `minimapOverwriteGenProg`, `MinimapOverwritePre`: `Memory.Prog` operations and safety domains.

## Main results

* `MinimapTablesRep.congr`, `LeafMinimapRep.congr`: frame congruence for shared lookup tables and
  leaves.
* `minimapLookupHeader_framedTriple` (`≤ 6`), `realizes_minimapLookupHeaderGen`,
  `minimapQuery_framedTriple` (`≤ 12`), `realizes_minimapQueryGen`,
  `minimapOverwrite_framedTriple` (`≤ 22`), `minimapOverwrite_framedTriple_of_notMem` (`≤ 8`),
  `realizes_minimapOverwriteGen`: framed specifications and uniform `Realizes .exact` certificates.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
* [M. Pătrașcu, *Succincter*][Patrascu2008]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafMinimap

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafSpillover
open Cslib.Tactic
open Finset

/-- Runtime parameter record for shared `Minimap` lookup tables and leaf operations. -/
structure MinimapEnv where
  /-- Machine word width `w`. -/
  w : ℕ
  /-- Base word address of the unified bitstream. -/
  streamBase : ℕ
  /-- Leaf ID universe size `U'`. -/
  uLeaf : ℕ
  /-- Leaf slot capacity `n'`. -/
  nLeaf : ℕ
  /-- Spillover radix `K = Spillover.spillUniv X nLeaf`. -/
  spillRadix : ℕ
  /-- Leaf header bit width `hdrBits` (`≤ w`). -/
  hdrBits : ℕ
  /-- Entry bit width `subEntryBits` of `subTab` (`≤ w`). -/
  subEntryBits : ℕ
  /-- Starting bit offset of `powK` (and of the contiguous shared lookup-table block). -/
  mmTabBitOff : ℕ
  /-- Precomputed bit offset of `subTab`. -/
  subTabOff : ℕ
  deriving DecidableEq

/-- Faithful 9-word encoding of `MinimapEnv`. -/
word_enc_structure encMinimapEnv : MinimapEnv where
  w : wordWords, streamBase : wordWords, uLeaf : wordWords, nLeaf : wordWords,
  spillRadix : wordWords, hdrBits : wordWords, subEntryBits : wordWords, mmTabBitOff : wordWords,
  subTabOff : wordWords

instance : WordEncoding MinimapEnv := ⟨9, encMinimapEnv⟩

/-- Starting bit offset of the `subTab` sub-table. -/
@[expose] def mmSubTabOff (e : MinimapEnv) : ℕ := e.mmTabBitOff + (e.nLeaf + 1) * e.hdrBits

/-- End bit offset of the contiguous shared lookup-table block (`powK` and `subTab`). -/
@[expose] def mmLookupEndOff (e : MinimapEnv) : ℕ :=
  mmSubTabOff e + (e.uLeaf.choose e.nLeaf) * e.uLeaf * e.subEntryBits

attribute [wram_arith] mmSubTabOff mmLookupEndOff

/-- Shared parameter, bit-width, and layout-offset validity predicate for `MinimapEnv`. -/
structure MinimapEnv.Valid (e : MinimapEnv) (X : ℕ) : Prop where
  /-- Leaf capacity `n'` is positive. -/
  nLeaf_pos : 1 ≤ e.nLeaf
  /-- Leaf capacity does not exceed the key-ID universe. -/
  nLeaf_le_uLeaf : e.nLeaf ≤ e.uLeaf
  /-- Cached `spillRadix` equals `Spillover.spillUniv X nLeaf`. -/
  spillRadix_eq : e.spillRadix = Spillover.spillUniv X e.nLeaf
  /-- Spillover radix is positive. -/
  spillRadix_pos : 1 ≤ e.spillRadix
  /-- Header universe fits in `e.hdrBits` bits. -/
  hdrUniv_le_pow : Minimap.headerUniv e.uLeaf e.nLeaf X e.nLeaf ≤ 2 ^ e.hdrBits
  /-- Header bit width fits in a machine word. -/
  hdrBits_le_w : e.hdrBits ≤ e.w
  /-- `subTab` entry width fits in a machine word. -/
  subEntryBits_le_w : e.subEntryBits ≤ e.w
  /-- Cached `subTabOff` matches `mmSubTabOff e`. -/
  subTabOff_eq : e.subTabOff = mmSubTabOff e

/-- Pure representation invariant certifying that the shared lookup tables (`powK` and `subTab`)
at `e.mmTabBitOff` encode exact powers of `K` and `DynamicMatching.matching` lookup entries for
`scheme`. -/
structure MinimapTablesRep (e : MinimapEnv) (X : ℕ)
    (scheme : DynamicMatching.Scheme e.uLeaf e.nLeaf) (mem : ℕ → ℕ) extends
    MinimapEnv.Valid e X where
  /-- `powK` stores `e.spillRadix ^ r` for every `0 ≤ r ≤ e.nLeaf`. -/
  powK_eq : ∀ r ≤ e.nLeaf,
    readBitsAt e.streamBase (e.mmTabBitOff + r * e.hdrBits) e.hdrBits e.w mem = e.spillRadix ^ r
  /-- `subTab` stores `0` for inactive `u`, or `1 + rank + n' * slot` for active `u`. -/
  subTab_eq : ∀ (subIdx : Fin (e.uLeaf.choose e.nLeaf)) (u : Fin e.uLeaf),
    let S := (Cslib.BitString.subsetEquiv e.uLeaf e.nLeaf).symm subIdx
    readBitsAt e.streamBase (e.subTabOff + (subIdx.val * e.uLeaf + u.val) * e.subEntryBits)
      e.subEntryBits e.w mem =
      if hu : u ∈ S.val then
        1 + ((S.val.orderIsoOfFin S.property).symm ⟨u, hu⟩).val +
          e.nLeaf * (DynamicMatching.matching scheme S.val S.property.le ⟨u, hu⟩).val
      else 0

section
variable {e : MinimapEnv} {X : ℕ} {scheme : DynamicMatching.Scheme e.uLeaf e.nLeaf} {mem : ℕ → ℕ}

/-- `MinimapTablesRep` depends only on bits inside `[e.mmTabBitOff, mmLookupEndOff e)`. -/
theorem MinimapTablesRep.congr {mem' : ℕ → ℕ} (h : MinimapTablesRep e X scheme mem)
    (heq : ∀ off width, e.mmTabBitOff ≤ off → off + width ≤ mmLookupEndOff e →
      readBitsAt e.streamBase off width e.w mem' = readBitsAt e.streamBase off width e.w mem) :
    MinimapTablesRep e X scheme mem' where
  toValid := h.toValid
  powK_eq r hr := (heq _ _ (Nat.le_add_right _ _) (by
    wram_omega [StrideOmega.mul_add_le_of_lt (s := e.hdrBits) (Nat.lt_add_one_of_le hr)])).trans
    (h.powK_eq r hr)
  subTab_eq subIdx u := (heq _ _ (by wram_omega [h.subTabOff_eq]) (by
    wram_omega [h.subTabOff_eq, StrideOmega.mul_add_le_of_lt (s := e.subEntryBits)
      (Nat.mul_comm subIdx.val e.uLeaf ▸ Nat.mul_add_lt_mul_of_lt_of_lt subIdx.isLt u.isLt)])).trans
    (h.subTab_eq subIdx u)

private theorem MinimapTablesRep.subEntryBits_pos (htab : MinimapTablesRep e X scheme mem) :
    1 ≤ e.subEntryBits := by
  let subIdx : Fin (e.uLeaf.choose e.nLeaf) := ⟨0, Nat.choose_pos htab.nLeaf_le_uLeaf⟩
  obtain ⟨u, hu⟩ := Finset.card_pos.mp
    (((Cslib.BitString.subsetEquiv e.uLeaf e.nLeaf).symm subIdx).property.symm ▸ htab.nLeaf_pos)
  have hlt := (htab.subTab_eq subIdx u).symm.trans_lt (readBitsAt_lt _ _ _ _ _)
  simp only [dite_eq_left hu] at hlt
  exact Nat.pos_of_ne_zero fun h0 => by simp [h0] at hlt

/-- The leaf header width `e.hdrBits` is positive whenever `MinimapTablesRep` holds. -/
theorem MinimapTablesRep.hdrBits_pos (htab : MinimapTablesRep e X scheme mem) :
    0 < e.hdrBits := by
  have hlt := (htab.powK_eq 0 (Nat.zero_le _)).symm.trans_lt (readBitsAt_lt _ _ _ _ _)
  exact Nat.pos_of_ne_zero fun h0 => by simp [h0] at hlt

/-- Mixed-radix leaf header `sp + K ^ n' * sub` fits in `hdrBits` bits. -/
theorem header_add_mul_lt_pow {uLeaf nLeaf X hdrBits sp sub : ℕ}
    (hhdr : Minimap.headerUniv uLeaf nLeaf X nLeaf ≤ 2 ^ hdrBits)
    (hsp : sp < (Spillover.spillUniv X nLeaf) ^ nLeaf)
    (hsub : sub < uLeaf.choose nLeaf) :
    sp + (Spillover.spillUniv X nLeaf) ^ nLeaf * sub < 2 ^ hdrBits :=
  (Nat.add_comm _ _ ▸ Nat.mul_add_lt_mul_of_lt_of_lt hsub hsp).trans_le hhdr

private theorem minimap_hdr_update_spec (htab : MinimapTablesRep e X scheme mem)
    (hdr : Fin (Minimap.headerUniv e.uLeaf e.nLeaf X e.nLeaf))
    (rU : Fin e.nLeaf) (kNew : Fin (Spillover.spillUniv X e.nLeaf)) :
    let K := Spillover.spillUniv X e.nLeaf
    let dec := (Minimap.headerEquiv e.uLeaf e.nLeaf K).symm hdr
    (dec.2 rU).val * K ^ rU.val ≤ hdr.val ∧
    (hdr.val - (dec.2 rU).val * K ^ rU.val) + kNew.val * K ^ rU.val =
      (Minimap.headerEquiv e.uLeaf e.nLeaf K (dec.1, Function.update dec.2 rU kNew)).val ∧
    (hdr.val - (dec.2 rU).val * K ^ rU.val) + kNew.val * K ^ rU.val < 2 ^ e.hdrBits := by
  intro K dec
  have hval : hdr.val = (finFunctionFinEquiv dec.2).val +
      K ^ e.nLeaf * (Cslib.BitString.subsetEquiv _ _ dec.1).val :=
    Minimap.val_eq_headerEquiv_symm hdr
  have h0 : _ + _ = _ + 0 :=
    Nat.zero_mul (K ^ rU.val) ▸ Nat.finFunctionFinEquiv_update_add dec.2 rU ⟨0, kNew.pos⟩
  have hrep := Nat.finFunctionFinEquiv_update_add dec.2 rU kNew
  have hupd := Minimap.val_headerEquiv dec.1 (Function.update dec.2 rU kNew)
  have hlt := (Minimap.headerEquiv e.uLeaf e.nLeaf K
    (dec.1, Function.update dec.2 rU kNew)).isLt.trans_le htab.hdrUniv_le_pow
  refine ⟨?_, ?_, ?_⟩ <;> omega

end

/-- Bitstream location `(hdrBitOff, slotsBitOff)` of a single fixed-capacity leaf minimap. -/
structure LeafLoc where
  /-- Global bit offset of the leaf header field in `streamBase`. -/
  hdrBitOff : ℕ
  /-- Global bit offset of the `nLeaf` packed `memBits`-bit payload slots in `streamBase`. -/
  slotsBitOff : ℕ
  deriving DecidableEq

/-- Faithful 2-word encoding of `LeafLoc`. -/
word_enc_structure encLeafLoc : LeafLoc where hdrBitOff : wordWords, slotsBitOff : wordWords

instance : WordEncoding LeafLoc := ⟨2, encLeafLoc⟩

/-- Bundled runtime context `(env, spill, loc)` for leaf `Minimap` operations. -/
structure MinimapLeafCtx where
  /-- Shared `Minimap` lookup-table parameters and offsets. -/
  env : MinimapEnv
  /-- Leaf spillover packing/unpacking parameters. -/
  spill : LeafSpillParams
  /-- Bitstream bit offsets of the leaf header and payload slots. -/
  loc : LeafLoc
  deriving DecidableEq

/-- Faithful 16-word encoding of `MinimapLeafCtx`. -/
word_enc_structure encMinimapLeafCtx : MinimapLeafCtx where
  env : encMinimapEnv, spill : encLeafSpillParams, loc : encLeafLoc

instance : WordEncoding MinimapLeafCtx := ⟨16, encMinimapLeafCtx⟩

/-- Leaf key-payload triple `(key, quot, val)` for `Minimap` overwrite and replacement. -/
structure LeafEntry where
  /-- Local leaf key ID `u ∈ Fin uLeaf`. -/
  key : ℕ
  /-- Quotient part `q < Q`. -/
  quot : ℕ
  /-- Value part `v < V`. -/
  val : ℕ
  deriving DecidableEq

/-- Faithful 3-word encoding of `LeafEntry`. -/
word_enc_structure encLeafEntry : LeafEntry where
  key : wordWords, quot : wordWords, val : wordWords

instance : WordEncoding LeafEntry := ⟨3, encLeafEntry⟩

/-- Return record `(found, rank, spill, slot)` of `minimapLookupHeaderGenProg`. -/
structure MinimapLookupResult where
  /-- Indicator `1` if the key is active in the header, `0` otherwise. -/
  found : ℕ
  /-- Sorted rank of the key in the active set (`0` when `found = 0`). -/
  rank : ℕ
  /-- Spillover digit `k_u` of the key (`0` when `found = 0`). -/
  spill : ℕ
  /-- Matched payload slot index `b_u` of the key (`0` when `found = 0`). -/
  slot : ℕ
  deriving DecidableEq

/-- Faithful 4-word encoding of `MinimapLookupResult`. -/
word_enc_structure encMinimapLookupResult : MinimapLookupResult where
  found : wordWords, rank : wordWords, spill : wordWords, slot : wordWords

instance : WordEncoding MinimapLookupResult := ⟨4, encMinimapLookupResult⟩

/-- Return record `(found, quot, val)` of `minimapQueryGenProg`. -/
structure MinimapQueryResult where
  /-- Indicator `1` if the key is present in the leaf, `0` otherwise. -/
  found : ℕ
  /-- Decoded quotient `q < Q` (`0` when `found = 0`). -/
  quot : ℕ
  /-- Decoded value `v < V` (`0` when `found = 0`). -/
  val : ℕ
  deriving DecidableEq

/-- Faithful 3-word encoding of `MinimapQueryResult`. -/
word_enc_structure encMinimapQueryResult : MinimapQueryResult where
  found : wordWords, quot : wordWords, val : wordWords

instance : WordEncoding MinimapQueryResult := ⟨3, encMinimapQueryResult⟩

/-- Pure bitstream representation invariant tying `loc` in `mem` to a well-formed
`Minimap.FixedEncoded e.uLeaf e.nLeaf X`. -/
structure LeafMinimapRep (e : MinimapEnv) (mSp X : ℕ)
    (scheme : DynamicMatching.Scheme e.uLeaf e.nLeaf) (loc : LeafLoc)
    (enc : Minimap.FixedEncoded e.uLeaf e.nLeaf X) (mem : ℕ → ℕ) : Prop where
  /-- Encoded leaf is well-formed under `scheme`. -/
  wf : Minimap.WellFormed le_rfl scheme enc
  /-- Header bits at `loc.hdrBitOff` equal `enc.header.val`. -/
  hdr_eq : readBitsAt e.streamBase loc.hdrBitOff e.hdrBits e.w mem = enc.header.val
  /-- Slot `b` at `loc.slotsBitOff + b * mSp` stores `(enc.slots b).val`. -/
  slots_eq : ∀ b : Fin e.nLeaf,
    readLeafSlotVal e.streamBase (loc.slotsBitOff + b.val * mSp) mSp e.w mem = (enc.slots b).val

/-- `LeafMinimapRep` depends only on the header field and the `nLeaf` spillover slots. -/
theorem LeafMinimapRep.congr {e : MinimapEnv} {mSp X : ℕ}
    {scheme : DynamicMatching.Scheme e.uLeaf e.nLeaf} {loc : LeafLoc}
    {enc : Minimap.FixedEncoded e.uLeaf e.nLeaf X} {mem mem' : ℕ → ℕ}
    (h : LeafMinimapRep e mSp X scheme loc enc mem)
    (hhdr : readBitsAt e.streamBase loc.hdrBitOff e.hdrBits e.w mem' =
      readBitsAt e.streamBase loc.hdrBitOff e.hdrBits e.w mem)
    (hslots : ∀ b : Fin e.nLeaf,
      readLeafSlot e.streamBase (loc.slotsBitOff + b.val * mSp) mSp e.w mem' =
        readLeafSlot e.streamBase (loc.slotsBitOff + b.val * mSp) mSp e.w mem) :
    LeafMinimapRep e mSp X scheme loc enc mem' where
  wf := h.wf
  hdr_eq := hhdr.trans h.hdr_eq
  slots_eq b := by simpa only [readLeafSlotVal, hslots b] using h.slots_eq b

/-- Shared validity bundle for leaf `Minimap` operations on `ctx` against bitstream state `s`. -/
structure LeafCtxValid (w totalBits Q V : ℕ) (ctx : MinimapLeafCtx)
    (scheme : DynamicMatching.Scheme ctx.env.uLeaf ctx.env.nLeaf)
    (enc : Minimap.FixedEncoded ctx.env.uLeaf ctx.env.nLeaf (Q * V)) (s : Memory.State) : Prop where
  /-- Environment word width equals machine word width `w`. -/
  env_w : ctx.env.w = w
  /-- Spillover word width equals machine word width `w`. -/
  spill_w : ctx.spill.w = w
  /-- Machine word width satisfies `11 ≤ w` (for two-word spillover arithmetic). -/
  w_ge : 11 ≤ w
  /-- Spillover value bound equals `V`. -/
  valBound_eq : ctx.spill.valBound = V
  /-- Value bound `V` fits in `w` bits. -/
  valBound_lt : V < 2 ^ w
  /-- Spillover memory width equals `Spillover.memBits (Q * V) nLeaf`. -/
  memBits_eq : ctx.spill.memBits = Spillover.memBits (Q * V) ctx.env.nLeaf
  /-- Quotient bound `Q` fits within `2 ^ w`. -/
  quot_le : Q ≤ 2 ^ w
  /-- Header bits lie inside `[0, totalBits)`. -/
  hdr_bd : ctx.loc.hdrBitOff + ctx.env.hdrBits ≤ totalBits
  /-- Packed payload slots lie inside `[0, totalBits)`. -/
  slots_bd : ctx.loc.slotsBitOff + ctx.env.nLeaf * ctx.spill.memBits ≤ totalBits
  /-- Shared lookup tables (`powK` and `subTab`) lie inside `[0, totalBits)`. -/
  tables_bd : mmLookupEndOff ctx.env ≤ totalBits
  /-- Unified bitstream is allocated below `s.frontier`. -/
  frontier_le : ctx.env.streamBase + packedWords totalBits 1 w ≤ s.frontier
  /-- Shared lookup tables are valid in `s.mem`. -/
  tables_rep : MinimapTablesRep ctx.env (Q * V) scheme s.mem
  /-- Leaf header and slots represent `enc` in `s.mem`. -/
  leaf_rep : LeafMinimapRep ctx.env ctx.spill.memBits (Q * V) scheme ctx.loc enc s.mem

/-- Parameter-free `Memory.Prog` realizing `Minimap.lookupHeader` against shared lookup tables. -/
def minimapLookupHeaderGenProg : MinimapEnv × (ℕ × ℕ) → Memory.Prog MinimapLookupResult
  | (e, (hdr, u)) => do
    let kPowN ← readBitsAtGenProg
      ⟨e.streamBase, e.mmTabBitOff + e.nLeaf * e.hdrBits, e.hdrBits, e.w⟩
    let subIdx ← pure (hdr / kPowN)
    let spillIdx ← pure (hdr % kPowN)
    let entry ← readBitsAtGenProg
      ⟨e.streamBase, e.subTabOff + (subIdx * e.uLeaf + u) * e.subEntryBits, e.subEntryBits, e.w⟩
    if entry = 0 then pure ⟨0, 0, 0, 0⟩
    else
      let dec ← pure (entry - 1)
      let rU ← pure (dec % e.nLeaf)
      let bU ← pure (dec / e.nLeaf)
      let kPowR ← readBitsAtGenProg ⟨e.streamBase, e.mmTabBitOff + rU * e.hdrBits, e.hdrBits, e.w⟩
      let kU ← pure ((spillIdx / kPowR) % e.spillRadix)
      pure ⟨1, rU, kU, bU⟩

/-- Visible safety domain for `minimapLookupHeaderGenProg`. -/
@[expose] def MinimapLookupHeaderPre (w : ℕ) : MinimapEnv × (ℕ × ℕ) → Memory.State → Prop
  | (e, (hdr, u)), s =>
    ∃ totalBits,
      e.w = w ∧ 1 ≤ e.nLeaf ∧ 1 ≤ e.spillRadix ∧ e.hdrBits ≤ w ∧ 1 ≤ e.subEntryBits ∧
      e.subEntryBits ≤ w ∧ u < e.uLeaf ∧
      hdr < (e.uLeaf.choose e.nLeaf) *
        readBitsAt e.streamBase (e.mmTabBitOff + e.nLeaf * e.hdrBits) e.hdrBits w s.mem ∧
      (∀ r ≤ e.nLeaf,
        1 ≤ readBitsAt e.streamBase (e.mmTabBitOff + r * e.hdrBits) e.hdrBits w s.mem) ∧
      e.subTabOff = mmSubTabOff e ∧ mmLookupEndOff e ≤ totalBits ∧
      Fits w totalBits ∧ e.streamBase + packedWords totalBits 1 w ≤ s.frontier

/-- Every entry `r ≤ e.nLeaf` of the `powK` table lies strictly inside `[0, totalBits)`. -/
theorem minimap_powK_off_lt {totalBits r : ℕ} {e : MinimapEnv}
    (hhb_pos : 0 < e.hdrBits) (hr : r ≤ e.nLeaf) (htab_bd : mmLookupEndOff e ≤ totalBits) :
    e.mmTabBitOff + r * e.hdrBits < totalBits := by
  wram_omega [StrideOmega.mul_add_le_of_lt (s := e.hdrBits) (Nat.lt_add_one_of_le hr)]

private theorem mm_subTab_off_lt {totalBits subIdx u : ℕ} {e : MinimapEnv}
    (hsub_lt : subIdx < e.uLeaf.choose e.nLeaf) (hu_lt : u < e.uLeaf) (hseb1 : 1 ≤ e.subEntryBits)
    (hso_eq : e.subTabOff = mmSubTabOff e) (htab_bd : mmLookupEndOff e ≤ totalBits) :
    e.subTabOff + (subIdx * e.uLeaf + u) * e.subEntryBits < totalBits := by
  wram_omega [StrideOmega.mul_add_le_of_lt (s := e.subEntryBits)
    (Nat.mul_comm subIdx e.uLeaf ▸ Nat.mul_add_lt_mul_of_lt_of_lt hsub_lt hu_lt)]

/-- Uniform parameter-free `Realizes .exact` certificate for `minimapLookupHeaderGenProg`. -/
theorem realizes_minimapLookupHeaderGen :
    Realizes .exact minimapLookupHeaderGenProg WordEncoding.encode WordEncoding.encode
      MinimapLookupHeaderPre (fun _ _ => 0) := by
  realize [realizes_readBitsAtGen]
  all_goals
    rcases d with ⟨e, hdr, u⟩
    obtain ⟨totalBits, rfl, hn1, hK1, hhb_w, hseb1, hseb_w, hu_lt, hhdr_lt,
      hpow_pos, hso_eq, htab_bd, hfit_tb, hfr⟩ := h
    simp only [clientState_readBitsAtGenProg, clientResult_readBitsAtGenProg] at *
    have hw : 0 < e.w := Nat.lt_of_lt_of_le hseb1 hseb_w
  all_goals first
    | omega
    | exact Nat.one_lt_two_pow hw.ne'
    | exact Nat.ne_of_gt (hpow_pos _ le_rfl)
    | exact Nat.ne_of_gt (hpow_pos _ (Nat.mod_lt _ hn1).le)
    | (have hsub := mm_subTab_off_lt (Nat.div_lt_of_lt_mul (Nat.mul_comm _ _ ▸ hhdr_lt))
         hu_lt hseb1 hso_eq htab_bd
       first
       | exact hsub.trans hfit_tb
       | exact ((Nat.le_mul_of_pos_right _ hseb1).trans (Nat.le_add_left _ _)).trans_lt
           (hsub.trans hfit_tb)
       | exact ⟨totalBits, rfl, hw, hseb_w, hsub, hfr⟩)
    | (have hhb_pos : 0 < e.hdrBits := Nat.pos_of_ne_zero fun h0 => Nat.lt_irrefl 1 (by
         simpa only [h0, pow_zero] using
           (hpow_pos e.nLeaf le_rfl).trans_lt (readBitsAt_lt _ _ _ _ _))
       have hpo {r} (hr : r ≤ e.nLeaf) := minimap_powK_off_lt hhb_pos hr htab_bd
       first
       | exact (hpo le_rfl).trans hfit_tb
       | exact ⟨totalBits, rfl, hw, hhb_w, hpo le_rfl, hfr⟩
       | exact (hpo (Nat.mod_lt _ hn1).le).trans hfit_tb
       | exact ⟨totalBits, rfl, hw, hhb_w, hpo (Nat.mod_lt _ hn1).le, hfr⟩)

/-- `Memory.FramedTriple` specification for `minimapLookupHeaderGenProg`, proving cost `≤ 6`,
empty modifies-set, and exact agreement with `Minimap.lookupHeader`. -/
theorem minimapLookupHeader_framedTriple {w totalBits X : ℕ} {e : MinimapEnv}
    {scheme : DynamicMatching.Scheme e.uLeaf e.nLeaf} {s : Memory.State}
    (hew : e.w = w) (htab_bd : mmLookupEndOff e ≤ totalBits)
    (hfr : e.streamBase + packedWords totalBits 1 w ≤ s.frontier)
    (hrep : MinimapTablesRep e X scheme s.mem)
    (hdr : Fin (Minimap.headerUniv e.uLeaf e.nLeaf X e.nLeaf)) (u : Fin e.uLeaf) :
    Memory.FramedTriple w s (minimapLookupHeaderGenProg (e, (hdr.val, u.val))) 6 ∅ fun out t =>
      t = s ∧
      match Minimap.lookupHeader scheme hdr u with
      | none => out = ⟨0, 0, 0, 0⟩
      | some (kU, bU) =>
        let dec := (Minimap.headerEquiv e.uLeaf e.nLeaf (Spillover.spillUniv X e.nLeaf)).symm hdr
        ∃ (hu : u ∈ dec.1.val),
          out = ⟨1, ((dec.1.val.orderIsoOfFin dec.1.property).symm ⟨u, hu⟩).val,
            kU.val, bU.val⟩ := by
  subst hew
  have hw := hrep.hdrBits_pos.trans_le hrep.hdrBits_le_w
  set K := Spillover.spillUniv X e.nLeaf
  set dec := (Minimap.headerEquiv e.uLeaf e.nLeaf K).symm hdr
  set subIdx := Cslib.BitString.subsetEquiv e.uLeaf e.nLeaf dec.1
  set spillIdx := finFunctionFinEquiv dec.2
  have hK_pos : 0 < Spillover.spillUniv X e.nLeaf := hrep.spillRadix_eq ▸ hrep.spillRadix_pos
  simp only [minimapLookupHeaderGenProg, pure_bind]
  refine readBitsAtGenProg_framedTriple_bind (c₂ := 4) hw _ _ _
    (minimap_powK_off_lt hrep.hdrBits_pos le_rfl htab_bd) hfr ?_
  have hhdr_val : hdr.val = spillIdx.val + K ^ e.nLeaf * subIdx.val :=
    Minimap.val_eq_headerEquiv_symm hdr
  rw [hrep.powK_eq _ le_rfl, hrep.spillRadix_eq, hhdr_val, Nat.add_mul_div_left _ _
    (Nat.pow_pos hK_pos), Nat.div_eq_of_lt spillIdx.isLt, zero_add, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt spillIdx.isLt]
  refine readBitsAtGenProg_framedTriple_bind (c₂ := 2) hw _ _ _
    (mm_subTab_off_lt subIdx.isLt u.isLt hrep.subEntryBits_pos hrep.subTabOff_eq htab_bd) hfr ?_
  rw [hrep.subTab_eq subIdx u, Equiv.symm_apply_apply]
  by_cases hu : u ∈ dec.1.val
  · set rU := (dec.1.val.orderIsoOfFin dec.1.property).symm ⟨u, hu⟩
    rw [dite_eq_left hu, ite_eq_right (by omega), Nat.add_assoc 1, Nat.add_sub_cancel_left,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt rU.isLt,
      Nat.add_mul_div_left _ _ hrep.nLeaf_pos, Nat.div_eq_of_lt rU.isLt, zero_add]
    refine readBitsAtGenProg_framedTriple_bind (c₂ := 0) hw _ _ _
      (minimap_powK_off_lt hrep.hdrBits_pos rU.isLt.le htab_bd) hfr ?_
    rw [hrep.powK_eq _ rU.isLt.le, hrep.spillRadix_eq, ← Cslib.Radix.digit_eq_div_pow_mod,
      Cslib.Radix.digit_finFunctionFinEquiv dec.2 rU]
    exact .pure ⟨rfl, (Minimap.lookupHeader_of_mem le_rfl scheme hdr hu).symm ▸ ⟨hu, rfl⟩⟩
  · rw [dite_eq_right hu, ite_eq_left rfl]
    exact .pure ⟨rfl, (Minimap.lookupHeader_of_notMem scheme hu).symm ▸ rfl⟩

/-- Parameter-free `Memory.Prog` leaf query realizing `Minimap.queryFin`. -/
def minimapQueryGenProg : MinimapLeafCtx × ℕ → Memory.Prog MinimapQueryResult
  | (ctx, u) => do
    let hdr ← readBitsAtGenProg ⟨ctx.env.streamBase, ctx.loc.hdrBitOff, ctx.env.hdrBits, ctx.env.w⟩
    let lkp ← minimapLookupHeaderGenProg (ctx.env, (hdr, u))
    if lkp.found = 0 then pure ⟨0, 0, 0⟩
    else
      let slotOff ← pure (ctx.loc.slotsBitOff + lkp.slot * ctx.spill.memBits)
      let (mLo, mHi) ← readLeafSlotGenProg
        ⟨ctx.env.streamBase, slotOff, ctx.spill.memBits, ctx.env.w⟩
      let (q, v) ← unpackLeafSpilloverGenProg (ctx.spill, ⟨lkp.spill, mLo, mHi⟩)
      pure ⟨1, q, v⟩

/-- Visible safety domain for `minimapQueryGenProg`. -/
@[expose] def MinimapQueryPre (w : ℕ) : MinimapLeafCtx × ℕ → Memory.State → Prop
  | (ctx, u), s =>
    ∃ totalBits Q scheme enc,
      LeafCtxValid w totalBits Q ctx.spill.valBound ctx scheme enc s ∧
      ctx.spill.muLo = barrettMuLo w ctx.spill.valBound ∧
      ctx.spill.muHi = barrettMuHi w ctx.spill.valBound ∧ u < ctx.env.uLeaf ∧ Fits w totalBits

/-- Parameter-free `Memory.Prog` in-place leaf value overwrite realizing `Minimap.overwrite`. -/
def minimapOverwriteGenProg : MinimapLeafCtx × LeafEntry → Memory.Prog Unit
  | (ctx, entry) => do
    let hdr ← readBitsAtGenProg ⟨ctx.env.streamBase, ctx.loc.hdrBitOff, ctx.env.hdrBits, ctx.env.w⟩
    let lkp ← minimapLookupHeaderGenProg (ctx.env, (hdr, entry.key))
    if lkp.found = 0 then pure ()
    else
      let sw ← packLeafSpilloverGenProg (ctx.spill, (entry.quot, entry.val))
      let kPowR ← readBitsAtGenProg
        ⟨ctx.env.streamBase, ctx.env.mmTabBitOff + lkp.rank * ctx.env.hdrBits,
          ctx.env.hdrBits, ctx.env.w⟩
      let oldTerm ← pure (lkp.spill * kPowR)
      let newTerm ← pure (sw.spill * kPowR)
      let hdr' ← pure ((hdr - oldTerm) + newTerm)
      let slotOff ← pure (ctx.loc.slotsBitOff + lkp.slot * ctx.spill.memBits)
      writeLeafSlotGenProg (⟨ctx.env.streamBase, slotOff, ctx.spill.memBits, ctx.env.w⟩,
        (sw.mLo, sw.mHi))
      writeBitsAtGenProg (⟨ctx.env.streamBase, ctx.loc.hdrBitOff, ctx.env.hdrBits, ctx.env.w⟩, hdr')

/-- Visible safety domain for `minimapOverwriteGenProg`. -/
@[expose] def MinimapOverwritePre (w : ℕ) : MinimapLeafCtx × LeafEntry → Memory.State → Prop
  | (ctx, entry), s =>
    ∃ totalBits Q scheme enc,
      LeafCtxValid w totalBits Q ctx.spill.valBound ctx scheme enc s ∧
      entry.quot < Q ∧ entry.val < ctx.spill.valBound ∧ entry.key < ctx.env.uLeaf ∧ Fits w totalBits

section
variable {w totalBits Q V : ℕ} {ctx : MinimapLeafCtx}
  {scheme : DynamicMatching.Scheme ctx.env.uLeaf ctx.env.nLeaf}
  {enc : Minimap.FixedEncoded ctx.env.uLeaf ctx.env.nLeaf (Q * V)} {s : Memory.State}

/-- Spillover radix `Spillover.spillUniv (Q * V) nLeaf` fits within `2 ^ w`. -/
theorem LeafCtxValid.spillUniv_le (hc : LeafCtxValid w totalBits Q V ctx scheme enc s) :
    Spillover.spillUniv (Q * V) ctx.env.nLeaf ≤ 2 ^ w :=
  ((Nat.le_self_pow (Nat.one_le_iff_ne_zero.mp hc.tables_rep.nLeaf_pos) _).trans
    (Nat.le_mul_of_pos_left _ (Nat.choose_pos hc.tables_rep.nLeaf_le_uLeaf))).trans
    (hc.tables_rep.hdrUniv_le_pow.trans
      (Nat.pow_le_pow_right two_pos (hc.env_w ▸ hc.tables_rep.hdrBits_le_w)))

/-- Payload slot width `ctx.spill.memBits` fits strictly below `2 * w`. -/
theorem LeafCtxValid.memBits_lt (hc : LeafCtxValid w totalBits Q V ctx scheme enc s) :
    ctx.spill.memBits < 2 * w := by
  have := hc.w_ge
  exact hc.memBits_eq ▸ memBits_lt_of_lt_two_pow (by omega)
    ((two_mul w ▸ Nat.pow_add 2 w w).symm ▸ (Nat.mul_le_mul_right V hc.quot_le).trans_lt
      (Nat.mul_lt_mul_of_pos_left hc.valBound_lt (Nat.two_pow_pos w)))

/-- Every slot `b : Fin ctx.env.nLeaf` fits inside `[0, totalBits)`. -/
theorem LeafCtxValid.slot_bd (hc : LeafCtxValid w totalBits Q V ctx scheme enc s)
    (b : Fin ctx.env.nLeaf) :
    ctx.loc.slotsBitOff + b.val * ctx.spill.memBits + ctx.spill.memBits ≤ totalBits := by
  rw [Nat.add_assoc]
  exact (Nat.add_le_add_left (StrideOmega.mul_add_le_of_lt (s := ctx.spill.memBits) b.isLt) _).trans
    hc.slots_bd

/-- Shared safety setup for reading a leaf header and invoking `minimapLookupHeaderGenProg`. -/
theorem minimap_leaf_setup (hc : LeafCtxValid w totalBits Q V ctx scheme enc s) {u : ℕ}
    (hu_lt : u < ctx.env.uLeaf) (hfit_tb : Fits w totalBits) :
    BitAccessPre w ⟨ctx.env.streamBase, ctx.loc.hdrBitOff, ctx.env.hdrBits, ctx.env.w⟩ s ∧
    MinimapLookupHeaderPre w (ctx.env, (enc.header.val, u)) s := by
  obtain rfl := hc.env_w.symm
  exact ⟨⟨totalBits, rfl, Nat.lt_of_lt_of_le (by decide) hc.w_ge, hc.tables_rep.hdrBits_le_w,
      (Nat.lt_add_of_pos_right hc.tables_rep.hdrBits_pos).trans_le hc.hdr_bd, hc.frontier_le⟩,
    ⟨totalBits, rfl, hc.tables_rep.nLeaf_pos, hc.tables_rep.spillRadix_pos,
      hc.tables_rep.hdrBits_le_w, hc.tables_rep.subEntryBits_pos, hc.tables_rep.subEntryBits_le_w,
      hu_lt, (hc.tables_rep.powK_eq _ le_rfl).symm ▸ hc.tables_rep.spillRadix_eq.symm ▸
        enc.header.isLt,
      fun r hr => (hc.tables_rep.powK_eq r hr).symm ▸
        Nat.one_le_pow r _ hc.tables_rep.spillRadix_pos,
      hc.tables_rep.subTabOff_eq, hc.tables_bd, hfit_tb, hc.frontier_le⟩⟩

private theorem minimap_unpack_slot (hc : LeafCtxValid w totalBits Q V ctx scheme enc s)
    (hmuLo : ctx.spill.muLo = barrettMuLo w V) (hmuHi : ctx.spill.muHi = barrettMuHi w V)
    {u : Fin ctx.env.uLeaf} {kU : Fin (Spillover.spillUniv (Q * V) ctx.env.nLeaf)}
    {bU : Fin ctx.env.nLeaf} (hopt : Minimap.lookupHeader scheme enc.header u = some (kU, bU))
    (hu_dec : u ∈ ((Minimap.headerEquiv ctx.env.uLeaf ctx.env.nLeaf
      (Spillover.spillUniv (Q * V) ctx.env.nLeaf)).symm enc.header).1.val) :
    let slOff := ctx.loc.slotsBitOff + bU.val * ctx.spill.memBits
    let sw : LeafSpillWord := ⟨kU.val,
      (readLeafSlot ctx.env.streamBase slOff ctx.spill.memBits w s.mem).1,
      (readLeafSlot ctx.env.streamBase slOff ctx.spill.memBits w s.mem).2⟩
    Spillover.decodeVal (kU, enc.slots bU) < Q * V ∧
    UnpackLeafSpilloverPre w (ctx.spill, sw) s ∧
    Memory.FramedTriple w s (unpackLeafSpilloverGenProg (ctx.spill, sw)) 0 ∅ fun qv t =>
      t = s ∧ qv.1 = Spillover.decodeVal (kU, enc.slots bU) / V ∧
      qv.2 = Spillover.decodeVal (kU, enc.slots bU) % V ∧
      qv.1 < Q ∧ qv.2 < V ∧ qv.1 * V + qv.2 = Spillover.decodeVal (kU, enc.slots bU) := by
  have hwf_u : Spillover.decodeVal (kU, enc.slots bU) < Q * V := by_contra fun hdv => by
    have his := (Minimap.wellFormed_iff_queryFin_isSome le_rfl scheme enc).mp hc.leaf_rep.wf u
      ((Minimap.activeSet_eq_headerEquiv_symm enc).symm ▸ hu_dec)
    simp [Minimap.queryFin, hopt, Spillover.decode?, hdv] at his
  exact ⟨hwf_u, unpackLeafSpillover_framedTriple hc.spill_w hc.w_ge hc.valBound_eq hc.valBound_lt
    hmuLo hmuHi hc.memBits_eq hc.quot_le rfl (hc.env_w ▸ hc.leaf_rep.slots_eq bU)
    ((readLeafSlot_bounds ..).1.trans_le (Nat.pow_le_pow_right two_pos (Nat.min_le_right _ _)))
    hwf_u⟩

private theorem minimap_lookup_found_realize
    (hctx : LeafCtxValid w totalBits Q V ctx scheme enc s) {u : ℕ}
    (hu_lt : u < ctx.env.uLeaf) (hfit_tb : Fits w totalBits)
    (hfound : ((Memory.spec 0).clientResult s
      (minimapLookupHeaderGenProg (ctx.env, (enc.header.val, u)))).found ≠ 0) :
    let dec := (Minimap.headerEquiv ctx.env.uLeaf ctx.env.nLeaf
      (Spillover.spillUniv (Q * V) ctx.env.nLeaf)).symm enc.header
    (Memory.spec 0).clientState s (minimapLookupHeaderGenProg (ctx.env, (enc.header.val, u))) = s ∧
    ∃ (hu_act : ⟨u, hu_lt⟩ ∈ dec.1.val),
      let rU := (dec.1.val.orderIsoOfFin dec.1.property).symm ⟨⟨u, hu_lt⟩, hu_act⟩
      let bU := DynamicMatching.matching scheme dec.1.val dec.1.property.le ⟨⟨u, hu_lt⟩, hu_act⟩
      (Memory.spec 0).clientResult s (minimapLookupHeaderGenProg (ctx.env, (enc.header.val, u))) =
        ⟨1, rU.val, (dec.2 rU).val, bU.val⟩ ∧
      Minimap.lookupHeader scheme enc.header ⟨u, hu_lt⟩ = some (dec.2 rU, bU) ∧
      Fits w (ctx.loc.slotsBitOff + bU.val * ctx.spill.memBits) ∧
      LeafSlotPre w ⟨ctx.env.streamBase, ctx.loc.slotsBitOff + bU.val * ctx.spill.memBits,
        ctx.spill.memBits, ctx.env.w⟩ s := by
  intro dec
  obtain ⟨hlkp_st, hlkp_res⟩ := (framedTriple_iff_realization.mp
    (minimapLookupHeader_framedTriple hctx.env_w hctx.tables_bd hctx.frontier_le
      hctx.tables_rep enc.header ⟨u, hu_lt⟩)).2.2.2
  by_cases hu_act : ⟨u, hu_lt⟩ ∈ dec.1.val
  · have hopt := Minimap.lookupHeader_of_mem le_rfl scheme enc.header hu_act
    obtain ⟨_, hres⟩ := hopt ▸ hlkp_res
    have hb_bd := hctx.slot_bd
      (DynamicMatching.matching scheme dec.1.val dec.1.property.le ⟨⟨u, hu_lt⟩, hu_act⟩)
    exact ⟨hlkp_st, hu_act, hres, hopt, ((Nat.le_add_right _ _).trans hb_bd).trans_lt hfit_tb,
      ⟨totalBits, hctx.env_w, Nat.lt_of_lt_of_le (by decide) hctx.w_ge, hctx.memBits_lt.le,
        hb_bd, fun hw_lt => ((Nat.add_lt_add_left hw_lt _).trans_le hb_bd).trans hfit_tb,
        hctx.frontier_le⟩⟩
  · exact absurd (congrArg MinimapLookupResult.found
      (Minimap.lookupHeader_of_notMem scheme hu_act ▸ hlkp_res)) hfound

/-- `Memory.FramedTriple` specification for `minimapQueryGenProg`, proving cost `≤ 12`, empty
modifies-set, and exact agreement with `Minimap.queryFin`. -/
theorem minimapQuery_framedTriple (hc : LeafCtxValid w totalBits Q V ctx scheme enc s)
    (hmuLo : ctx.spill.muLo = barrettMuLo w V) (hmuHi : ctx.spill.muHi = barrettMuHi w V)
    (u : Fin ctx.env.uLeaf) :
    Memory.FramedTriple w s (minimapQueryGenProg (ctx, u.val)) 12 ∅ fun out t =>
      t = s ∧
      match (Minimap.queryFin scheme enc u).map finProdFinEquiv.symm with
      | none => out = ⟨0, 0, 0⟩
      | some (q, v) => out = ⟨1, q.val, v.val⟩ := by
  obtain rfl := hc.env_w.symm
  have hw_pos : 0 < ctx.env.w := Nat.lt_of_lt_of_le (by decide) hc.w_ge
  simp only [minimapQueryGenProg, pure_bind]
  refine readBitsAtGenProg_framedTriple_bind (c₂ := 10) hw_pos _ _ _
    ((Nat.lt_add_of_pos_right hc.tables_rep.hdrBits_pos).trans_le hc.hdr_bd) hc.frontier_le ?_
  rw [hc.leaf_rep.hdr_eq]
  refine (minimapLookupHeader_framedTriple rfl hc.tables_bd hc.frontier_le
    hc.tables_rep enc.header u).call (c₂ := 4) subset_rfl fun _ _ ⟨ht₂, hlkp₂⟩ _ => ht₂.symm ▸ ?_
  rcases hopt : Minimap.lookupHeader scheme enc.header u with _ | ⟨kU, bU⟩ <;>
    simp only [hopt] at hlkp₂
  · rw [hlkp₂, ite_eq_left rfl]
    exact .pure ⟨rfl, by simp [Minimap.queryFin, hopt]⟩
  · obtain ⟨hu_act, rfl⟩ := hlkp₂
    rw [ite_eq_right Nat.one_ne_zero]
    obtain ⟨hwf_u, _, hunp⟩ := minimap_unpack_slot hc hmuLo hmuHi hopt hu_act
    refine (readLeafSlotGenProg_framedTriple rfl hw_pos (hc.slot_bd bU)
      hc.frontier_le).call_eq (c₂ := 0) subset_rfl ?_
    refine hunp.call (c₂ := 0) subset_rfl fun qv _ ⟨ht₄, _, _, hq_lt, hv_lt, hmul⟩ _ =>
      ht₄ ▸ .pure ⟨rfl, ?_⟩
    simp only [Minimap.queryFin, hopt, Spillover.decode?, dite_eq_left hwf_u, Option.map_some]
    rw [(finProdFinEquiv.symm_apply_eq (y := (⟨qv.1, hq_lt⟩, ⟨qv.2, hv_lt⟩))).mpr (Fin.ext (by
      simpa only [finProdFinEquiv_apply_val, Nat.mul_comm, Nat.add_comm] using hmul.symm))]

end

/-- Uniform parameter-free `Realizes .exact` certificate for `minimapQueryGenProg`. -/
theorem realizes_minimapQueryGen :
    Realizes .exact minimapQueryGenProg WordEncoding.encode WordEncoding.encode
      MinimapQueryPre (fun _ _ => 0) := by
  realize [realizes_readBitsAtGen, realizes_minimapLookupHeaderGen, realizes_readLeafSlotGen,
    realizes_unpackLeafSpilloverGen]
  all_goals
    rcases d with ⟨ctx, u⟩
    obtain ⟨totalBits, Q, scheme, enc, hctx, hmuLo, hmuHi, hu_lt, hfit_tb⟩ := h
    simp only [clientState_readBitsAtGenProg, clientResult_readBitsAtGenProg,
      hctx.leaf_rep.hdr_eq] at *
  all_goals first
    | exact (minimap_leaf_setup hctx hu_lt hfit_tb).1
    | exact (minimap_leaf_setup hctx hu_lt hfit_tb).2
    | exact Nat.one_lt_two_pow (Nat.lt_of_lt_of_le (by decide) hctx.w_ge).ne'
    | (obtain ⟨hst, hu_act, hres, hopt, hfit, hpre⟩ :=
         minimap_lookup_found_realize hctx hu_lt hfit_tb hc
       simp only [hst, hres]
       first
       | exact hfit
       | exact hpre
       | (simp only [clientState_readLeafSlotGenProg, clientResult_readLeafSlotGenProg, hctx.env_w]
          exact (minimap_unpack_slot hctx hmuLo hmuHi hopt hu_act).2.1))

private theorem minimap_overwrite_eq_mk {U' n' X : ℕ} (scheme : DynamicMatching.Scheme U' n')
    {enc : Minimap.FixedEncoded U' n' X} (hwf : Minimap.WellFormed le_rfl scheme enc)
    {u : Fin U'}
    (hu_dec : u ∈ ((Minimap.headerEquiv U' n' (Spillover.spillUniv X n')).symm enc.header).1.val)
    {v : ℕ} (hv : v < X) :
    let dec := (Minimap.headerEquiv U' n' (Spillover.spillUniv X n')).symm enc.header
    let ep := Spillover.encode n' (⟨v, hv⟩ : Fin X)
    Minimap.Encoded.mk (Minimap.headerEquiv U' n' (Spillover.spillUniv X n') (dec.1,
      Function.update dec.2 ((dec.1.val.orderIsoOfFin dec.1.property).symm ⟨u, hu_dec⟩) ep.1))
      (Function.update enc.slots (DynamicMatching.matching scheme dec.1.val dec.1.property.le
        ⟨u, hu_dec⟩) ep.2) = Minimap.overwrite le_rfl scheme enc u v hv := by
  intro dec ep
  set rU := (dec.1.val.orderIsoOfFin dec.1.property).symm ⟨u, hu_dec⟩
  set bU := DynamicMatching.matching scheme dec.1.val dec.1.property.le ⟨u, hu_dec⟩
  let enc' : Minimap.FixedEncoded U' n' X := ⟨Minimap.headerEquiv U' n' _
    (dec.1, Function.update dec.2 rU ep.1), Function.update enc.slots bU ep.2⟩
  have hsymm := Equiv.symm_apply_apply (Minimap.headerEquiv U' n' _)
    (dec.1, Function.update dec.2 rU ep.1)
  have hu : u ∈ Minimap.activeSet enc := (Minimap.activeSet_eq_headerEquiv_symm enc).symm ▸ hu_dec
  have hact' : Minimap.activeSet enc' = Minimap.activeSet enc := by
    rw [Minimap.activeSet_eq_headerEquiv_symm, hsymm, ← Minimap.activeSet_eq_headerEquiv_symm]
  have hq : Minimap.query scheme enc' =
      Minimap.query scheme (Minimap.overwrite le_rfl scheme enc u v hv) := funext fun a => by
    rw [Minimap.query_overwrite le_rfl scheme enc u v hv hu]
    by_cases ha : a ∈ dec.1.val
    · rw [Minimap.query, Minimap.queryFin, Minimap.lookupHeader_eq, hsymm]
      simp only [dite_eq_left ha,
        DynamicMatching.matching_apply scheme dec.1.val dec.1.property.le ⟨a, ha⟩, Option.map_some,
        enc', rU, bU]
      rcases eq_or_ne a u with rfl | hau
      · simp only [Function.update_self, Prod.mk.eta, ep, Spillover.decode?_encode, Option.map_some]
      · have hne : (⟨a, ha⟩ : dec.1.val) ≠ ⟨u, hu_dec⟩ := fun h => hau (congrArg Subtype.val h)
        simp only [Function.update_of_ne hau, Minimap.query, Minimap.queryFin,
          Minimap.lookupHeader_of_mem le_rfl scheme enc.header ha,
          Function.update_of_ne ((dec.1.val.orderIsoOfFin dec.1.property).symm.injective.ne hne),
          Function.update_of_ne ((DynamicMatching.matching scheme _ _).injective.ne hne)]
        rfl
    · have ha' : a ∉ Minimap.activeSet enc :=
        (Minimap.activeSet_eq_headerEquiv_symm enc).symm ▸ ha
      simp only [Function.update_of_ne (fun h : a = u => ha' (h ▸ hu)), Minimap.query,
        Minimap.queryFin_of_notMem scheme enc' (hact'.symm ▸ ha'),
        Minimap.queryFin_of_notMem scheme enc ha']
  have hwf_ov := Minimap.wellFormed_overwrite le_rfl scheme hwf u v hv
  exact Minimap.eq_of_query_eq_fixed scheme ((Minimap.wellFormed_iff_query_isSome le_rfl scheme
    enc').mpr fun a ha => hq ▸ (Minimap.wellFormed_iff_query_isSome le_rfl scheme _).mp hwf_ov a
    (by simpa only [Minimap.activeSet_overwrite, ← hact'] using ha)) hwf_ov hq

section
variable {w totalBits Q V : ℕ} {ctx : MinimapLeafCtx}
  {scheme : DynamicMatching.Scheme ctx.env.uLeaf ctx.env.nLeaf}
  {enc : Minimap.FixedEncoded ctx.env.uLeaf ctx.env.nLeaf (Q * V)} {s : Memory.State}

/-- `Memory.FramedTriple` specification for `minimapOverwriteGenProg`, proving cost `≤ 22`,
bitstream-confined frame, `Memory.WellFormed` preservation, exact `Minimap.overwrite` refinement,
and disjoint-bit preservation. -/
theorem minimapOverwrite_framedTriple (hc : LeafCtxValid w totalBits Q V ctx scheme enc s)
    (hdisj_hdr : ctx.loc.hdrBitOff + ctx.env.hdrBits ≤ ctx.loc.slotsBitOff ∨
      ctx.loc.slotsBitOff + ctx.env.nLeaf * ctx.spill.memBits ≤ ctx.loc.hdrBitOff)
    (hwf_s : Memory.WellFormed w s)
    (u : Fin ctx.env.uLeaf) (hu : u ∈ Minimap.activeSet enc) (q : Fin Q) (v : Fin V) :
    have hv : q.val * V + v.val < Q * V :=
      Nat.mul_comm q.val V ▸ Nat.mul_add_lt_mul_of_lt_of_lt q.isLt v.isLt
    Memory.FramedTriple w s (minimapOverwriteGenProg (ctx, ⟨u.val, q.val, v.val⟩)) 22
      (Set.Ico ctx.env.streamBase (ctx.env.streamBase + packedWords totalBits 1 w)) fun _ t =>
      t.frontier = s.frontier ∧ Memory.WellFormed w t ∧
      LeafMinimapRep ctx.env ctx.spill.memBits (Q * V) scheme ctx.loc
        (Minimap.overwrite le_rfl scheme enc u (q.val * V + v.val) hv) t.mem ∧
      (∀ off width,
        (off + width ≤ ctx.loc.hdrBitOff ∨ ctx.loc.hdrBitOff + ctx.env.hdrBits ≤ off) →
        (off + width ≤ ctx.loc.slotsBitOff ∨
          ctx.loc.slotsBitOff + ctx.env.nLeaf * ctx.spill.memBits ≤ off) →
        readBitsAt ctx.env.streamBase off width w t.mem =
          readBitsAt ctx.env.streamBase off width w s.mem) := by
  intro hv
  obtain rfl := hc.env_w.symm
  have hw_pos : 0 < ctx.env.w := Nat.lt_of_lt_of_le (by decide) hc.w_ge
  have hhdr_lt := (Nat.lt_add_of_pos_right hc.tables_rep.hdrBits_pos).trans_le hc.hdr_bd
  set dec := (Minimap.headerEquiv ctx.env.uLeaf ctx.env.nLeaf
    (Spillover.spillUniv (Q * V) ctx.env.nLeaf)).symm enc.header
  have hu_dec : u ∈ dec.1.val := (Minimap.activeSet_eq_headerEquiv_symm enc) ▸ hu
  set rU := (dec.1.val.orderIsoOfFin dec.1.property).symm ⟨u, hu_dec⟩
  set bU := DynamicMatching.matching scheme dec.1.val dec.1.property.le ⟨u, hu_dec⟩
  have hle_off {i j : ℕ} (h : i < j) :=
    Nat.add_assoc ctx.loc.slotsBitOff (i * ctx.spill.memBits) ctx.spill.memBits ▸
      Nat.add_le_add_left (StrideOmega.mul_add_le_of_lt (s := ctx.spill.memBits) h)
        ctx.loc.slotsBitOff
  simp only [minimapOverwriteGenProg, pure_bind]
  refine readBitsAtGenProg_framedTriple_bind (c₂ := 20) hw_pos _ _ _ hhdr_lt hc.frontier_le ?_
  rw [hc.leaf_rep.hdr_eq]
  refine (minimapLookupHeader_framedTriple rfl hc.tables_bd hc.frontier_le hc.tables_rep
    enc.header u).call (c₂ := 14) (Set.empty_subset _) fun _ _ ⟨ht₂, hlkp₂⟩ _ => ht₂.symm ▸ ?_
  obtain ⟨_, rfl⟩ := Minimap.lookupHeader_of_mem le_rfl scheme enc.header hu_dec ▸ hlkp₂
  rw [ite_eq_right Nat.one_ne_zero]
  refine (packLeafSpillover_framedTriple hc.spill_w hc.w_ge hc.valBound_eq hc.valBound_lt
    hc.memBits_eq hc.quot_le q.isLt v.isLt hc.spillUniv_le).2.call (c₂ := 14) (Set.empty_subset _)
    fun sw _ ⟨ht₃, hsp_eq, hm_eq, hmlo, hmhi⟩ _ => ht₃.symm ▸ ?_
  refine readBitsAtGenProg_framedTriple_bind (c₂ := 12) hw_pos _ _ _
    (minimap_powK_off_lt hc.tables_rep.hdrBits_pos rU.isLt.le hc.tables_bd) hc.frontier_le ?_
  rw [hc.tables_rep.powK_eq rU.val rU.isLt.le, hc.tables_rep.spillRadix_eq]
  refine (writeLeafSlotGenProg_framedTriple rfl hc.memBits_lt.le (hc.slot_bd bU) hwf_s
    hc.frontier_le).call (c₂ := 4) subset_rfl fun _ t₅ ht₅ _ => ?_
  have hwf₅ : Memory.WellFormed ctx.env.w t₅ :=
    ht₅.symm ▸ ⟨hwf_s.frontier_fits, writeLeafSlot_lt_two_pow hc.memBits_lt.le hwf_s.mem_fits⟩
  subst ht₅
  refine Memory.FramedTriple.mono
    (writeBitsAtGenProg_framedTriple rfl hc.tables_rep.hdrBits_le_w hhdr_lt hwf₅ hc.frontier_le)
    le_rfl fun _ _ ht₆ => ht₆ ▸ ⟨rfl,
      hwf₅.writeBitsAt hc.tables_rep.hdrBits_le_w _, ?_, fun _ _ hdh hds => ?_⟩
  · have hmk := minimap_overwrite_eq_mk scheme hc.leaf_rep.wf hu_dec hv
    obtain ⟨_, hhdr'_eq, hhdr'_lt⟩ := minimap_hdr_update_spec hc.tables_rep enc.header rU
      (Spillover.encode ctx.env.nLeaf ⟨q.val * V + v.val, hv⟩).1
    refine ⟨Minimap.wellFormed_overwrite le_rfl scheme hc.leaf_rep.wf u _ hv, by
      rw [← hmk, hsp_eq, readBitsAt_writeBitsAt_self _ _ _ _ _ hhdr'_lt, hhdr'_eq], fun b => ?_⟩
    simp only [← hmk, readLeafSlotVal, readLeafSlot_writeBitsAt_of_disjoint hw_pos
      (hdisj_hdr.imp (·.trans (Nat.le_add_right _ _)) ((hle_off b.isLt).trans ·))]
    rcases eq_or_ne b bU with rfl | hb
    · rw [Function.update_self, readLeafSlot_writeLeafSlot_self hw_pos hmlo hmhi s.mem, hm_eq]
    · rw [Function.update_of_ne hb, readLeafSlot_writeLeafSlot_of_disjoint hw_pos
        ((lt_or_gt_of_ne (Fin.val_ne_of_ne hb)).symm.imp hle_off hle_off)]
      exact hc.leaf_rep.slots_eq b
  · rw [readBitsAt_writeBitsAt_of_disjoint hw_pos hdh.symm]
    exact readBitsAt_writeLeafSlot_of_disjoint hw_pos
      (hds.symm.imp ((hle_off bU.isLt).trans ·) (·.trans (Nat.le_add_right _ _))) s.mem

end

/-- Shared `Memory.FramedTriple` short-circuit for leaf updates that read the header, call
`minimapLookupHeaderGenProg`, and return `()` when `lkp.found = 0`. -/
theorem minimapGuard_framedTriple_of_notMem {w totalBits X : ℕ} {ctx : MinimapLeafCtx}
    {scheme : DynamicMatching.Scheme ctx.env.uLeaf ctx.env.nLeaf} {s : Memory.State}
    (hew : ctx.env.w = w) (hhdr_bd : ctx.loc.hdrBitOff + ctx.env.hdrBits ≤ totalBits)
    (htab_bd : mmLookupEndOff ctx.env ≤ totalBits)
    (hfr : ctx.env.streamBase + packedWords totalBits 1 w ≤ s.frontier)
    (htab : MinimapTablesRep ctx.env X scheme s.mem)
    (hdr : Fin (Minimap.headerUniv ctx.env.uLeaf ctx.env.nLeaf X ctx.env.nLeaf))
    (hhdr : readBitsAt ctx.env.streamBase ctx.loc.hdrBitOff ctx.env.hdrBits w s.mem = hdr.val)
    (u : Fin ctx.env.uLeaf)
    (hu : u ∉ ((Minimap.headerEquiv ctx.env.uLeaf ctx.env.nLeaf
      (Spillover.spillUniv X ctx.env.nLeaf)).symm hdr).1.val)
    (body : ℕ → MinimapLookupResult → Memory.Prog Unit) :
    Memory.FramedTriple w s
      (do
        let h ← readBitsAtGenProg
          ⟨ctx.env.streamBase, ctx.loc.hdrBitOff, ctx.env.hdrBits, ctx.env.w⟩
        let lkp ← minimapLookupHeaderGenProg (ctx.env, (h, u.val))
        if lkp.found = 0 then pure () else body h lkp)
      8 ∅ fun _ t => t = s := by
  subst hew
  refine readBitsAtGenProg_framedTriple_bind (c₂ := 6)
    (htab.hdrBits_pos.trans_le htab.hdrBits_le_w) _ _ _
    ((Nat.lt_add_of_pos_right htab.hdrBits_pos).trans_le hhdr_bd) hfr ?_
  rw [hhdr]
  refine (minimapLookupHeader_framedTriple rfl htab_bd hfr htab hdr u).call (c₂ := 0)
    subset_rfl fun _ _ ⟨ht₂, hlkp₂⟩ _ => ht₂.symm ▸ by
      simp only [Minimap.lookupHeader_of_notMem scheme hu] at hlkp₂
      rw [hlkp₂, ite_eq_left rfl]
      exact .pure rfl

/-- `Memory.FramedTriple` specification for `minimapOverwriteGenProg` on an absent key
(`u` outside the decoded active set of `hdr`), proving cost `≤ 8`, empty modifies-set, and exact
state preservation (`t = s`). -/
theorem minimapOverwrite_framedTriple_of_notMem {w totalBits X : ℕ} {ctx : MinimapLeafCtx}
    {scheme : DynamicMatching.Scheme ctx.env.uLeaf ctx.env.nLeaf} {s : Memory.State}
    (hew : ctx.env.w = w) (hhdr_bd : ctx.loc.hdrBitOff + ctx.env.hdrBits ≤ totalBits)
    (htab_bd : mmLookupEndOff ctx.env ≤ totalBits)
    (hfr : ctx.env.streamBase + packedWords totalBits 1 w ≤ s.frontier)
    (htab : MinimapTablesRep ctx.env X scheme s.mem)
    (hdr : Fin (Minimap.headerUniv ctx.env.uLeaf ctx.env.nLeaf X ctx.env.nLeaf))
    (hhdr : readBitsAt ctx.env.streamBase ctx.loc.hdrBitOff ctx.env.hdrBits w s.mem = hdr.val)
    (u : Fin ctx.env.uLeaf)
    (hu : u ∉ ((Minimap.headerEquiv ctx.env.uLeaf ctx.env.nLeaf
      (Spillover.spillUniv X ctx.env.nLeaf)).symm hdr).1.val) (q v : ℕ) :
    Memory.FramedTriple w s (minimapOverwriteGenProg (ctx, ⟨u.val, q, v⟩)) 8 ∅ fun _ t =>
      t = s :=
  minimapGuard_framedTriple_of_notMem hew hhdr_bd htab_bd hfr htab hdr hhdr u hu _

/-- Uniform parameter-free `Realizes .exact` certificate for `minimapOverwriteGenProg`. -/
theorem realizes_minimapOverwriteGen :
    Realizes .exact minimapOverwriteGenProg WordEncoding.encode WordEncoding.encode
      MinimapOverwritePre (fun _ _ => 0) := by
  realize [realizes_readBitsAtGen, realizes_minimapLookupHeaderGen, realizes_packLeafSpilloverGen,
    realizes_writeLeafSlotGen, realizes_writeBitsAtGen]
  all_goals
    rcases d with ⟨ctx, entry⟩
    obtain ⟨totalBits, Q, scheme, enc, hctx, hq_lt, hv_lt, hu_lt, hfit_tb⟩ := h
    obtain rfl := hctx.env_w.symm
    simp only [clientState_readBitsAtGenProg, clientResult_readBitsAtGenProg,
      hctx.leaf_rep.hdr_eq] at *
  all_goals first
    | exact (minimap_leaf_setup hctx hu_lt hfit_tb).1
    | exact (minimap_leaf_setup hctx hu_lt hfit_tb).2
    | exact (packLeafSpillover_framedTriple hctx.spill_w hctx.w_ge rfl hctx.valBound_lt
        hctx.memBits_eq hctx.quot_le hq_lt hv_lt hctx.spillUniv_le).1
    | (obtain ⟨hst, hu_act, hres, _, hslot_fit, hslot_pre⟩ :=
         minimap_lookup_found_realize hctx hu_lt hfit_tb hc
       simp only [hst, hres, clientState_packLeafSpilloverGenProg, clientState_writeLeafSlotGenProg]
       set rU := (((Minimap.headerEquiv _ _ _).symm enc.header).1.val.orderIsoOfFin _).symm
         ⟨⟨entry.key, hu_lt⟩, hu_act⟩
       first
       | exact hslot_fit
       | exact hslot_pre
       | exact (minimap_leaf_setup hctx hu_lt hfit_tb).1
       | (have hpo := minimap_powK_off_lt hctx.tables_rep.hdrBits_pos rU.isLt.le hctx.tables_bd
          first
          | exact hpo.trans hfit_tb
          | exact ⟨totalBits, rfl, Nat.lt_of_lt_of_le (by decide) hctx.w_ge,
              hctx.tables_rep.hdrBits_le_w, hpo, hctx.frontier_le⟩)
       | (have hsp := (framedTriple_iff_realization.mp (packLeafSpillover_framedTriple (s := s)
            hctx.spill_w hctx.w_ge rfl hctx.valBound_lt hctx.memBits_eq hctx.quot_le hq_lt hv_lt
            hctx.spillUniv_le).2).2.2.2.2.1
          obtain ⟨hle, _, hlt⟩ := minimap_hdr_update_spec hctx.tables_rep enc.header rU
            (Spillover.encode _ ⟨_, Nat.mul_comm entry.quot _ ▸
              Nat.mul_add_lt_mul_of_lt_of_lt hq_lt hv_lt⟩).1
          have h2w := Nat.pow_le_pow_right two_pos hctx.tables_rep.hdrBits_le_w
          rw [hctx.tables_rep.powK_eq rU.val rU.isLt.le, hctx.tables_rep.spillRadix_eq]
          try rw [hsp]
          first
          | exact hle
          | exact hle.trans_lt (enc.header.isLt.trans_le (hctx.tables_rep.hdrUniv_le_pow.trans h2w))
          | exact hlt.trans_le h2w
          | exact (Nat.le_add_left _ _).trans_lt (hlt.trans_le h2w)))

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafMinimap

end
