/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.MinimapBuildSubidx
import CslibFrontier.Computability.WordRAM.Realization.ForRangeFold
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Computability.WordRAM.Realization.Wire
import CslibFrontier.DataStructure.Dictionary.WordRAM.BitPackedArrayProg
import CslibFrontier.Tactic.StrideOmega.Facts

/-!
# Bulk Leaf `Minimap` Builder on the Word RAM

Intermediate Word-RAM realization step toward `#5349` ([LiLiangYuZhou2024, Sections 3.4 (Lemma 3.7),
5.2, and 5.5 (Algorithm 4, line 9)], [arXiv:2310.20536v1](https://arxiv.org/abs/2310.20536v1)):
implements and verifies the bulk leaf `Minimap` encoder (`minimapBuildLeafGenProg`) atop
`MinimapBuildSubidx`, `LeafSpillover`, `LeafMinimap`, and the repository's original `Realizes` /
`Memory.FramedTriple` infrastructure. Given a sorted-and-ranked leaf state from
`minimapBuildSubidxProg`, a `(quot, val)` payload array, and precomputed `powK`, `subTab`, and
`chooseTab` tables, `minimapBuildLeafGenProg` packs each active element's `(quot, val)` spillover
slot into `env.loc.slotsBitOff`, accumulates the base-`K` spillover index vector, and writes the
combined leaf header to `env.loc.hdrBitOff`, establishing `LeafMinimapRep` for `Minimap.encode`
while leaving the outer dynamic dictionary open under `#5349`.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafMinimapBuildEnv`: 34-word
  runtime descriptor pairing `LeafBuildEnv`, `(quot, val)` payload offsets/widths,
  `LeafSpillParams`, and `LeafLoc`, with `WordEncoding`.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafMinimapBuildEnv.qvLayout`,
  `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafMinimapBuildEnv.slotsEndBit`,
  `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafMinimapBuildEnv.writeReg`:
  payload table layout view, leaf slot upper bit bound, and combined write region.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafMinimapBuildLayout`,
  `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafMinimapBuildEnv.Valid`:
  parameter, bit-width, layout-disjointness, and input-representation validity predicates.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.leafBuildDict`: abstract
  `Dictionary.State` corresponding to `S` and `f`.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.minimapBuildLeafCost`,
  `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.minimapBuildLeafGenProg`,
  `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.MinimapBuildLeafPre`: worst-case
  cost bound, parameter-free Word-RAM bulk leaf encoder, and realization safety domain.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.minimapBuildLeafProg_ft`:
  `Memory.FramedTriple` specification certifying `Memory.WellFormed`, `s₁.frontier = s₀.frontier`,
  `MinimapTablesRep` preservation, `LeafMinimapRep` for `Minimap.encode`, and disjoint bitstream
  preservation.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.realizes_minimapBuildLeaf`:
  uniform parameter-free `Realizes .exact` (`work = 0`) certificate.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.WordRAM
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafSpillover
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafMinimap
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafMinimapReplace
open Cslib.Tactic

/-! ## Environment, Layout, Validity, and Dictionary Helpers -/

/-- Extended runtime descriptor for bulk leaf `Minimap` construction (`minimapBuildLeafGenProg`),
pairing `LeafBuildEnv` (`24` words), `(quot, val)` payload offset and widths (`3` words),
`LeafSpillParams` (`5` words), and target `LeafLoc` (`2` words). -/
structure LeafMinimapBuildEnv where
  /-- Phase 1 sort-and-rank environment (`24` words). -/
  sub : LeafBuildEnv
  /-- Bit offset of the `(quot, val)` payload scratch array in `sub.mm.streamBase`. -/
  qvBitOff : ℕ
  /-- Bit width of each `quot` entry (`≤ w`). -/
  qBits : ℕ
  /-- Bit width of each `val` entry (`≤ w`). -/
  vBits : ℕ
  /-- Leaf spillover packing parameters (`5` words). -/
  sp : LeafSpillParams
  /-- Bitstream destination offsets (`hdrBitOff`, `slotsBitOff`) for the built leaf (`2` words). -/
  loc : LeafLoc
  deriving DecidableEq

/-- Faithful 34-word encoding of `LeafMinimapBuildEnv`. -/
word_enc_structure encLeafMinimapBuildEnv : LeafMinimapBuildEnv where
  sub : encLeafBuildEnv,
  qvBitOff : wordWords,
  qBits : wordWords,
  vBits : wordWords,
  sp : encLeafSpillParams,
  loc : encLeafLoc

instance : WordEncoding LeafMinimapBuildEnv := ⟨34, encLeafMinimapBuildEnv⟩

namespace LeafMinimapBuildEnv

/-- Spec-only `LeafQvLayout` view combining the runtime payload offsets/widths with `qvLen`. -/
@[expose] def qvLayout (env : LeafMinimapBuildEnv) (qvLen : ℕ) : LeafQvLayout :=
  ⟨env.qvBitOff, qvLen, env.qBits, env.vBits⟩

/-- End bit offset of the `nLeaf` leaf spillover slots. -/
@[expose] def slotsEndBit (env : LeafMinimapBuildEnv) : ℕ :=
  env.loc.slotsBitOff + env.sub.mm.nLeaf * env.sp.memBits

/-- Combined word write region modified by `minimapBuildLeafGenProg`. -/
@[expose, region_simps] def writeReg (env : LeafMinimapBuildEnv) (totalBits : ℕ) : Set ℕ :=
  env.sub.re.workReg ∪ env.sub.streamReg totalBits

end LeafMinimapBuildEnv

/-- Spillover, payload-width, target-slice, and disjointness bundle for `LeafMinimapBuildEnv`. -/
structure LeafMinimapBuildLayout (env : LeafMinimapBuildEnv) (w totalBits Q V qvLen : ℕ) :
    Prop where
  /-- Spillover parameter word width equals `w`. -/
  sp_w : env.sp.w = w
  /-- Machine word width `w ≥ 11` for two-word spillover arithmetic. -/
  w_ge : 11 ≤ w
  /-- Spillover value bound equals `V`. -/
  sp_valBound : env.sp.valBound = V
  /-- Spillover memory bit width equals `Spillover.memBits (Q * V) nLeaf`. -/
  sp_memBits : env.sp.memBits = Spillover.memBits (Q * V) env.sub.mm.nLeaf
  /-- Value bound `V` fits strictly in `w` bits. -/
  V_lt : V < 2 ^ w
  /-- Quotient bound `Q` fits within `2 ^ w`. -/
  Q_le : Q ≤ 2 ^ w
  /-- Quotient payload field width fits in `w` bits. -/
  qBits_le : env.qBits ≤ w
  /-- Value payload field width fits in `w` bits. -/
  vBits_le : env.vBits ≤ w
  /-- `(quot, val)` payload scratch array lies within `[0, totalBits)`. -/
  qv_bd : (env.qvLayout qvLen).endBit ≤ totalBits
  /-- Target leaf header lies within `[0, totalBits)`. -/
  hdr_bd : env.loc.hdrBitOff + env.sub.mm.hdrBits ≤ totalBits
  /-- Target leaf spillover slots lie within `[0, totalBits)`. -/
  slots_bd : env.slotsEndBit ≤ totalBits
  /-- Target leaf slots are disjoint from `powK` and `subTab`. -/
  slots_tables_disj : env.slotsEndBit ≤ env.sub.mm.mmTabBitOff ∨
    mmLookupEndOff env.sub.mm ≤ env.loc.slotsBitOff
  /-- Target leaf slots are disjoint from the `(quot, val)` payload scratch array. -/
  slots_qv_disj : env.slotsEndBit ≤ env.qvBitOff ∨
    (env.qvLayout qvLen).endBit ≤ env.loc.slotsBitOff
  /-- Target leaf header is disjoint from `powK` and `subTab`. -/
  hdr_tables_disj : env.loc.hdrBitOff + env.sub.mm.hdrBits ≤ env.sub.mm.mmTabBitOff ∨
    mmLookupEndOff env.sub.mm ≤ env.loc.hdrBitOff
  /-- Target leaf header is disjoint from the target leaf slots. -/
  hdr_slots_disj : env.loc.hdrBitOff + env.sub.mm.hdrBits ≤ env.loc.slotsBitOff ∨
    env.slotsEndBit ≤ env.loc.hdrBitOff

/-- Spillover memory bit width fits strictly in `2 * w` under `LeafMinimapBuildLayout`. -/
theorem LeafMinimapBuildLayout.memBits_lt {env : LeafMinimapBuildEnv}
    {w totalBits Q V qvLen : ℕ} (h : LeafMinimapBuildLayout env w totalBits Q V qvLen) :
    env.sp.memBits < 2 * w :=
  h.sp_memBits ▸ memBits_lt_of_lt_two_pow
    (Nat.mul_pos two_pos (lt_of_lt_of_le (by decide : 0 < 11) h.w_ge))
    ((two_mul w ▸ Nat.pow_add 2 w w).symm ▸ (Nat.mul_le_mul_right V h.Q_le).trans_lt
      (Nat.mul_lt_mul_of_pos_left h.V_lt (Nat.two_pow_pos w)))

/-- Full validity bundle for `minimapBuildLeafGenProg` combining `LeafMinimapBuildLayout`,
Phase 1 validity `env.sub.Valid`, and the `(quot, val)` payload input invariant. -/
structure LeafMinimapBuildEnv.Valid (env : LeafMinimapBuildEnv) (w totalBits Q V qvLen : ℕ)
    (l : MinimapReplaceLayout) (scheme : DynamicMatching.Scheme env.sub.mm.uLeaf env.sub.mm.nLeaf)
    (S : Finset (Fin env.sub.mm.uLeaf)) (hS : S.card = env.sub.mm.nLeaf)
    (f : Fin env.sub.mm.uLeaf → Fin Q × Fin V) (s : Memory.State) : Prop extends
    toLayout : LeafMinimapBuildLayout env w totalBits Q V qvLen where
  /-- Phase 1 sort-and-rank validity on `env.sub`. -/
  sub_valid : env.sub.Valid w totalBits (Q * V) l scheme S hS s
  /-- Each input pair's payload index points to `(f k).1` and `(f k).2` in the payload array. -/
  qv_in : ∀ p ∈ extractPairs env.sub.re.keysBase env.sub.re.valsBase env.sub.re.keyBits
      env.sub.re.valBits w env.sub.re.len s.mem,
    ∃ (hp : p.1 < env.sub.mm.uLeaf), p.2 < qvLen ∧
      readBitsAt env.sub.mm.streamBase (env.qvBitOff + p.2 * (env.qBits + env.vBits))
        env.qBits env.sub.mm.w s.mem = (f ⟨p.1, hp⟩).1.val ∧
      readBitsAt env.sub.mm.streamBase
        (env.qvBitOff + p.2 * (env.qBits + env.vBits) + env.qBits)
        env.vBits env.sub.mm.w s.mem = (f ⟨p.1, hp⟩).2.val

/-- Abstract `Dictionary.State` encoded into the leaf from active set `S` and payload map `f`. -/
@[expose] def leafBuildDict {U' Q V : ℕ} (S : Finset (Fin U'))
    (f : Fin U' → Fin Q × Fin V) : Dictionary.State U' :=
  fun k => if k ∈ S then some ((f k).1.val * V + (f k).2.val) else none

/-- Values of `leafBuildDict S f` lie strictly below `Q * V`. -/
theorem leafBuildDict_valuesBounded {U' Q V : ℕ} (S : Finset (Fin U'))
    (f : Fin U' → Fin Q × Fin V) : Dictionary.ValuesBounded (Q * V) (leafBuildDict S f) := by
  intro k val hkv
  dsimp only [leafBuildDict] at hkv
  split_ifs at hkv
  exact Option.some.inj hkv ▸
    Nat.mul_comm (f k).1.val V ▸ Nat.mul_add_lt_mul_of_lt_of_lt (f k).1.isLt (f k).2.isLt

/-- Domain cardinality of `leafBuildDict S f` equals `S.card`. -/
theorem leafBuildDict_dom_card {U' Q V n' : ℕ} (S : Finset (Fin U')) (hS : S.card = n')
    (f : Fin U' → Fin Q × Fin V) : (Dictionary.dom (leafBuildDict S f)).card = n' :=
  (congrArg Finset.card (Finset.ext fun k => by
    simp only [Dictionary.mem_dom_iff_isSome, leafBuildDict]
    split_ifs with hk <;> simp [hk])).trans hS

private def leafQvFin {Q V : ℕ} (p : Fin Q × Fin V) : Fin (Q * V) :=
  ⟨p.1.val * V + p.2.val,
    Nat.mul_comm p.1.val V ▸ Nat.mul_add_lt_mul_of_lt_of_lt p.1.isLt p.2.isLt⟩

private theorem slot_end_le (env : LeafMinimapBuildEnv) {b : ℕ} (hb : b < env.sub.mm.nLeaf) :
    env.loc.slotsBitOff + b * env.sp.memBits + env.sp.memBits ≤ env.slotsEndBit := by
  rw [LeafMinimapBuildEnv.slotsEndBit, Nat.add_assoc]
  exact Nat.add_le_add_left (StrideOmega.mul_add_le_of_lt (s := env.sp.memBits) hb) _

private theorem qv_entry_end_le (env : LeafMinimapBuildEnv) {qvLen idx : ℕ} (h : idx < qvLen) :
    env.qvBitOff + idx * (env.qBits + env.vBits) + env.qBits + env.vBits ≤
      (env.qvLayout qvLen).endBit := by
  simpa only [LeafMinimapBuildEnv.qvLayout, LeafQvLayout.endBit, Nat.add_assoc] using
    Nat.add_le_add_left (StrideOmega.mul_add_le_of_lt (s := env.qBits + env.vBits) h) env.qvBitOff

private theorem spillUniv_le_pow_w_of_rep {e : MinimapEnv} {X w : ℕ}
    {scheme : DynamicMatching.Scheme e.uLeaf e.nLeaf} {mem : ℕ → ℕ}
    (hew : e.w = w) (htab : MinimapTablesRep e X scheme mem) :
    Spillover.spillUniv X e.nLeaf ≤ 2 ^ w :=
  ((Nat.le_self_pow (Nat.one_le_iff_ne_zero.mp htab.nLeaf_pos) _).trans
    (Nat.le_mul_of_pos_left _ (Nat.choose_pos htab.nLeaf_le_uLeaf))).trans
    (htab.hdrUniv_le_pow.trans (Nat.pow_le_pow_right two_pos (hew ▸ htab.hdrBits_le_w)))

private theorem subTab_entry_lt_totalBits {e : MinimapEnv} {totalBits subIdx a : ℕ}
    (hso : e.subTabOff = mmSubTabOff e) (hseb1 : 1 ≤ e.subEntryBits)
    (htab_bd : mmLookupEndOff e ≤ totalBits)
    (hsub : subIdx < e.uLeaf.choose e.nLeaf) (ha : a < e.uLeaf) :
    e.subTabOff + (subIdx * e.uLeaf + a) * e.subEntryBits < totalBits := by
  wram_omega [StrideOmega.mul_add_le_of_lt (s := e.subEntryBits)
    (Nat.mul_comm subIdx e.uLeaf ▸ Nat.mul_add_lt_mul_of_lt_of_lt hsub ha)]

/-! ## Word-RAM Subprograms and Verification -/

private def leafPayloadIdxProg : RadixSortEnv × ℕ → Memory.Prog ℕ
  | (re, r) =>
    if re.valBits = 0 then pure 0
    else readPackedGenProg (((re.valsBase, 0), (re.valBits, re.w)), r)

private def LeafPayloadIdxPre (w : ℕ) : RadixSortEnv × ℕ → Memory.State → Prop
  | (re, r), s => RadixSortValid w re s ∧ r < re.len

private theorem realizes_leafPayloadIdx :
    Realizes .exact leafPayloadIdxProg WordEncoding.encode WordEncoding.encode
      LeafPayloadIdxPre (fun _ _ => 0) := by
  realize [realizes_readPackedGen]
  rcases d with ⟨re, r⟩
  dsimp only at *
  exact ⟨re.len, h.1.w_eq.symm, Nat.zero_lt_of_lt h.1.radBits_lt, h.1.valBits_le, h.2,
    by simpa only [Nat.add_zero] using hmem.frontier_fits.of_le (h.1.bounds.2.2.1 (by omega))⟩

private theorem leafPayloadIdx_ft {w : ℕ} {re : RadixSortEnv} {r : ℕ} {s : Memory.State}
    (hrad : RadixSortValid w re s) (hr : r < re.len) :
    Memory.FramedTriple w s (leafPayloadIdxProg (re, r)) 2 ∅ fun idx t =>
      idx = readPacked re.valsBase re.valBits w s.mem r ∧ t = s := by
  dsimp only [leafPayloadIdxProg]
  split_ifs with hv0
  · exact (Memory.FramedTriple.pure ⟨hv0 ▸ (readPacked_zero_bits ..).symm, rfl⟩).mono
      (Nat.zero_le _) fun _ _ h => h
  · rw [hrad.w_eq]
    exact framedTriple_readPacked0 (Nat.zero_lt_of_lt hrad.radBits_lt) hr
      (hrad.bounds.2.2.1 (Nat.pos_of_ne_zero hv0))

private theorem clientState_leafPayloadIdx (re : RadixSortEnv) (r : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s (leafPayloadIdxProg (re, r)) = s := by
  dsimp only [leafPayloadIdxProg, readPackedGenProg]
  split_ifs <;> rfl

private theorem clientResult_leafPayloadIdx {w : ℕ} {re : RadixSortEnv} {r : ℕ}
    {s : Memory.State} (hrw : re.w = w) :
    (Memory.spec 0).clientResult s (leafPayloadIdxProg (re, r)) =
      readPacked re.valsBase re.valBits w s.mem r := by
  dsimp only [leafPayloadIdxProg, readPackedGenProg]
  split_ifs with hv0
  · rw [hv0, StateTransitionSpec.clientResult_pure, readPacked_zero_bits]
  · rw [hrw, clientResult_readPackedProg, Nat.add_zero]

private def readOptBitsGenProg (a : BitAccess) : Memory.Prog ℕ :=
  if a.width = 0 then pure 0 else readBitsAtGenProg a

private def ReadOptBitsPre (w : ℕ) (a : BitAccess) (s : Memory.State) : Prop :=
  ∃ totalBits, a.wordBits = w ∧ 0 < w ∧ a.width ≤ w ∧ a.bitPos + a.width ≤ totalBits ∧
    a.base + packedWords totalBits 1 w ≤ s.frontier

private theorem clientState_readOptBitsGenProg (a : BitAccess) (s : Memory.State) :
    (Memory.spec 0).clientState s (readOptBitsGenProg a) = s := by
  dsimp only [readOptBitsGenProg]
  split_ifs
  · rfl
  · exact clientState_readBitsAtGenProg a s

private theorem realizes_readOptBitsGen :
    Realizes .exact readOptBitsGenProg WordEncoding.encode WordEncoding.encode
      ReadOptBitsPre (fun _ _ => 0) := by
  realize [realizes_readBitsAtGen]
  obtain ⟨totalBits, hw_eq, hw, hkw, hbd, hfr⟩ := h
  exact ⟨totalBits, hw_eq, hw, hkw, by omega, hfr⟩

private theorem readOptBits_ft {w totalBits base off width ew : ℕ} {s : Memory.State}
    (hew : ew = w) (hw : 0 < w) (hbd : off + width ≤ totalBits)
    (hfr : base + packedWords totalBits 1 w ≤ s.frontier) :
    Memory.FramedTriple w s (readOptBitsGenProg ⟨base, off, width, ew⟩) 2 ∅ fun v t =>
      v = readBitsAt base off width ew s.mem ∧ t = s := by
  subst hew
  dsimp only [readOptBitsGenProg]
  split_ifs with h0
  · exact (Memory.FramedTriple.pure ⟨(Nat.lt_one_iff.mp (h0 ▸ pow_zero 2 ▸
      readBitsAt_lt base off 0 ew s.mem)).symm, rfl⟩).mono (Nat.zero_le _) fun _ _ h => h
  · exact readBitsAtGenProg_framedTriple rfl hw
      (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.pos_of_ne_zero h0) off) hbd) hfr

private def leafReadPayloadGenProg :
    (LeafMinimapBuildEnv × ℕ) × ℕ → Memory.Prog (ℕ × (ℕ × ℕ))
  | ((env, subIdx), r) => do
    let e := env.sub.mm
    let re := env.sub.re
    let a_r ← readPackedGenProg (((re.keysBase, 0), (re.keyBits, re.w)), r)
    let idx_r ← leafPayloadIdxProg (re, r)
    let qvOff := env.qvBitOff + idx_r * (env.qBits + env.vBits)
    let q_r ← readOptBitsGenProg ⟨e.streamBase, qvOff, env.qBits, e.w⟩
    let v_r ← readOptBitsGenProg ⟨e.streamBase, qvOff + env.qBits, env.vBits, e.w⟩
    let sOff := e.subTabOff + (subIdx * e.uLeaf + a_r) * e.subEntryBits
    let entry ← readBitsAtGenProg ⟨e.streamBase, sOff, e.subEntryBits, e.w⟩
    if entry = 0 then pure (0, (q_r, v_r))
    else pure ((entry - 1) / e.nLeaf, (q_r, v_r))

private def LeafReadPayloadPre (w : ℕ) :
    (LeafMinimapBuildEnv × ℕ) × ℕ → Memory.State → Prop
  | ((env, subIdx), r), s =>
    let e := env.sub.mm
    let re := env.sub.re
    ∃ totalBits qvLen,
      RadixSortValid w re s ∧
      e.w = w ∧ re.len = e.nLeaf ∧
      1 ≤ e.nLeaf ∧ e.nLeaf ≤ e.uLeaf ∧ 1 ≤ e.subEntryBits ∧ e.subEntryBits ≤ w ∧
      env.qBits ≤ w ∧ env.vBits ≤ w ∧
      e.subTabOff = mmSubTabOff e ∧
      mmLookupEndOff e ≤ totalBits ∧
      (env.qvLayout qvLen).endBit ≤ totalBits ∧
      Fits w totalBits ∧
      e.streamBase + packedWords totalBits 1 w ≤ s.frontier ∧
      r < e.nLeaf ∧ readPacked re.keysBase re.keyBits w s.mem r < e.uLeaf ∧
      subIdx < e.uLeaf.choose e.nLeaf ∧
      readPacked re.valsBase re.valBits w s.mem r < qvLen

private theorem realizes_leafReadPayload :
    Realizes .exact leafReadPayloadGenProg WordEncoding.encode WordEncoding.encode
      LeafReadPayloadPre (fun _ _ => 0) := by
  realize [realizes_readPackedGen, realizes_leafPayloadIdx, realizes_readOptBitsGen,
    realizes_readBitsAtGen]
  all_goals
    rcases d with ⟨⟨env, subIdx⟩, r⟩
    obtain ⟨totalBits, qvLen, hrad, hew, hnl_eq, hn1, _, hseb1, hsebw, hqbw, hvbw, hso_eq,
      htab_bd, hqv_bd, hfit_tb, hfr_st, hr_lt, hkey_lt, hsub_lt, hidx_lt⟩ := h
    have hw : 0 < w := Nat.zero_lt_of_lt hrad.radBits_lt
    dsimp only [ReadOptBitsPre, BitAccessPre, LeafPayloadIdxPre, Fits] at *
  all_goals first
    | exact ⟨env.sub.re.len, hrad.w_eq.symm, hw, hrad.keyBits_le, hnl_eq.symm ▸ hr_lt,
        by simpa only [Nat.add_zero, Fits] using hmem.frontier_fits.of_le hrad.bounds.1⟩
    | omega
    | (try simp only [readPackedGenProg, hrad.w_eq, clientState_readPackedProg,
         clientResult_readPackedProg, Nat.add_zero, clientState_leafPayloadIdx,
         clientResult_leafPayloadIdx hrad.w_eq, clientState_readOptBitsGenProg]
       have := Nat.lt_two_pow_self (n := w)
       first
       | exact ⟨hrad, hnl_eq.symm ▸ hr_lt⟩
       | (have := (qv_entry_end_le env hidx_lt).trans hqv_bd
          have := (readPacked_lt env.sub.re.valsBase env.sub.re.valBits w s.mem r).trans_le
            (Nat.pow_le_pow_right two_pos hrad.valBits_le)
          first
          | exact ⟨totalBits, hew, hw, hqbw, by omega, hfr_st⟩
          | exact ⟨totalBits, hew, hw, hvbw, by omega, hfr_st⟩
          | omega)
       | (have hsOff := subTab_entry_lt_totalBits hso_eq hseb1 htab_bd hsub_lt hkey_lt
          have := Nat.le_mul_of_pos_right (subIdx * env.sub.mm.uLeaf +
            readPacked env.sub.re.keysBase env.sub.re.keyBits w s.mem r) hseb1
          first
          | exact ⟨totalBits, hew, hw, hsebw, hsOff, hfr_st⟩
          | omega))

private theorem leafReadPayload_ft {w totalBits Q V qvLen : ℕ} {env : LeafMinimapBuildEnv}
    {l : MinimapReplaceLayout}
    {scheme : DynamicMatching.Scheme env.sub.mm.uLeaf env.sub.mm.nLeaf}
    {S : Finset (Fin env.sub.mm.uLeaf)} {hS : S.card = env.sub.mm.nLeaf}
    {f : Fin env.sub.mm.uLeaf → Fin Q × Fin V} {s : Memory.State}
    (hlay : LeafMinimapBuildLayout env w totalBits Q V qvLen)
    (hsub_lay : LeafBuildLayout env.sub w totalBits l s.frontier)
    (hrad : RadixSortValid w env.sub.re s)
    (htab : MinimapTablesRep env.sub.mm (Q * V) scheme s.mem)
    (hsorted : ∀ r : Fin env.sub.mm.nLeaf,
      readPacked env.sub.re.keysBase env.sub.re.keyBits w s.mem r.val =
        (S.orderEmbOfFin hS r).val)
    (hqv : LeafQvMatch env.sub (env.qvLayout qvLen) w Q V S hS f s.mem)
    {r : ℕ} (hr : r < env.sub.mm.nLeaf) :
    let subIdx := (Cslib.BitString.subsetEquiv env.sub.mm.uLeaf env.sub.mm.nLeaf ⟨S, hS⟩).val
    let aFin := S.orderEmbOfFin hS ⟨r, hr⟩
    let b_r := DynamicMatching.matching scheme S hS.le ⟨aFin, S.orderEmbOfFin_mem hS ⟨r, hr⟩⟩
    LeafReadPayloadPre w ((env, subIdx), r) s ∧
    Memory.FramedTriple w s (leafReadPayloadGenProg ((env, subIdx), r)) 10 ∅ fun res t =>
      t = s ∧ res = (b_r.val, ((f aFin).1.val, (f aFin).2.val)) := by
  intro subIdx aFin b_r
  have hw := Nat.zero_lt_of_lt hrad.radBits_lt
  obtain ⟨hidx_lt, hq_eq, hv_eq⟩ := hqv r hr
  have ha_eq := hsorted ⟨r, hr⟩
  have hqv_end := (qv_entry_end_le env hidx_lt).trans hlay.qv_bd
  have hst_eq := htab.subTab_eq ⟨subIdx, (Cslib.BitString.subsetEquiv _ _ ⟨S, hS⟩).isLt⟩ aFin
  dsimp only at hst_eq
  rw [Equiv.symm_apply_apply, dite_eq_left (S.orderEmbOfFin_mem hS ⟨r, hr⟩)] at hst_eq
  have hseb1 : 1 ≤ env.sub.mm.subEntryBits := Nat.pos_of_ne_zero fun h0 => by
    have hlt := hst_eq.symm.trans_lt (readBitsAt_lt _ _ _ _ _)
    rw [h0] at hlt
    omega
  have hsOff_lt := subTab_entry_lt_totalBits htab.subTabOff_eq hseb1 hsub_lay.tables_bd
    (Cslib.BitString.subsetEquiv _ _ ⟨S, hS⟩).isLt aFin.isLt
  refine ⟨⟨totalBits, qvLen, hrad, hsub_lay.mm_w, hsub_lay.nLeaf_eq, htab.nLeaf_pos,
      htab.nLeaf_le_uLeaf, hseb1, hsub_lay.mm_w ▸ htab.subEntryBits_le_w, hlay.qBits_le,
      hlay.vBits_le, htab.subTabOff_eq, hsub_lay.tables_bd, hlay.qv_bd, hsub_lay.totalBits_fits,
      hsub_lay.frontier_le, hr, ha_eq.symm ▸ aFin.isLt, (Cslib.BitString.subsetEquiv _ _ _).isLt,
      hidx_lt⟩, ?_⟩
  dsimp only [leafReadPayloadGenProg]
  rw [hrad.w_eq, hsub_lay.mm_w, show (10 : ℕ) = 2 + (2 + (2 + (2 + (2 + 0)))) from rfl]
  refine (framedTriple_readPacked0 hw (hsub_lay.nLeaf_eq.symm ▸ hr) hrad.bounds.1).call_eq
      subset_rfl <| (leafPayloadIdx_ft hrad (hsub_lay.nLeaf_eq.symm ▸ hr)).call_eq subset_rfl <|
    (readOptBits_ft rfl hw ((Nat.le_add_right _ _).trans hqv_end) hsub_lay.frontier_le).call_eq
      subset_rfl <| (readOptBits_ft rfl hw hqv_end hsub_lay.frontier_le).call_eq subset_rfl <|
    readBitsAtGenProg_framedTriple_bind (c₂ := 0) hw _ _ _ (ha_eq.symm ▸ hsOff_lt)
      hsub_lay.frontier_le ?_
  rw [hsub_lay.mm_w] at hst_eq hq_eq hv_eq
  have hrank : ((S.orderIsoOfFin hS).symm ⟨aFin, S.orderEmbOfFin_mem hS ⟨r, hr⟩⟩).val = r :=
    congrArg Fin.val ((S.orderIsoOfFin hS).symm_apply_apply ⟨r, hr⟩)
  rw [ha_eq, hst_eq, hrank,
    ite_eq_right (Nat.add_pos_left (Nat.add_pos_left Nat.one_pos _) _).ne']
  exact .pure ⟨rfl, Prod.ext (by
    rw [Nat.add_assoc 1, Nat.add_sub_cancel_left, Nat.add_mul_div_left _ _ htab.nLeaf_pos,
      Nat.div_eq_of_lt hr, zero_add]) (Prod.ext hq_eq hv_eq)⟩

private def leafPackAndWriteSlotProg :
    (LeafMinimapBuildEnv × (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ) → Memory.Prog ℕ
  | ((env, (b_r, r)), ((q_r, v_r), spillAcc)) => do
    let e := env.sub.mm
    let sw ← packLeafSpilloverGenProg (env.sp, (q_r, v_r))
    let kPowR ← readBitsAtGenProg ⟨e.streamBase, e.mmTabBitOff + r * e.hdrBits, e.hdrBits, e.w⟩
    let slotOff := env.loc.slotsBitOff + b_r * env.sp.memBits
    writeLeafSlotGenProg (⟨e.streamBase, slotOff, env.sp.memBits, e.w⟩, (sw.mLo, sw.mHi))
    pure (spillAcc + sw.spill * kPowR)

private def LeafPackAndWriteSlotPre (w : ℕ) :
    (LeafMinimapBuildEnv × (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ) → Memory.State → Prop
  | ((env, (b_r, r)), ((q_r, v_r), spillAcc)), s =>
    let e := env.sub.mm
    ∃ totalBits,
      e.w = w ∧ env.sp.w = w ∧ 11 ≤ w ∧
      env.sp.memBits < 2 * w ∧ 1 ≤ e.hdrBits ∧ e.hdrBits ≤ w ∧
      PackLeafSpilloverPre w (env.sp, (q_r, v_r)) s ∧
      r < e.nLeaf ∧ b_r < e.nLeaf ∧
      mmLookupEndOff e ≤ totalBits ∧
      env.slotsEndBit ≤ totalBits ∧
      spillAcc + ((Memory.spec 0).clientResult s
          (packLeafSpilloverGenProg (env.sp, (q_r, v_r)))).spill *
        readBitsAt e.streamBase (e.mmTabBitOff + r * e.hdrBits) e.hdrBits e.w s.mem < 2 ^ w ∧
      Fits w totalBits ∧
      e.streamBase + packedWords totalBits 1 w ≤ s.frontier

private theorem realizes_leafPackAndWriteSlot :
    Realizes .exact leafPackAndWriteSlotProg WordEncoding.encode WordEncoding.encode
      LeafPackAndWriteSlotPre (fun _ _ => 0) := by
  realize [realizes_packLeafSpilloverGen, realizes_readBitsAtGen, realizes_writeLeafSlotGen]
  all_goals
    rcases d with ⟨⟨env, b_r, r⟩, ⟨q_r, v_r⟩, spillAcc⟩
    obtain ⟨totalBits, hew, _, hw11, hmSp_lt, hhb1, hhbw, hpck, hr_lt, hb_lt, htab_bd, hsl_bd,
      hacc_lt, hfit_tb, hfr⟩ := h
    dsimp only [BitAccessPre, LeafSlotPre, Fits] at *
  all_goals first
    | exact hpck
    | omega
    | exact ⟨totalBits, hew, by omega, hhbw, minimap_powK_off_lt hhb1 hr_lt.le htab_bd,
        clientState_packLeafSpilloverGenProg _ _ ▸ hfr⟩
    | (have := minimap_powK_off_lt hhb1 hr_lt.le htab_bd
       omega)
    | (have := (slot_end_le env hb_lt).trans hsl_bd
       first
       | omega
       | exact ⟨totalBits, hew, by omega, hmSp_lt.le, this, fun _ => by omega,
           by rw [clientState_readBitsAtGenProg, clientState_packLeafSpilloverGenProg]
              exact hfr⟩)
    | (rw [clientState_packLeafSpilloverGenProg, clientResult_readBitsAtGenProg] at *
       omega)

private theorem leafPackAndWriteSlot_ft {w totalBits Q V qvLen : ℕ} {env : LeafMinimapBuildEnv}
    {scheme : DynamicMatching.Scheme env.sub.mm.uLeaf env.sub.mm.nLeaf}
    {s : Memory.State} {b_r r q_r v_r spillAcc : ℕ}
    (hlay : LeafMinimapBuildLayout env w totalBits Q V qvLen)
    (hwf : Memory.WellFormed w s) (htab : MinimapTablesRep env.sub.mm (Q * V) scheme s.mem)
    (hew : env.sub.mm.w = w) (htab_bd : mmLookupEndOff env.sub.mm ≤ totalBits)
    (hfit_tb : Fits w totalBits)
    (hfr : env.sub.mm.streamBase + packedWords totalBits 1 w ≤ s.frontier)
    (hr : r < env.sub.mm.nLeaf) (hb : b_r < env.sub.mm.nLeaf) (hq : q_r < Q) (hv : v_r < V)
    (hacc_lt : spillAcc +
      (Spillover.encode env.sub.mm.nLeaf (leafQvFin (⟨q_r, hq⟩, ⟨v_r, hv⟩))).1.val *
      (Spillover.spillUniv (Q * V) env.sub.mm.nLeaf) ^ r < 2 ^ w) :
    let enc := Spillover.encode env.sub.mm.nLeaf (leafQvFin (⟨q_r, hq⟩, ⟨v_r, hv⟩))
    LeafPackAndWriteSlotPre w ((env, (b_r, r)), ((q_r, v_r), spillAcc)) s ∧
    Memory.FramedTriple w s (leafPackAndWriteSlotProg ((env, (b_r, r)), ((q_r, v_r), spillAcc)))
      10 (env.sub.streamReg totalBits) fun acc' t =>
      acc' = spillAcc + enc.1.val * (Spillover.spillUniv (Q * V) env.sub.mm.nLeaf) ^ r ∧
      t.frontier = s.frontier ∧ Memory.WellFormed w t ∧
      (∀ off width,
        (off + width ≤ env.loc.slotsBitOff + b_r * env.sp.memBits ∨
          env.loc.slotsBitOff + b_r * env.sp.memBits + env.sp.memBits ≤ off) →
        readBitsAt env.sub.mm.streamBase off width w t.mem =
          readBitsAt env.sub.mm.streamBase off width w s.mem) ∧
      (∀ b : Fin env.sub.mm.nLeaf, b.val ≠ b_r →
        readLeafSlotVal env.sub.mm.streamBase
          (env.loc.slotsBitOff + b.val * env.sp.memBits) env.sp.memBits w t.mem =
        readLeafSlotVal env.sub.mm.streamBase
          (env.loc.slotsBitOff + b.val * env.sp.memBits) env.sp.memBits w s.mem) ∧
      readLeafSlotVal env.sub.mm.streamBase
        (env.loc.slotsBitOff + b_r * env.sp.memBits) env.sp.memBits w t.mem = enc.2.val := by
  intro enc
  have hw : 0 < w := lt_of_lt_of_le (by decide) hlay.w_ge
  obtain ⟨hpck_pre, hpck_ft⟩ := packLeafSpillover_framedTriple (s := s) hlay.sp_w hlay.w_ge
    hlay.sp_valBound hlay.V_lt hlay.sp_memBits hlay.Q_le hq hv (spillUniv_le_pow_w_of_rep hew htab)
  have hk_res := clientResult_width w (packLeafSpilloverGenProg (env.sp, (q_r, v_r))) s ▸
    hpck_ft.post.2.1
  have hkPowR := (htab.powK_eq r hr.le).trans (congrArg (· ^ r) htab.spillRadix_eq)
  refine ⟨⟨totalBits, hew, hlay.sp_w, hlay.w_ge, hlay.memBits_lt, htab.hdrBits_pos,
      hew ▸ htab.hdrBits_le_w, hpck_pre, hr, hb, htab_bd, hlay.slots_bd,
      hk_res ▸ hkPowR ▸ hacc_lt, hfit_tb, hfr⟩, ?_⟩
  dsimp only [leafPackAndWriteSlotProg]
  rw [hew] at hkPowR ⊢
  rw [show (10 : ℕ) = 0 + (2 + (8 + 0)) from rfl]
  refine hpck_ft.call (Set.empty_subset _) fun out t ⟨ht, hsp, hm, hlo, hhi⟩ _ => ?_
  subst t
  refine readBitsAtGenProg_framedTriple_bind (c₂ := 8 + 0) hw _ _ _
    (minimap_powK_off_lt htab.hdrBits_pos hr.le htab_bd) hfr <|
    ((writeLeafSlotGenProg_framedTriple (a := ⟨env.sub.mm.streamBase,
        env.loc.slotsBitOff + b_r * env.sp.memBits, env.sp.memBits, w⟩)
        (mLo := out.mLo) (mHi := out.mHi) rfl hlay.memBits_lt.le ((slot_end_le env hb).trans
          hlay.slots_bd) hwf hfr).frame_mono
      fun _ ha => by simpa only [LeafBuildEnv.streamReg, hew] using ha).call subset_rfl
      fun _ t₃ ht₃ _ => (Memory.FramedTriple.pure ?_).frame_mono (Set.empty_subset _)
  subst t₃
  exact ⟨hsp ▸ hkPowR ▸ rfl, rfl,
    ⟨hwf.frontier_fits, fun a => writeLeafSlot_lt_two_pow hlay.memBits_lt.le hwf.mem_fits a⟩,
    fun _ _ hdisj => readBitsAt_writeLeafSlot_of_disjoint hw hdisj.symm s.mem,
    fun b hne => congrArg (fun p => p.1 + p.2 * 2 ^ w) (readLeafSlot_writeLeafSlot_of_disjoint hw
      ((lt_or_gt_of_ne hne.symm).imp
        (fun h => Nat.add_assoc _ _ _ ▸ Nat.add_le_add_left (StrideOmega.mul_add_le_of_lt h) _)
        (fun h => Nat.add_assoc _ _ _ ▸ Nat.add_le_add_left (StrideOmega.mul_add_le_of_lt h) _))
      s.mem),
    (congrArg (fun p => p.1 + p.2 * 2 ^ w)
      (readLeafSlot_writeLeafSlot_self hw hlo hhi s.mem)).trans hm⟩

private def leafSlotStepProg : ((LeafMinimapBuildEnv × ℕ) × ℕ) × ℕ → Memory.Prog ℕ
  | (((env, subIdx), r), spillAcc) => do
    let (b_r, qv) ← leafReadPayloadGenProg ((env, subIdx), r)
    leafPackAndWriteSlotProg ((env, (b_r, r)), (qv, spillAcc))

private def LeafSlotStepPre (w : ℕ) : ((LeafMinimapBuildEnv × ℕ) × ℕ) × ℕ → Memory.State → Prop
  | (((env, subIdx), r), spillAcc), s =>
    LeafReadPayloadPre w ((env, subIdx), r) s ∧
    let (b_r, qv) := (Memory.spec 0).clientResult s (leafReadPayloadGenProg ((env, subIdx), r))
    LeafPackAndWriteSlotPre w ((env, (b_r, r)), (qv, spillAcc))
      ((Memory.spec 0).clientState s (leafReadPayloadGenProg ((env, subIdx), r)))

private theorem realizes_leafSlotStep :
    Realizes .exact leafSlotStepProg WordEncoding.encode WordEncoding.encode
      LeafSlotStepPre (fun _ _ => 0) :=
  ((Wire.fst.realizes realizes_leafReadPayload).bind₀
    (((Wire.fst.liftFst.liftFst.liftFst.prod (Wire.fst.liftSnd.prod Wire.snd.liftFst.liftFst)).prod
      (Wire.snd.liftSnd.prod Wire.snd.liftFst)).realizes realizes_leafPackAndWriteSlot)).congr
    fun _ => rfl

private theorem slot_step_preserves_state {w totalBits Q V qvLen : ℕ} {env : LeafMinimapBuildEnv}
    {l : MinimapReplaceLayout}
    {scheme : DynamicMatching.Scheme env.sub.mm.uLeaf env.sub.mm.nLeaf}
    {S : Finset (Fin env.sub.mm.uLeaf)} {hS : S.card = env.sub.mm.nLeaf}
    {f : Fin env.sub.mm.uLeaf → Fin Q × Fin V} {sSort t : Memory.State}
    (hlay : LeafMinimapBuildLayout env w totalBits Q V qvLen)
    (hsub_lay : LeafBuildLayout env.sub w totalBits l sSort.frontier)
    (hrad_sort : RadixSortValid w env.sub.re sSort)
    (htab_sort : MinimapTablesRep env.sub.mm (Q * V) scheme sSort.mem)
    (hsorted : ∀ j : Fin env.sub.mm.nLeaf,
      readPacked env.sub.re.keysBase env.sub.re.keyBits w sSort.mem j.val =
        (S.orderEmbOfFin hS j).val)
    (hqv_sort : LeafQvMatch env.sub (env.qvLayout qvLen) w Q V S hS f sSort.mem)
    (hfr_t : t.frontier = sSort.frontier)
    (hmod : Memory.Modifies (env.sub.streamReg totalBits) sSort t)
    (hbits_t : ∀ off width,
      (off + width ≤ env.loc.slotsBitOff ∨ env.slotsEndBit ≤ off) →
      readBitsAt env.sub.mm.streamBase off width w t.mem =
        readBitsAt env.sub.mm.streamBase off width w sSort.mem) :
    RadixSortValid w env.sub.re t ∧
    MinimapTablesRep env.sub.mm (Q * V) scheme t.mem ∧
    (∀ j : Fin env.sub.mm.nLeaf,
      readPacked env.sub.re.keysBase env.sub.re.keyBits w t.mem j.val =
        (S.orderEmbOfFin hS j).val) ∧
    LeafQvMatch env.sub (env.qvLayout qvLen) w Q V S hS f t.mem := by
  have hw : 0 < w := lt_of_lt_of_le (by decide) hlay.w_ge
  have hwk : ∀ a ∈ env.sub.re.workReg, t.mem a = sSort.mem a := fun a ha =>
    hmod.mem_eq_of_not_mem (hfr_t ▸ hrad_sort.work_lt a ha)
      (Set.disjoint_left.mp hsub_lay.stream_disj ha)
  refine ⟨hrad_sort.of_frontier hfr_t, htab_sort.congr fun _ _ hlo hhi =>
      hsub_lay.mm_w.symm ▸ hbits_t _ _ (hlay.slots_tables_disj.symm.imp hhi.trans (·.trans hlo)),
    fun j => (readPacked_congr hw (fun a ha => hwk a (.inl (.inl (.inl (.inl (by
      simpa only [RadixSortEnv.keysReg, RadixSortEnv.reg, hrad_sort.w_eq, Set.mem_Ico]
        using ha)))))) (lt_of_lt_of_eq j.isLt hsub_lay.nLeaf_eq.symm)).trans (hsorted j),
    fun j hj => ?_⟩
  obtain ⟨hjl, hqj, hvj⟩ := hqv_sort j hj
  rw [(Nat.eq_zero_or_pos env.sub.re.valBits).elim
      (fun h0 => by simp only [h0, readPacked_zero_bits])
      fun hv0 => readPacked_congr hw (fun a ha => hwk a (.inl (.inl (.inr (by
        simpa only [RadixSortEnv.valsReg, RadixSortEnv.reg, ite_eq_left hv0, hrad_sort.w_eq,
          Set.mem_Ico] using ha))))) (lt_of_lt_of_eq hj hsub_lay.nLeaf_eq.symm), hsub_lay.mm_w]
  exact ⟨hjl, (hbits_t _ env.qBits (hlay.slots_qv_disj.symm.imp
      ((Nat.le_add_right _ _).trans (qv_entry_end_le env hjl)).trans
      (·.trans (Nat.le_add_right _ _)))).trans (hsub_lay.mm_w ▸ hqj),
    (hbits_t _ env.vBits (hlay.slots_qv_disj.symm.imp (qv_entry_end_le env hjl).trans
      (·.trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))))).trans
      (hsub_lay.mm_w ▸ hvj)⟩

private theorem leafSlotLoop_framed {w totalBits Q V qvLen : ℕ} {env : LeafMinimapBuildEnv}
    {l : MinimapReplaceLayout}
    {scheme : DynamicMatching.Scheme env.sub.mm.uLeaf env.sub.mm.nLeaf}
    {S : Finset (Fin env.sub.mm.uLeaf)} {hS : S.card = env.sub.mm.nLeaf}
    {f : Fin env.sub.mm.uLeaf → Fin Q × Fin V} {sSort : Memory.State}
    (hlay : LeafMinimapBuildLayout env w totalBits Q V qvLen)
    (hsub_lay : LeafBuildLayout env.sub w totalBits l sSort.frontier)
    (hwf_sort : Memory.WellFormed w sSort) (hrad_sort : RadixSortValid w env.sub.re sSort)
    (htab_sort : MinimapTablesRep env.sub.mm (Q * V) scheme sSort.mem)
    (hsorted : ∀ j : Fin env.sub.mm.nLeaf,
      readPacked env.sub.re.keysBase env.sub.re.keyBits w sSort.mem j.val =
        (S.orderEmbOfFin hS j).val)
    (hqv_sort : LeafQvMatch env.sub (env.qvLayout qvLen) w Q V S hS f sSort.mem) :
    let subIdx := (Cslib.BitString.subsetEquiv env.sub.mm.uLeaf env.sub.mm.nLeaf ⟨S, hS⟩).val
    let K := Spillover.spillUniv (Q * V) env.sub.mm.nLeaf
    let sv' (r : Fin env.sub.mm.nLeaf) : Fin K :=
      (Spillover.encode env.sub.mm.nLeaf (leafQvFin (f (S.orderEmbOfFin hS r)))).1
    let slotWord (r : Fin env.sub.mm.nLeaf) :
        Fin (2 ^ Spillover.memBits (Q * V) env.sub.mm.nLeaf) :=
      (Spillover.encode env.sub.mm.nLeaf (leafQvFin (f (S.orderEmbOfFin hS r)))).2
    let bOf (r : Fin env.sub.mm.nLeaf) : Fin env.sub.mm.nLeaf :=
      DynamicMatching.matching scheme S hS.le ⟨S.orderEmbOfFin hS r, S.orderEmbOfFin_mem hS r⟩
    forRangeFoldSafe leafSlotStepProg LeafSlotStepPre w (env, subIdx) env.sub.mm.nLeaf 0 sSort ∧
    Memory.FramedTriple w sSort
      (forRangeFoldProg leafSlotStepProg (env, subIdx) env.sub.mm.nLeaf 0)
      (20 * env.sub.mm.nLeaf) (env.sub.streamReg totalBits) fun spillAcc sSlot =>
      spillAcc = (finFunctionFinEquiv sv').val ∧
      sSlot.frontier = sSort.frontier ∧ Memory.WellFormed w sSlot ∧
      MinimapTablesRep env.sub.mm (Q * V) scheme sSlot.mem ∧
      (∀ off width,
        (off + width ≤ env.loc.slotsBitOff ∨ env.slotsEndBit ≤ off) →
        readBitsAt env.sub.mm.streamBase off width w sSlot.mem =
          readBitsAt env.sub.mm.streamBase off width w sSort.mem) ∧
      (∀ r : Fin env.sub.mm.nLeaf,
        readLeafSlotVal env.sub.mm.streamBase
          (env.loc.slotsBitOff + (bOf r).val * env.sp.memBits) env.sp.memBits w sSlot.mem =
          (slotWord r).val) := by
  intro subIdx K sv' slotWord bOf
  let ps (k : ℕ) : ℕ := ∑ j ∈ Finset.range k,
    (if hj : j < env.sub.mm.nLeaf then (sv' ⟨j, hj⟩).val else 0) * K ^ j
  have hps_fin : ps env.sub.mm.nLeaf = (finFunctionFinEquiv sv').val := by
    simp only [ps, finFunctionFinEquiv_apply, ← Fin.sum_univ_eq_sum_range, Fin.is_lt, ↓reduceDIte]
  refine forRangeFoldProg_framed (fun k acc t => acc = ps k ∧ t.frontier = sSort.frontier ∧
      Memory.WellFormed w t ∧ (∀ off width, (off + width ≤ env.loc.slotsBitOff ∨
        env.slotsEndBit ≤ off) → readBitsAt env.sub.mm.streamBase off width w t.mem =
          readBitsAt env.sub.mm.streamBase off width w sSort.mem) ∧
      ∀ j, j < k → (hj : j < env.sub.mm.nLeaf) → readLeafSlotVal env.sub.mm.streamBase
        (env.loc.slotsBitOff + (bOf ⟨j, hj⟩).val * env.sp.memBits) env.sp.memBits w t.mem =
          (slotWord ⟨j, hj⟩).val)
    ⟨rfl, rfl, hwf_sort, fun _ _ _ => rfl, fun _ hj _ => False.elim (Nat.not_lt_zero _ hj)⟩
    (fun r hr acc t ⟨hacc, hfr_t, hwf_t, hbits_t, hslots_t⟩ hmod => by
      subst acc
      obtain ⟨hrad_t, htab_t, hsorted_t, hqv_t⟩ := slot_step_preserves_state hlay hsub_lay
        hrad_sort htab_sort hsorted hqv_sort hfr_t hmod hbits_t
      have hps_succ : ps (r + 1) = ps r + (sv' ⟨r, hr⟩).val * K ^ r := by
        simp only [ps, Finset.sum_range_succ, dite_eq_left hr]
      obtain ⟨hpre1, hft1⟩ := leafReadPayload_ft hlay { hsub_lay with frontier_le :=
        hfr_t.symm ▸ hsub_lay.frontier_le } hrad_t htab_t hsorted_t hqv_t hr
      obtain ⟨hpre2, hft2⟩ := leafPackAndWriteSlot_ft hlay hwf_t htab_t hsub_lay.mm_w
        hsub_lay.tables_bd hsub_lay.totalBits_fits (hfr_t.symm ▸ hsub_lay.frontier_le) hr
        (bOf ⟨r, hr⟩).isLt _ _ (hps_succ ▸ (show ps (r + 1) ≤ ps env.sub.mm.nLeaf from
          Finset.sum_le_sum_of_subset (Finset.range_mono hr)).trans_lt
          ((hps_fin ▸ (finFunctionFinEquiv sv').isLt).trans_le (((Nat.le_mul_of_pos_left _
            (Nat.choose_pos htab_sort.nLeaf_le_uLeaf)).trans htab_sort.hdrUniv_le_pow).trans
            (Nat.pow_le_pow_right two_pos (hsub_lay.mm_w ▸ htab_sort.hdrBits_le_w)))))
      obtain ⟨hst1, hres1⟩ := clientState_width w _ _ ▸ clientResult_width w _ _ ▸ hft1.post
      refine ⟨⟨hpre1, hst1.symm ▸ hres1 ▸ hpre2⟩, ?_⟩
      dsimp only [leafSlotStepProg]
      refine hft1.call (c₂ := 10) (Set.empty_subset _) fun _ _ ⟨ht₀, hres⟩ _ => ?_
      rw [ht₀, hres]
      exact hft2.mono le_rfl fun _ _ ⟨hacc', hfr', hwf', hbits', hpres', hslot'⟩ =>
        ⟨hacc'.trans hps_succ.symm, hfr'.trans hfr_t, hwf', fun off width hdisj =>
          (hbits' off width (hdisj.imp (·.trans (Nat.le_add_right _ _))
            (slot_end_le env (bOf ⟨r, hr⟩).isLt).trans)).trans (hbits_t off width hdisj),
          fun j hj1 hjn => (eq_or_lt_of_le (Nat.lt_succ_iff.mp hj1)).elim (fun h => h ▸ hslot')
            fun hlt => (hpres' _ fun hv => hlt.ne (congrArg Fin.val ((S.orderEmbOfFin hS).injective
              (congrArg Subtype.val ((DynamicMatching.matching scheme S hS.le).injective
                (Fin.ext hv)))))).trans (hslots_t j hlt hjn)⟩)
    fun _ _ ⟨hacc, hfr_slot, hwf_slot, hbits_slot, hslots_fin⟩ _ => ⟨hacc.trans hps_fin, hfr_slot,
      hwf_slot, htab_sort.congr fun _ _ hlo hhi => hsub_lay.mm_w.symm ▸ hbits_slot _ _
        (hlay.slots_tables_disj.symm.imp hhi.trans (·.trans hlo)), hbits_slot,
      fun r => hslots_fin _ r.isLt _⟩

private def leafWriteHdrProg : LeafMinimapBuildEnv × (ℕ × ℕ) → Memory.Prog Unit
  | (env, (subIdx, spillAcc)) => do
    let e := env.sub.mm
    let kPowN ← readBitsAtGenProg
      ⟨e.streamBase, e.mmTabBitOff + e.nLeaf * e.hdrBits, e.hdrBits, e.w⟩
    let hdr := spillAcc + kPowN * subIdx
    writeBitsAtGenProg (⟨e.streamBase, env.loc.hdrBitOff, e.hdrBits, e.w⟩, hdr)

private def LeafWriteHdrPre (w : ℕ) : LeafMinimapBuildEnv × (ℕ × ℕ) → Memory.State → Prop
  | (env, (subIdx, spillAcc)), s =>
    let e := env.sub.mm
    ∃ totalBits,
      e.w = w ∧ 0 < w ∧ 1 ≤ e.hdrBits ∧ e.hdrBits ≤ w ∧
      mmLookupEndOff e ≤ totalBits ∧
      env.loc.hdrBitOff + e.hdrBits ≤ totalBits ∧
      spillAcc + readBitsAt e.streamBase (e.mmTabBitOff + e.nLeaf * e.hdrBits) e.hdrBits e.w s.mem *
        subIdx < 2 ^ w ∧
      Fits w totalBits ∧
      e.streamBase + packedWords totalBits 1 w ≤ s.frontier

private theorem realizes_leafWriteHdr :
    Realizes .exact leafWriteHdrProg WordEncoding.encode WordEncoding.encode
      LeafWriteHdrPre (fun _ _ => 0) := by
  realize [realizes_readBitsAtGen, realizes_writeBitsAtGen]
  all_goals
    rcases d with ⟨env, subIdx, spillAcc⟩
    obtain ⟨totalBits, hew, hw, hhb1, hhbw, htab_bd, hhdr_bd, hhdr_lt, hfit_tb, hfr⟩ := h
    dsimp only [BitAccessPre, Fits] at *
  all_goals first
    | omega
    | exact ⟨totalBits, hew, hw, hhbw, minimap_powK_off_lt hhb1 le_rfl htab_bd, hfr⟩
    | (have := minimap_powK_off_lt hhb1 le_rfl htab_bd
       omega)
    | (rw [clientState_readBitsAtGenProg]
       exact ⟨totalBits, hew, hw, hhbw, by omega, hfr⟩)
    | (rw [clientResult_readBitsAtGenProg] at *
       omega)

private theorem leafWriteHdr_ft {w totalBits Q V qvLen : ℕ} {env : LeafMinimapBuildEnv}
    {scheme : DynamicMatching.Scheme env.sub.mm.uLeaf env.sub.mm.nLeaf}
    {S : Finset (Fin env.sub.mm.uLeaf)} {hS : S.card = env.sub.mm.nLeaf}
    {sSlot : Memory.State}
    {sv' : Fin env.sub.mm.nLeaf → Fin (Spillover.spillUniv (Q * V) env.sub.mm.nLeaf)}
    (hlay : LeafMinimapBuildLayout env w totalBits Q V qvLen)
    (hwf_slot : Memory.WellFormed w sSlot)
    (htab_slot : MinimapTablesRep env.sub.mm (Q * V) scheme sSlot.mem)
    (hew : env.sub.mm.w = w) (htab_bd : mmLookupEndOff env.sub.mm ≤ totalBits)
    (hfit_tb : Fits w totalBits)
    (hfr_slot : env.sub.mm.streamBase + packedWords totalBits 1 w ≤ sSlot.frontier) :
    let subIdxFin := Cslib.BitString.subsetEquiv env.sub.mm.uLeaf env.sub.mm.nLeaf ⟨S, hS⟩
    let hdrVal := (finFunctionFinEquiv sv').val +
      (Spillover.spillUniv (Q * V) env.sub.mm.nLeaf) ^ env.sub.mm.nLeaf * subIdxFin.val
    LeafWriteHdrPre w (env, (subIdxFin.val, (finFunctionFinEquiv sv').val)) sSlot ∧
    Memory.FramedTriple w sSlot
      (leafWriteHdrProg (env, (subIdxFin.val, (finFunctionFinEquiv sv').val)))
      6 (env.sub.streamReg totalBits) fun _ s₁ =>
      Memory.WellFormed w s₁ ∧ s₁.frontier = sSlot.frontier ∧
      MinimapTablesRep env.sub.mm (Q * V) scheme s₁.mem ∧
      readBitsAt env.sub.mm.streamBase env.loc.hdrBitOff env.sub.mm.hdrBits w s₁.mem = hdrVal ∧
      (∀ off mSp,
        (env.loc.hdrBitOff + env.sub.mm.hdrBits ≤ off ∨ off + mSp ≤ env.loc.hdrBitOff) →
        readLeafSlotVal env.sub.mm.streamBase off mSp w s₁.mem =
          readLeafSlotVal env.sub.mm.streamBase off mSp w sSlot.mem) ∧
      (∀ off width,
        (off + width ≤ env.loc.hdrBitOff ∨ env.loc.hdrBitOff + env.sub.mm.hdrBits ≤ off) →
        readBitsAt env.sub.mm.streamBase off width w s₁.mem =
          readBitsAt env.sub.mm.streamBase off width w sSlot.mem) := by
  intro subIdxFin hdrVal
  have hw : 0 < w := lt_of_lt_of_le (by decide) hlay.w_ge
  have hkPowN := (htab_slot.powK_eq env.sub.mm.nLeaf le_rfl).trans
    (congrArg (· ^ _) htab_slot.spillRadix_eq)
  have hhdr_lt_pow := header_add_mul_lt_pow htab_slot.hdrUniv_le_pow (finFunctionFinEquiv sv').isLt
    subIdxFin.isLt
  refine ⟨⟨totalBits, hew, hw, htab_slot.hdrBits_pos, hew ▸ htab_slot.hdrBits_le_w,
      htab_bd, hlay.hdr_bd, hkPowN.symm ▸ hhdr_lt_pow.trans_le
        (Nat.pow_le_pow_right two_pos (hew ▸ htab_slot.hdrBits_le_w)), hfit_tb, hfr_slot⟩, ?_⟩
  dsimp only [leafWriteHdrProg]
  rw [hew] at hkPowN ⊢
  refine readBitsAtGenProg_framedTriple_bind (c₂ := 4) hw _ _ _
    (minimap_powK_off_lt htab_slot.hdrBits_pos le_rfl htab_bd) hfr_slot ?_
  rw [hkPowN]
  exact ((writeBitsAtGenProg_framedTriple rfl (hew ▸ htab_slot.hdrBits_le_w)
      ((Nat.lt_add_of_pos_right htab_slot.hdrBits_pos).trans_le hlay.hdr_bd) hwf_slot
      hfr_slot).frame_mono fun _ ha => by simpa only [LeafBuildEnv.streamReg, hew] using ha).mono
    le_rfl fun _ _ hs₁ => hs₁ ▸ ⟨hwf_slot.writeBitsAt (hew ▸ htab_slot.hdrBits_le_w) hdrVal, rfl,
      htab_slot.congr fun _ _ h1 h2 => hew.symm ▸ readBitsAt_writeBitsAt_of_disjoint hw
        (hlay.hdr_tables_disj.imp (·.trans h1) h2.trans) sSlot.mem _,
      readBitsAt_writeBitsAt_self _ _ _ _ _ hhdr_lt_pow,
      fun _ _ hdisj => congrArg (fun p => p.1 + p.2 * 2 ^ w)
        (readLeafSlot_writeBitsAt_of_disjoint hw hdisj sSlot.mem),
      fun _ _ hdisj => readBitsAt_writeBitsAt_of_disjoint hw hdisj.symm sSlot.mem _⟩

private theorem leafMinimapRep_of_header_and_slots {w Q V : ℕ} {env : LeafMinimapBuildEnv}
    {scheme : DynamicMatching.Scheme env.sub.mm.uLeaf env.sub.mm.nLeaf}
    {S : Finset (Fin env.sub.mm.uLeaf)} (hS : S.card = env.sub.mm.nLeaf)
    {f : Fin env.sub.mm.uLeaf → Fin Q × Fin V} {mem : ℕ → ℕ}
    (hew : env.sub.mm.w = w) (hsp_m : env.sp.memBits = Spillover.memBits (Q * V) env.sub.mm.nLeaf)
    (hhdr : readBitsAt env.sub.mm.streamBase env.loc.hdrBitOff env.sub.mm.hdrBits w mem =
      (finFunctionFinEquiv fun r : Fin env.sub.mm.nLeaf =>
        (Spillover.encode env.sub.mm.nLeaf (leafQvFin (f (S.orderEmbOfFin hS r)))).1).val +
        (Spillover.spillUniv (Q * V) env.sub.mm.nLeaf) ^ env.sub.mm.nLeaf *
          (Cslib.BitString.subsetEquiv env.sub.mm.uLeaf env.sub.mm.nLeaf ⟨S, hS⟩).val)
    (hslots : ∀ r : Fin env.sub.mm.nLeaf,
      readLeafSlotVal env.sub.mm.streamBase
        (env.loc.slotsBitOff +
          (DynamicMatching.matching scheme S hS.le
            ⟨S.orderEmbOfFin hS r, S.orderEmbOfFin_mem hS r⟩).val * env.sp.memBits)
        env.sp.memBits w mem =
        (Spillover.encode env.sub.mm.nLeaf (leafQvFin (f (S.orderEmbOfFin hS r)))).2.val) :
    let hbDict := leafBuildDict_valuesBounded S f
    let hdDict := leafBuildDict_dom_card S hS f
    LeafMinimapRep env.sub.mm env.sp.memBits (Q * V) scheme env.loc
      (Minimap.encode le_rfl scheme (leafBuildDict S f) hbDict hdDict) mem := by
  intro hbDict hdDict
  let enc' : Minimap.FixedEncoded env.sub.mm.uLeaf env.sub.mm.nLeaf (Q * V) :=
    ⟨Minimap.headerEquiv env.sub.mm.uLeaf env.sub.mm.nLeaf
        (Spillover.spillUniv (Q * V) env.sub.mm.nLeaf) (⟨S, hS⟩, fun r =>
          (Spillover.encode env.sub.mm.nLeaf (leafQvFin (f (S.orderEmbOfFin hS r)))).1),
      fun b => ⟨readLeafSlotVal env.sub.mm.streamBase (env.loc.slotsBitOff + b.val * env.sp.memBits)
          env.sp.memBits w mem,
        hsp_m ▸ hew ▸ (readLeafSlot_bounds env.sub.mm.streamBase
          (env.loc.slotsBitOff + b.val * env.sp.memBits) env.sp.memBits env.sub.mm.w mem).2.2⟩⟩
  have hdec : (Minimap.headerEquiv _ _ _).symm enc'.header = _ := Equiv.symm_apply_apply _ _
  have hq : Minimap.query scheme enc' = leafBuildDict S f := funext fun u => by
    dsimp only [Minimap.query, Minimap.queryFin, leafBuildDict]
    by_cases hu : u ∈ S
    · rw [Minimap.lookupHeader_of_mem le_rfl scheme enc'.header (hdec ▸ hu), ite_eq_left hu]
      generalize_proofs hp1 hp2 hp3
      revert hp1 hp2 hp3
      rw [hdec]
      intro _ _ _
      dsimp only
      set r := (S.orderIsoOfFin hS).symm ⟨u, hu⟩
      have hu_emb : S.orderEmbOfFin hS r = u :=
        congrArg Subtype.val ((S.orderIsoOfFin hS).apply_symm_apply ⟨u, hu⟩)
      rw [show enc'.slots (DynamicMatching.matching scheme S hS.le ⟨u, hu⟩) =
          (Spillover.encode env.sub.mm.nLeaf (leafQvFin (f u))).2 from
            Fin.ext (by simpa only [hu_emb] using hslots r),
        hu_emb, Spillover.decode?_encode]
      rfl
    · rw [Minimap.lookupHeader_of_notMem scheme (hdec ▸ hu), ite_eq_right hu]
      rfl
  have hwf_enc' : Minimap.WellFormed le_rfl scheme enc' :=
    (Minimap.wellFormed_iff_query_isSome le_rfl scheme enc').mpr fun u hu => by
      simp only [hq, leafBuildDict, ite_eq_left
        (by rwa [Minimap.activeSet_eq_headerEquiv_symm, hdec] at hu : u ∈ S), Option.isSome_some]
  rw [← Minimap.eq_of_query_eq_fixed scheme hwf_enc' (Minimap.wellFormed_encode le_rfl scheme _ _ _)
    (hq.trans (funext (Minimap.query_encode le_rfl scheme _ hbDict hdDict)).symm)]
  exact ⟨hwf_enc', by rw [hew, hhdr, ← Minimap.val_headerEquiv], fun _ => hew ▸ rfl⟩

/-- Worst-case deterministic memory cost bound for `minimapBuildLeafGenProg`. -/
@[expose] def minimapBuildLeafCost (env : LeafMinimapBuildEnv) : ℕ :=
  minimapBuildSubidxCost env.sub + 20 * env.sub.mm.nLeaf + 6

/-- Parameter-free Word-RAM program sorting `nLeaf` `(keyId, payloadIdx)` pairs, writing all
`nLeaf` leaf spillover slots, and writing the leaf header. -/
def minimapBuildLeafGenProg (env : LeafMinimapBuildEnv) : Memory.Prog Unit := do
  let subIdx ← minimapBuildSubidxProg env.sub
  let spillAcc ← forRangeFoldProg leafSlotStepProg (env, subIdx) env.sub.mm.nLeaf 0
  leafWriteHdrProg (env, (subIdx, spillAcc))

/-- Safety domain for parameter-free Word-RAM realization of `minimapBuildLeafGenProg`. -/
@[expose] def MinimapBuildLeafPre (w : ℕ) (env : LeafMinimapBuildEnv)
    (s : Memory.State) : Prop :=
  ∃ (totalBits Q V qvLen : ℕ) (l : MinimapReplaceLayout)
    (scheme : DynamicMatching.Scheme env.sub.mm.uLeaf env.sub.mm.nLeaf)
    (S : Finset (Fin env.sub.mm.uLeaf)) (hS : S.card = env.sub.mm.nLeaf)
    (f : Fin env.sub.mm.uLeaf → Fin Q × Fin V),
    env.Valid w totalBits Q V qvLen l scheme S hS f s

private theorem minimapBuildLeaf_safe_and_ft {w totalBits Q V qvLen : ℕ}
    {env : LeafMinimapBuildEnv} {l : MinimapReplaceLayout}
    {scheme : DynamicMatching.Scheme env.sub.mm.uLeaf env.sub.mm.nLeaf}
    {S : Finset (Fin env.sub.mm.uLeaf)} {hS : S.card = env.sub.mm.nLeaf}
    {f : Fin env.sub.mm.uLeaf → Fin Q × Fin V} {s₀ : Memory.State}
    (hwf₀ : Memory.WellFormed w s₀) (hv₀ : env.Valid w totalBits Q V qvLen l scheme S hS f s₀) :
    let subIdx := (Cslib.BitString.subsetEquiv env.sub.mm.uLeaf env.sub.mm.nLeaf ⟨S, hS⟩).val
    let K := Spillover.spillUniv (Q * V) env.sub.mm.nLeaf
    let sv' (r : Fin env.sub.mm.nLeaf) : Fin K :=
      (Spillover.encode env.sub.mm.nLeaf (leafQvFin (f (S.orderEmbOfFin hS r)))).1
    let sSort := (Memory.spec 0).clientState s₀ (minimapBuildSubidxProg env.sub)
    let subRes := (Memory.spec 0).clientResult s₀ (minimapBuildSubidxProg env.sub)
    let spillAcc := (Memory.spec 0).clientResult sSort
      (forRangeFoldProg leafSlotStepProg (env, subRes) env.sub.mm.nLeaf 0)
    let sSlot := (Memory.spec 0).clientState sSort
      (forRangeFoldProg leafSlotStepProg (env, subRes) env.sub.mm.nLeaf 0)
    MinimapBuildSubidxPre w env.sub s₀ ∧
    forRangeFoldSafe leafSlotStepProg LeafSlotStepPre w (env, subRes) env.sub.mm.nLeaf 0 sSort ∧
    LeafWriteHdrPre w (env, (subRes, spillAcc)) sSlot ∧
    Memory.FramedTriple w s₀ (minimapBuildLeafGenProg env)
      (minimapBuildLeafCost env) (env.writeReg totalBits) fun _ s₁ =>
      Memory.WellFormed w s₁ ∧ s₁.frontier = s₀.frontier ∧
      MinimapTablesRep env.sub.mm (Q * V) scheme s₁.mem ∧
      readBitsAt env.sub.mm.streamBase env.loc.hdrBitOff env.sub.mm.hdrBits w s₁.mem =
        (finFunctionFinEquiv sv').val + K ^ env.sub.mm.nLeaf * subIdx ∧
      (∀ r : Fin env.sub.mm.nLeaf,
        readLeafSlotVal env.sub.mm.streamBase
          (env.loc.slotsBitOff + (DynamicMatching.matching scheme S hS.le
            ⟨S.orderEmbOfFin hS r, S.orderEmbOfFin_mem hS r⟩).val * env.sp.memBits)
          env.sp.memBits w s₁.mem =
          (Spillover.encode env.sub.mm.nLeaf (leafQvFin (f (S.orderEmbOfFin hS r)))).2.val) ∧
      (∀ off width, off + width ≤ totalBits →
        (off + width ≤ env.loc.slotsBitOff ∨ env.slotsEndBit ≤ off) →
        (off + width ≤ env.loc.hdrBitOff ∨ env.loc.hdrBitOff + env.sub.mm.hdrBits ≤ off) →
        readBitsAt env.sub.mm.streamBase off width w s₁.mem =
          readBitsAt env.sub.mm.streamBase off width w s₀.mem) := by
  intro subIdx K sv' sSort subRes spillAcc sSlot
  obtain ⟨_, sSort', hsub_r, hst_sort, hft_sub_eq, _,
      ⟨hsub_eq, hwf_sort, hfr_sort, hrad_sort, htab_sort, hstream_sort, horder, hqv⟩⟩ :=
    (minimapBuildSubidxProg_ft hwf₀ hv₀.sub_valid hv₀.qv_bd hv₀.qv_in).exists_eq
  subst hst_sort
  obtain ⟨hsafe_sl, hft_sl⟩ := leafSlotLoop_framed hv₀.toLayout
    { hv₀.sub_valid.toLayout with frontier_le := hfr_sort.symm ▸ hv₀.sub_valid.frontier_le }
    hwf_sort hrad_sort htab_sort horder hqv
  obtain ⟨_, sSlot', hsp_r, hst_slot, hft_sl_eq, _,
      ⟨hsp_eq, hfr_sl, hwf_sl, htab_sl, hbits_sl, hslots_sl⟩⟩ := hft_sl.exists_eq
  subst hst_slot
  obtain ⟨hwh_pre, hft_wh⟩ := leafWriteHdr_ft hv₀.toLayout hwf_sl htab_sl hv₀.sub_valid.mm_w
    hv₀.sub_valid.tables_bd hv₀.sub_valid.totalBits_fits (hfr_sl ▸ hfr_sort ▸
    hv₀.sub_valid.frontier_le)
  have hsub_val : subRes = subIdx := hsub_r.trans hsub_eq
  refine ⟨⟨totalBits, Q * V, l, scheme, S, hS, hv₀.sub_valid⟩, hsub_val.symm ▸ hsafe_sl, by
      dsimp only [spillAcc, sSlot]
      rwa [hsub_val, hsp_r.trans hsp_eq], ?_⟩
  unfold minimapBuildLeafGenProg minimapBuildLeafCost LeafMinimapBuildEnv.writeReg
  rw [Nat.add_assoc]
  refine hft_sub_eq.call_eq Set.subset_union_left ?_
  rw [hsub_eq]
  refine (hft_sl_eq.call_eq subset_rfl ?_).frame_mono Set.subset_union_right
  rw [hsp_eq]
  exact hft_wh.mono le_rfl fun _ _ ⟨hwf₁, hfr₁, htab₁, hhdr₁, hslot₁, hbits₁⟩ =>
    ⟨hwf₁, hfr₁.trans (hfr_sl.trans hfr_sort), htab₁, hhdr₁,
      fun r => (hslot₁ _ _ (hv₀.hdr_slots_disj.imp (·.trans (Nat.le_add_right _ _))
        (slot_end_le env (DynamicMatching.matching scheme S hS.le
          ⟨S.orderEmbOfFin hS r, S.orderEmbOfFin_mem hS r⟩).isLt).trans)).trans (hslots_sl r),
      fun off width hbd h1 h2 => (hbits₁ off width h2).trans ((hbits_sl off width h1).trans
        (readBitsAt_congr_of_add_le (lt_of_lt_of_le (by decide) hv₀.w_ge) hbd fun a ha1 ha2 =>
          hstream_sort a ⟨ha1, by simpa only [hv₀.sub_valid.mm_w] using ha2⟩))⟩

/-- `Memory.FramedTriple` specification of `minimapBuildLeafGenProg` certifying
`Memory.WellFormed`, `s₁.frontier = s₀.frontier`, `MinimapTablesRep` preservation,
`LeafMinimapRep` for `Minimap.encode`, and preservation of disjoint bitstream slices. -/
theorem minimapBuildLeafProg_ft {w totalBits Q V qvLen : ℕ} {env : LeafMinimapBuildEnv}
    {l : MinimapReplaceLayout}
    {scheme : DynamicMatching.Scheme env.sub.mm.uLeaf env.sub.mm.nLeaf}
    {S : Finset (Fin env.sub.mm.uLeaf)} {hS : S.card = env.sub.mm.nLeaf}
    {f : Fin env.sub.mm.uLeaf → Fin Q × Fin V} {s₀ : Memory.State}
    (hwf₀ : Memory.WellFormed w s₀)
    (hv₀ : env.Valid w totalBits Q V qvLen l scheme S hS f s₀) :
    let hbDict := leafBuildDict_valuesBounded S f
    let hdDict := leafBuildDict_dom_card S hS f
    Memory.FramedTriple w s₀ (minimapBuildLeafGenProg env)
      (minimapBuildLeafCost env) (env.writeReg totalBits) fun _ s₁ =>
      Memory.WellFormed w s₁ ∧ s₁.frontier = s₀.frontier ∧
      MinimapTablesRep env.sub.mm (Q * V) scheme s₁.mem ∧
      LeafMinimapRep env.sub.mm env.sp.memBits (Q * V) scheme env.loc
        (Minimap.encode le_rfl scheme (leafBuildDict S f) hbDict hdDict) s₁.mem ∧
      (∀ off width, off + width ≤ totalBits →
        (off + width ≤ env.loc.slotsBitOff ∨ env.slotsEndBit ≤ off) →
        (off + width ≤ env.loc.hdrBitOff ∨ env.loc.hdrBitOff + env.sub.mm.hdrBits ≤ off) →
        readBitsAt env.sub.mm.streamBase off width w s₁.mem =
          readBitsAt env.sub.mm.streamBase off width w s₀.mem) :=
  (minimapBuildLeaf_safe_and_ft hwf₀ hv₀).2.2.2.mono le_rfl
    fun _ _ ⟨hwf₁, hfr₁, htab₁, hhdr₁, hslots₁, hbits₁⟩ =>
      ⟨hwf₁, hfr₁, htab₁, leafMinimapRep_of_header_and_slots hS hv₀.sub_valid.mm_w hv₀.sp_memBits
        hhdr₁ hslots₁, hbits₁⟩

/-- Uniform parameter-free `Realizes .exact` certificate (`work = 0`) for
`minimapBuildLeafGenProg`. -/
theorem realizes_minimapBuildLeaf :
    Realizes .exact minimapBuildLeafGenProg WordEncoding.encode WordEncoding.encode
      MinimapBuildLeafPre (fun _ _ => 0) := by
  let wSub : Wire LeafMinimapBuildEnv.sub := ⟨_, fun e j => (encLeafMinimapBuildEnv_sub e j).symm⟩
  let wNLeaf : Wire (fun e : LeafMinimapBuildEnv => e.sub.mm.nLeaf) :=
    ((⟨fun _ => 3, fun e _ => (encMinimapEnv_coord_3 e).symm⟩ : Wire MinimapEnv.nLeaf).comp
      (⟨_, fun e j => (encLeafBuildEnv_mm e j).symm⟩ : Wire LeafBuildEnv.mm)).comp wSub
  have hslotLoop := realizes_forRangeFoldProg realizes_leafSlotStep fun _ _ => by
    dsimp only [leafSlotStepProg, leafReadPayloadGenProg]
    rw [memoryCost_bind', memoryCost_bind', memoryCost_readPackedGen]
    omega
  refine (((wSub.realizes realizes_minimapBuildSubidx).bind₀
    ((Wire.appConst (Wire.id.prod wNLeaf.liftFst) 0 hslotLoop).bind₀
      ((Wire.fst.liftFst.prod (Wire.snd.liftFst.prod Wire.snd)).realizes
        realizes_leafWriteHdr))).congr fun _ => rfl).consequence_valid ?_
  rintro w env s _ hwf _ ⟨_, _, _, _, _, _, _, _, _, hv⟩
  obtain ⟨hsub, hslot, hwh, _⟩ := minimapBuildLeaf_safe_and_ft hwf hv
  exact ⟨hsub, ⟨Nat.two_pow_pos w, hslot⟩, hwh⟩

/-! ## Non-Vacuity Check -/

private def testLeafMem (a : ℕ) : ℕ :=
  if a = 0 then 1 else if a = 3 then 2 else if a = 15 then 321 else if a = 16 then 178
  else if a = 17 then 1073 else if a = 18 then 449 else if a = 19 then 768
  else if a = 20 then 1 else 0

private def testLeafEnv : LeafMinimapBuildEnv :=
  { sub := ⟨⟨11, 15, 2, 2, 2, 3, 3, 18, 27⟩, ⟨0, 3, 6, 9, 12, 3, 2, 1, 1, 1, 2, 11⟩,
      0, 2, 1⟩
    qvBitOff := 33, qBits := 7, vBits := 6, sp := ⟨11, 64, 0, 32, 12⟩, loc := ⟨83, 59⟩ }

private abbrev testScheme : DynamicMatching.Scheme 2 2 :=
  fun _ => Equiv.swap (1 : Fin 4) (2 : Fin 4)

private theorem testLeaf_memBits : Spillover.memBits (128 * 64) 2 = 12 := by
  rw [Spillover.memBits_eq_log_div, show 128 * 64 / 2 = 2 ^ 12 from rfl, Nat.log_pow (by decide)]

private theorem testLeaf_spillUniv : Spillover.spillUniv (128 * 64) 2 = 2 := by
  rw [Spillover.spillUniv, testLeaf_memBits]
  rfl

private theorem testLeaf_valid :
    Memory.WellFormed 11 ⟨testLeafMem, 25⟩ ∧
    testLeafEnv.Valid 11 86 128 64 2 ⟨2, 2, 33, 0, 0⟩ testScheme
      Finset.univ (Finset.card_fin 2) ![(64, 5), (65, 3)] ⟨testLeafMem, 25⟩ := by
  have hwork_lt : ∀ a ∈ testLeafEnv.sub.re.workReg, a < 15 := fun a ha => by
    simp only [region_simps, testLeafEnv, show packedWords 2 1 11 = 3 by decide, Nat.zero_lt_one,
      ↓reduceIte, Set.mem_union, Set.mem_Ico] at ha
    omega
  have hp2 : ∀ p ∈ extractPairs 0 3 1 1 11 2 testLeafMem, p = (1, 0) ∨ p = (0, 1) := by decide
  exact ⟨⟨by decide, fun a => by
      dsimp only [Fits, testLeafMem]
      grind⟩,
    ⟨rfl, by decide, rfl, testLeaf_memBits.symm, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩,
    ⟨⟨by decide, by decide, rfl, rfl,
        Set.disjoint_left.mpr fun a h1 h2 => Nat.not_le.mpr (hwork_lt a h1) h2.1,
        rfl, by decide, by decide, by decide, by decide, by decide⟩,
      ⟨rfl, by decide, by decide, by decide, by decide, by decide, by decide,
        fun a ha => (hwork_lt a ha).trans (by decide : 15 < 25), by
          simp only [region_simps, testLeafEnv, show packedWords 2 1 11 = 3 by decide,
            Nat.zero_lt_one, ↓reduceIte, Set.Ico_disjoint_Ico, List.pairwise_cons, List.mem_cons,
            List.not_mem_nil, or_false, forall_eq, forall_eq_or_imp, List.Pairwise.nil, and_true,
            false_implies, implies_true]
          decide⟩,
      ⟨⟨by decide, by decide, testLeaf_spillUniv.symm, by decide, by
          dsimp only [Minimap.headerUniv, testLeafEnv]
          rw [testLeaf_spillUniv]
          decide, by decide, by decide, by decide⟩,
        fun r hr => (by decide : ∀ r : Fin 3,
          readBitsAt 15 (18 + r.val * 3) 3 11 testLeafMem = 2 ^ r.val) ⟨r, Nat.lt_succ_of_le hr⟩,
        fun subIdx u => ((by decide : ∀ (s : Fin (Nat.choose 2 2)) (u : Fin 2),
          readBitsAt 15 (27 + (s.val * 2 + u.val) * 3) 3 11 testLeafMem = 1 + 3 * u.val)
          subIdx u).trans (by
          have heval (S' : Finset (Fin 2)) (hc : S'.card = 2) (v : Fin 2) : (if hv : v ∈ S' then
              1 + ((S'.orderIsoOfFin hc).symm ⟨v, hv⟩).val + 2 * (DynamicMatching.matching
                testScheme S' hc.le ⟨v, hv⟩).val else 0) = 1 + 3 * v.val := by
            obtain rfl := Finset.eq_univ_of_card S' (hc.trans (Finset.card_fin 2).symm)
            have hrk : ((Finset.univ.orderIsoOfFin hc).symm ⟨v, Finset.mem_univ v⟩).val = v.val :=
              congrArg Fin.val ((Finset.univ.orderIsoOfFin hc).symm_apply_eq.mpr <|
                Subtype.ext (congrFun (Finset.orderEmbOfFin_unique hc (fun _ => Finset.mem_univ _)
                  strictMono_id) v))
            have hmo := congrArg Fin.val <| Option.some.inj <| (DynamicMatching.matching_apply
              testScheme _ hc.le ⟨v, Finset.mem_univ v⟩).symm.trans <|
              DynamicMatching.matchOpt_eq_matchOptOn _ _ ▸
                DynamicMatching.matchOptOn_eq_some_of_roundMatchOpt (b := v) _ _ _
                  (by decide : 0 < 2) (by
                  rw [DynamicMatching.stateAt_zero, DynamicMatching.roundMatchOpt_eq_some_iff]
                  rcases (by decide : ∀ x : Fin 2, x = 0 ∨ x = 1) v with rfl | rfl <;> decide)
            rw [dite_eq_left (Finset.mem_univ v), hrk, hmo]
            omega
          exact (heval _ _ u).symm)⟩,
      ⟨fun m hm j hj => (by decide : ∀ m j : Fin 3,
          readBitsAt 15 (0 + (m.val * 3 + j.val) * 2) 2 11 testLeafMem = m.val.choose j.val)
        ⟨m, Nat.lt_succ_of_le hm⟩ ⟨j, Nat.lt_succ_of_le hj⟩⟩, by decide,
      fun p hp => by rcases hp2 p hp with rfl | rfl <;> exact ⟨by decide, Finset.mem_univ _⟩⟩,
    fun p hp => by rcases hp2 p hp with rfl | rfl <;> exact ⟨by decide, by decide, by decide,
      by decide⟩⟩

private example : ∃ (s₀ : Memory.State) (Q V : ℕ) (scheme : DynamicMatching.Scheme 2 2)
    (S : Finset (Fin 2)) (f : Fin 2 → Fin Q × Fin V),
    let s₁ := (Memory.spec 0).clientState s₀ (minimapBuildLeafGenProg testLeafEnv)
    let sDict : Dictionary.State 2 := leafBuildDict S f
    ∃ (hb : Dictionary.ValuesBounded (Q * V) sDict) (hd : (Dictionary.dom sDict).card = 2),
      let enc := Minimap.encode le_rfl scheme sDict hb hd
      11 < testLeafEnv.sp.memBits ∧ 2 ≤ Spillover.spillUniv (Q * V) 2 ∧
      s₁.frontier = s₀.frontier ∧ MinimapTablesRep testLeafEnv.sub.mm (Q * V) scheme s₁.mem ∧
      LeafMinimapRep testLeafEnv.sub.mm testLeafEnv.sp.memBits (Q * V) scheme
        testLeafEnv.loc enc s₁.mem ∧
      enc.header.val ≠ 0 ∧ (enc.slots 0).val ≠ (enc.slots 1).val := by
  obtain ⟨hwf, hv⟩ := testLeaf_valid
  obtain ⟨_, _, _, _, hfr, htab₁, hhdr₁, hslots₁, _⟩ :=
    framedTriple_iff_realization.mp (minimapBuildLeaf_safe_and_ft hwf hv).2.2.2
  let f : Fin 2 → Fin 128 × Fin 64 := ![(64, 5), (65, 3)]
  let hb := leafBuildDict_valuesBounded (Finset.univ : Finset (Fin 2)) f
  let hd := leafBuildDict_dom_card (Finset.univ : Finset (Fin 2)) (Finset.card_fin 2) f
  let enc := Minimap.encode le_rfl testScheme (leafBuildDict (Finset.univ : Finset (Fin 2)) f) hb hd
  have hrep₁ := leafMinimapRep_of_header_and_slots (Finset.card_fin 2) hv.sub_valid.mm_w
    hv.sp_memBits hhdr₁ hslots₁
  have hord (r : Fin 2) :
      (Finset.univ : Finset (Fin 2)).orderEmbOfFin (Finset.card_fin 2) r = r :=
    (congrFun (Finset.orderEmbOfFin_unique (Finset.card_fin 2) (fun _ => Finset.mem_univ _)
      strictMono_id) r).symm
  have hhdr : enc.header.val ≠ 0 := by
    have heq : enc.header.val = (finFunctionFinEquiv fun r : Fin 2 => (Spillover.encode 2
        (leafQvFin (f ((Finset.univ : Finset (Fin 2)).orderEmbOfFin
          (Finset.card_fin 2) r)))).1).val +
        (Spillover.spillUniv (128 * 64) 2) ^ 2 *
          (Cslib.BitString.subsetEquiv 2 2 ⟨Finset.univ, Finset.card_fin 2⟩).val :=
      hrep₁.hdr_eq.symm.trans hhdr₁
    have h1 : (Spillover.encode 2 (leafQvFin (f 0))).1.val = 1 := by
      dsimp only [Spillover.encode]
      rw [testLeaf_memBits]
      decide
    rw [heq, finFunctionFinEquiv_apply, Fin.sum_univ_two, hord 0, h1, Fin.val_zero, pow_zero,
      Nat.mul_one]
    exact Nat.ne_of_gt (Nat.add_pos_left (Nat.add_pos_left Nat.one_pos _) _)
  have hslots : (enc.slots 0).val ≠ (enc.slots 1).val := fun heq => by
    have hs (r : Fin 2) := (hrep₁.slots_eq (DynamicMatching.matching testScheme Finset.univ
      (Finset.card_fin 2).le ⟨_, Finset.orderEmbOfFin_mem _ _ r⟩)).symm.trans (hslots₁ r)
    have hsame : ∀ b : Fin 2, (enc.slots b).val = (enc.slots 0).val :=
      Fin.forall_fin_two.mpr ⟨rfl, heq.symm⟩
    have h53 : (Spillover.encode 2 (leafQvFin (f ((Finset.univ : Finset (Fin 2)).orderEmbOfFin
        (Finset.card_fin 2) 0)))).2.val =
        (Spillover.encode 2 (leafQvFin (f ((Finset.univ : Finset (Fin 2)).orderEmbOfFin
          (Finset.card_fin 2) 1)))).2.val :=
      ((hsame _).symm.trans (hs 0)).symm.trans ((hsame _).symm.trans (hs 1))
    have hmod (x : Fin (128 * 64)) : (Spillover.encode 2 x).2.val = x.val % 2 ^ 12 := by
      dsimp only [Spillover.encode]
      rw [testLeaf_memBits]
    rw [hord 0, hord 1, hmod, hmod] at h53
    exact absurd h53 (by decide)
  exact ⟨⟨testLeafMem, 25⟩, 128, 64, testScheme, Finset.univ, f, hb, hd,
    Nat.lt_succ_self 11, testLeaf_spillUniv ▸ le_rfl, hfr, htab₁, hrep₁, hhdr, hslots⟩

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy

end
