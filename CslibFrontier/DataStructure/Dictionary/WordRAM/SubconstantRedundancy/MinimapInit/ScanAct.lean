/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.MinimapInit.ElemTab
import CslibFrontier.Computability.WordRAM.Realization.ForRange
import CslibFrontier.Computability.WordRAM.Realization.ForRangeFold
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Computability.WordRAM.Realization.Wire
import CslibFrontier.Tactic.StrideOmega.Facts

/-!
# Shared `Minimap` Active-Set Initialization and Circle-Scan Subroutines on the Word RAM

Intermediate Word-RAM realization step toward `#5349` ([LiLiangYuZhou2024];
[arXiv:2310.20536v1, §3.4, Lemma 3.7](https://arxiv.org/html/2310.20536v1#S3.SS4)), compiling
and verifying Stage 4a (`ScanAct`) of `MinimapInit` over `MinimapScanEnv`: clearing a `subTab` row
and active bitmask (`clearSubActProg`), marking active bins (`setActBinsProg`) and active subset
elements from `ElemTabRep` (`setActBallsProg`), and scanning a sampled `RoundPerm` circle in
sorted order (`scanCircleNextProg`). The remaining `MinimapInit` round-matching stages
and the full dynamic dictionary tree remain open under `#5349`; the `WordEncoding` wrapper,
validity bundle, and Word-RAM realizations here are original formalization infrastructure.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.MinimapScanEnv`: 20-word layout
  descriptor extending `MinimapElemEnv` with `schemeOff` and `actOff`.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.encMinimapScanEnv`: faithful
  20-word embedding for `WordEncoding MinimapScanEnv`.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.MinimapScanEnv.schemeEndBit`,
  `MinimapScanEnv.actEndBit`, `MinimapScanEnv.writeEndBit`, `MinimapScanEnv.endBit`,
  `MinimapScanEnv.writeRegion`: slice end-bit bounds and conservative writable word footprint.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.MinimapScanEnv.Valid`: parameter,
  bit-width, and slice-disjointness validity predicate extending `MinimapElemEnv.Valid`.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.ScanCircleState`,
  `scanCircleStepPure`, `scanCircleNextIdx`, `scanCircleNextProg`, `ScanCircleNextPre`:
  6-field circle-scan accumulator state, pure step, successor extractor, Word-RAM program, and
  precondition.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.clearSubActProg`, `ClearSubActPre`:
  parameter-free `subTab` row and active-ball bitmask clear program and precondition.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.setActBinsProg`, `SetActBinsPre`:
  parameter-free active-bin bitmask initialization program and precondition.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.setActBallsProg`, `SetActBallsPre`:
  parameter-free active-ball bitmask population program and precondition.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.MinimapScanEnv.Valid`
  (`subEntryBits_pos`, `subTab_hi_le_tables`): proves `1 ≤ subEntryBits` and places
  `subTab[subIdx]` within `[mmTabBitOff, mmTablesEndOff)`.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.writeBitsAt_region_step`:
  one-step `Memory.WellFormed` and `readBitsAt` transition for `writeBitsAt` inside `[lo, hi)`.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.scanCircleStepPure_nextZ_spec`,
  `scanCircleStepPure_spec`, `round_act_mem_iff`: pure circle-scan correctness matching
  `DynamicMatching.roundMatchOpt`.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.realizes_scanCircleNext`,
  `scanCircleNextProg_ft`, `clientState_scanCircleNextProg`: uniform `Realizes .exact`,
  `Memory.FramedTriple`, and read-only state certificates for `scanCircleNextProg`.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.realizes_clearSubAct`,
  `clearSubActProg_ft`: realization and framed triple for clearing `subTab[subIdx]` and
  `act[0..U')`.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.realizes_setActBins`,
  `setActBinsProg_ft`: realization and framed triple for setting active bins `act[U'..U'+n')`.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.realizes_setActBalls`,
  `setActBallsProg_ft`: realization and framed triple for setting active balls `act[0..U')` from
  `ElemTabRep`.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafMinimap
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafMinimapReplace
open Cslib.Tactic

/-! ### 1. Environment wrapper, validity, and shared bitstream step helpers -/

/-- Runtime descriptor extending `MinimapElemEnv` with pre-sampled scheme offset `schemeOff` and
scratch active-item bitmask offset `actOff` for Stage 4a (`ScanAct`). -/
structure MinimapScanEnv where
  /-- Element-table initialization environment (`18` words). -/
  elem : MinimapElemEnv
  /-- Bit offset of `uLeaf` pre-sampled `RoundPerm uLeaf nLeaf` tables (`idBits + 1` bits). -/
  schemeOff : ℕ
  /-- Bit offset of scratch `uLeaf + nLeaf` active-item bitmask (`1` bit/entry). -/
  actOff : ℕ
  deriving DecidableEq

/-- Faithful 20-word encoding of `MinimapScanEnv`. -/
word_enc_structure encMinimapScanEnv : MinimapScanEnv where
  elem : encMinimapElemEnv, schemeOff : wordWords, actOff : wordWords

instance : WordEncoding MinimapScanEnv := ⟨20, encMinimapScanEnv⟩

/-- End bit offset of the sampled `DynamicMatching.Scheme` slice. -/
@[expose] def MinimapScanEnv.schemeEndBit (env : MinimapScanEnv) : ℕ :=
  env.schemeOff +
    env.elem.base.ctx.env.uLeaf *
      (env.elem.base.ctx.env.uLeaf + env.elem.base.ctx.env.nLeaf) * (env.elem.idBits + 1)

/-- End bit offset of the scratch active-item bitmask `actTab`. -/
@[expose] def MinimapScanEnv.actEndBit (env : MinimapScanEnv) : ℕ :=
  env.actOff + (env.elem.base.ctx.env.uLeaf + env.elem.base.ctx.env.nLeaf)

/-- Conservative upper bit bound (`max env.elem.writeEndBit env.actEndBit`) covering Stage 4a
(`ScanAct`) and `subTab` initialization; a superset of the bits actually modified in `subTab` and
`[actOff, actEndBit)`. -/
@[expose] def MinimapScanEnv.writeEndBit (env : MinimapScanEnv) : ℕ :=
  max env.elem.writeEndBit env.actEndBit

/-- Highest bit offset touched (read or written, including `schemeSlice`) during Stage 4a. -/
@[expose] def MinimapScanEnv.endBit (env : MinimapScanEnv) : ℕ :=
  max env.schemeEndBit env.writeEndBit

/-- Conservative word footprint (`Set.Ico streamBase (streamBase + packedWords writeEndBit 1 w)`)
covering Stage 4a (`ScanAct`) and `subTab` initialization (a superset of the words actually written
in `subTab` and `[actOff, actEndBit)`). Bit-level `readBitsAt` invariance holds on any bit
interval disjoint from those written bits; word-level disjointness of `writeRegion` from
`schemeSlice` additionally requires `packedWords env.writeEndBit 1 w * w ≤ env.schemeOff`. -/
@[expose] def MinimapScanEnv.writeRegion (env : MinimapScanEnv) : Set ℕ :=
  Set.Ico env.elem.base.ctx.env.streamBase
    (env.elem.base.ctx.env.streamBase + packedWords env.writeEndBit 1 env.elem.base.ctx.env.w)

/-- Layout, parameter, bit-width, and slice-disjointness validity predicate extending
`MinimapElemEnv.Valid` for `ScanAct` and `subTab` initialization. -/
structure MinimapScanEnv.Valid (env : MinimapScanEnv) (X : ℕ) (frontier : ℕ) : Prop extends
    toElemValid : env.elem.Valid X frontier where
  /-- Key-ID universe `uLeaf` is `2 ^ idBits`. -/
  uLeaf_eq : env.elem.base.ctx.env.uLeaf = 2 ^ env.elem.idBits
  /-- `subTab` entry values `≤ nLeaf * nLeaf` fit strictly in `subEntryBits` bits. -/
  subEntry_lt_pow :
    env.elem.base.ctx.env.nLeaf * env.elem.base.ctx.env.nLeaf <
      2 ^ env.elem.base.ctx.env.subEntryBits
  /-- Sampled permutation entry width `idBits + 1` fits in a machine word. -/
  idBits_succ_le_w : env.elem.idBits + 1 ≤ env.elem.base.ctx.env.w
  /-- Lookup/transition/relocation tables and scratch `actTab` occupy disjoint bit intervals. -/
  tables_act_disjoint :
    DisjointIntervals env.elem.base.ctx.env.mmTabBitOff
      (mmTablesEndOff env.elem.base.ctx.env env.elem.base.ctx.layout) env.actOff env.actEndBit
  /-- Scratch `elemTab` and scratch `actTab` occupy disjoint bit intervals. -/
  elem_act_disjoint :
    DisjointIntervals env.elem.elemOff env.elem.elemEndBit env.actOff env.actEndBit
  /-- Total bit length (including `schemeSlice`) fits in a machine word. -/
  scanEndBit_fits : Fits env.elem.base.ctx.env.w env.endBit
  /-- Allocated bitstream words (including `schemeSlice`) lie strictly below `frontier`. -/
  scanFrontier_le :
    env.elem.base.ctx.env.streamBase + packedWords env.endBit 1 env.elem.base.ctx.env.w ≤ frontier

/-- Each `subTab` entry occupies at least one bit (`1 ≤ subEntryBits`). -/
theorem MinimapScanEnv.Valid.subEntryBits_pos {env : MinimapScanEnv} {X fr : ℕ}
    (hv : env.Valid X fr) : 1 ≤ env.elem.base.ctx.env.subEntryBits :=
  Nat.pos_of_ne_zero fun h0 =>
    Nat.not_lt_of_ge (Nat.one_mul 1 ▸ Nat.mul_le_mul hv.nLeaf_pos hv.nLeaf_pos) (by
      simpa only [h0, pow_zero] using hv.subEntry_lt_pow)

private theorem MinimapScanEnv.Valid.frontier_writeEnd {env : MinimapScanEnv} {X fr : ℕ}
    (hv : env.Valid X fr) :
    env.elem.base.ctx.env.streamBase + packedWords env.writeEndBit 1 env.elem.base.ctx.env.w ≤
      fr :=
  (Nat.add_le_add_left (BitPackedArray.packedWords_mono (le_max_right _ _) le_rfl) _).trans
    hv.scanFrontier_le

/-- Row `subIdx < chooseUn` of `subTab` lies within `[mmTabBitOff, mmTablesEndOff)`. -/
theorem MinimapScanEnv.Valid.subTab_hi_le_tables {env : MinimapScanEnv} {X fr subIdx : ℕ}
    (hv : env.Valid X fr) (hsub : subIdx < env.elem.base.chooseUn) :
    env.elem.base.ctx.env.mmTabBitOff ≤
      env.elem.base.ctx.env.subTabOff +
        subIdx * env.elem.base.ctx.env.uLeaf * env.elem.base.ctx.env.subEntryBits ∧
    env.elem.base.ctx.env.subTabOff +
      (subIdx + 1) * env.elem.base.ctx.env.uLeaf * env.elem.base.ctx.env.subEntryBits ≤
      mmTablesEndOff env.elem.base.ctx.env env.elem.base.ctx.layout := by
  have hle : (subIdx + 1) * env.elem.base.ctx.env.uLeaf * env.elem.base.ctx.env.subEntryBits ≤
      (env.elem.base.ctx.env.uLeaf.choose env.elem.base.ctx.env.nLeaf) *
        env.elem.base.ctx.env.uLeaf * env.elem.base.ctx.env.subEntryBits :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (hv.chooseUn_eq ▸ hsub))
  rw [hv.subTabOff_eq]
  exact ⟨(Nat.le_add_right _ _).trans (Nat.le_add_right _ _), (Nat.add_le_add_left hle _).trans
    (((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _))⟩

private theorem MinimapScanEnv.Valid.subTab_writeEnd {env : MinimapScanEnv} {X fr subIdx : ℕ}
    (hv : env.Valid X fr) (hsub : subIdx < env.elem.base.chooseUn) :
    env.elem.base.ctx.env.subTabOff +
      (subIdx + 1) * env.elem.base.ctx.env.uLeaf * env.elem.base.ctx.env.subEntryBits ≤
      env.writeEndBit :=
  (hv.subTab_hi_le_tables hsub).2.trans
    (((Nat.le_max_left _ _).trans (Nat.le_max_left _ _)).trans (Nat.le_max_left _ _))

private theorem MinimapScanEnv.Valid.bit1Access_ok {env : MinimapScanEnv} {X off idx : ℕ}
    {s : Memory.State} (hv : env.Valid X s.frontier) (hpos : off + idx < env.endBit) :
    Fits env.elem.base.ctx.env.w (off + idx) ∧ Fits env.elem.base.ctx.env.w 1 ∧
    BitAccessPre env.elem.base.ctx.env.w
      ⟨env.elem.base.ctx.env.streamBase, off + idx, 1, env.elem.base.ctx.env.w⟩ s :=
  ⟨hpos.trans hv.scanEndBit_fits, Nat.one_lt_two_pow (Nat.ne_of_gt hv.w_pos),
    ⟨env.endBit, rfl, hv.w_pos, hv.w_pos, hpos, hv.scanFrontier_le⟩⟩

private theorem MinimapScanEnv.Valid.stridedAccess_ok {env : MinimapScanEnv}
    {X off i stride j width : ℕ} {s : Memory.State} (hv : env.Valid X s.frontier)
    (hi : Fits env.elem.base.ctx.env.w i) (hs : Fits env.elem.base.ctx.env.w stride)
    (hw_pos : 0 < width) (hkw : width ≤ env.elem.base.ctx.env.w)
    (hpos : off + (i * stride + j) * width < env.endBit) :
    Fits env.elem.base.ctx.env.w i ∧ Fits env.elem.base.ctx.env.w stride ∧
    Fits env.elem.base.ctx.env.w (i * stride + j) ∧ Fits env.elem.base.ctx.env.w width ∧
    Fits env.elem.base.ctx.env.w (off + (i * stride + j) * width) ∧
    BitAccessPre env.elem.base.ctx.env.w
      ⟨env.elem.base.ctx.env.streamBase, off + (i * stride + j) * width, width,
        env.elem.base.ctx.env.w⟩ s := by
  have hlt : off + (i * stride + j) * width < 2 ^ env.elem.base.ctx.env.w :=
    hpos.trans hv.scanEndBit_fits
  exact ⟨hi, hs, (Nat.le_mul_of_pos_right _ hw_pos).trans_lt ((Nat.le_add_left _ off).trans_lt hlt),
    hkw.trans_lt Nat.lt_two_pow_self, hlt,
    ⟨env.endBit, rfl, hv.w_pos, hkw, hpos, hv.scanFrontier_le⟩⟩

/-- One-step `Memory.WellFormed` and `readBitsAt` transition for `writeBitsAt` inside `[lo, hi)`. -/
theorem writeBitsAt_region_step (base w : ℕ) {s : Memory.State}
    (hw : 0 < w) (hwf : Memory.WellFormed w s)
    {lo hi bitPos width val : ℕ} (hkw : width ≤ w)
    (hlo : lo ≤ bitPos) (hhi : bitPos + width ≤ hi) :
    let t : Memory.State :=
      { mem := writeBitsAt base bitPos width w s.mem val, frontier := s.frontier }
    Memory.WellFormed w t ∧ t.frontier = s.frontier ∧
    (val < 2 ^ width → readBitsAt base bitPos width w t.mem = val) ∧
    (∀ bp len, (bp + len ≤ bitPos ∨ bitPos + width ≤ bp) →
      readBitsAt base bp len w t.mem = readBitsAt base bp len w s.mem) ∧
    (∀ bp len, (bp + len ≤ lo ∨ hi ≤ bp) →
      readBitsAt base bp len w t.mem = readBitsAt base bp len w s.mem) :=
  ⟨hwf.writeBitsAt hkw val, rfl,
    fun hval => readBitsAt_writeBitsAt_self _ _ _ _ _ hval,
    fun _ _ h => readBitsAt_writeBitsAt_of_disjoint hw (by omega) s.mem val,
    fun _ _ h => readBitsAt_writeBitsAt_of_disjoint hw (by omega) s.mem val⟩

private theorem writeBitsAt_scan_region_ft {env : MinimapScanEnv} {X lo hi bitPos width val : ℕ}
    {s : Memory.State} (hv : env.Valid X s.frontier)
    (hwf : Memory.WellFormed env.elem.base.ctx.env.w s)
    (hkw : width ≤ env.elem.base.ctx.env.w) (hlo : lo ≤ bitPos) (hhi : bitPos + width ≤ hi)
    (hpos : bitPos < env.writeEndBit) (hval : val < 2 ^ width) :
    Memory.FramedTriple env.elem.base.ctx.env.w s
      (writeBitsAtGenProg
        (⟨env.elem.base.ctx.env.streamBase, bitPos, width, env.elem.base.ctx.env.w⟩, val))
      4 env.writeRegion fun _ t =>
      Memory.WellFormed env.elem.base.ctx.env.w t ∧ t.frontier = s.frontier ∧
      readBitsAt env.elem.base.ctx.env.streamBase bitPos width env.elem.base.ctx.env.w t.mem =
        val ∧
      (∀ bp len, (bp + len ≤ bitPos ∨ bitPos + width ≤ bp) →
        readBitsAt env.elem.base.ctx.env.streamBase bp len env.elem.base.ctx.env.w t.mem =
          readBitsAt env.elem.base.ctx.env.streamBase bp len env.elem.base.ctx.env.w s.mem) ∧
      (∀ bp len, (bp + len ≤ lo ∨ hi ≤ bp) →
        readBitsAt env.elem.base.ctx.env.streamBase bp len env.elem.base.ctx.env.w t.mem =
          readBitsAt env.elem.base.ctx.env.streamBase bp len env.elem.base.ctx.env.w s.mem) := by
  refine (writeBitsAtGenProg_framedTriple_unit hkw hpos hwf hv.frontier_writeEnd).mono le_rfl
    fun _ _ ⟨_, ht⟩ => ?_
  have hr := writeBitsAt_region_step env.elem.base.ctx.env.streamBase env.elem.base.ctx.env.w
    hv.w_pos hwf hkw hlo hhi (val := val)
  exact ht ▸ ⟨hr.1, hr.2.1, hr.2.2.1 hval, hr.2.2.2.1, hr.2.2.2.2⟩

private theorem encScan_mm (e : MinimapScanEnv) (k : Fin 9) :
    WordEncoding.encode e (Fin.castAdd 11 k) = encMinimapEnv e.elem.base.ctx.env k :=
  (encMinimapScanEnv_elem e _).trans ((encMinimapElemEnv_base e.elem _).trans
    ((encMinimapInitEnv_ctx e.elem.base _).trans (encMinimapTablesCtx_env e.elem.base.ctx k)))

private abbrev mmW (k : Fin 9) {f : MinimapEnv → ℕ} (h : ∀ e, encMinimapEnv e k = f e) :
    Wire (fun e : MinimapScanEnv => f e.elem.base.ctx.env) :=
  ⟨fun _ => Fin.castAdd 11 k, fun e _ => (encScan_mm e k ▸ (h _).symm)⟩
private abbrev wScanId : Wire (fun e : MinimapScanEnv => e.elem.idBits) :=
  ⟨fun _ => Fin.castAdd 1 (Fin.castAdd 1 (Fin.castAdd 1 (Fin.natAdd 16 (0 : Fin 1)))), fun e _ =>
    ((encMinimapScanEnv_elem e _).trans (encMinimapElemEnv_idBits e.elem 0)).symm⟩
private abbrev wScanAct : Wire MinimapScanEnv.actOff :=
  ⟨_, fun e j => (encMinimapScanEnv_actOff e j).symm⟩

private theorem realizes_bitAccess {ε α : Type} [WordEncoding ε] [WordEncoding α]
    {base pos width wb : ε → ℕ} (wB : Wire base) (wP : Wire pos) (wK : Wire width) (wW : Wire wb)
    {p : BitAccess → Memory.Prog α} {safe : ℕ → BitAccess → Memory.State → Prop}
    (hp : Realizes .exact p WordEncoding.encode WordEncoding.encode safe (fun _ _ => 0)) :
    Realizes .exact (fun e => p ⟨base e, pos e, width e, wb e⟩)
      WordEncoding.encode WordEncoding.encode
      (fun w e s => safe w ⟨base e, pos e, width e, wb e⟩ s) (fun _ _ => 0) :=
  hp.reindex _ WordEncoding.encode
    (fun | ⟨0, _⟩ => wB.ix 0 | ⟨1, _⟩ => wP.ix 0 | ⟨2, _⟩ => wK.ix 0 | ⟨3, _⟩ => wW.ix 0)
    fun e => fun
      | ⟨0, _⟩ => wB.encode_eq e 0 | ⟨1, _⟩ => wP.encode_eq e 0
      | ⟨2, _⟩ => wK.encode_eq e 0 | ⟨3, _⟩ => wW.encode_eq e 0

private theorem bindPure {ε β α : Type} [WordEncoding ε] [WordEncoding β] [WordEncoding α]
    {f : ε → β} {safeP : ℕ → ε → Memory.State → Prop}
    (hP : Realizes .exact (fun e => (pure (f e) : Memory.Prog β))
      WordEncoding.encode WordEncoding.encode safeP (fun _ _ => 0))
    {q : ε × β → Memory.Prog α} {safeQ : ℕ → ε × β → Memory.State → Prop}
    (hQ : Realizes .exact q WordEncoding.encode WordEncoding.encode safeQ (fun _ _ => 0)) :
    Realizes .exact (fun e => q (e, f e)) WordEncoding.encode WordEncoding.encode
      (fun w e s => safeP w e s ∧ safeQ w (e, f e) s) (fun _ _ => 0) :=
  (hP.bind₀_of_run hQ (fun e _ => f e) (fun _ s => s) (fun _ _ => rfl) (fun _ _ => rfl)).congr
    fun _ => rfl

private theorem realizes_bit1Access {ε α : Type} [WordEncoding ε] [WordEncoding α]
    {base off idx wb : ε → ℕ} (wB : Wire base) (wO : Wire off) (wI : Wire idx) (wW : Wire wb)
    {p : BitAccess → Memory.Prog α} {safe : ℕ → BitAccess → Memory.State → Prop}
    (hp : Realizes .exact p WordEncoding.encode WordEncoding.encode safe (fun _ _ => 0)) :
    Realizes .exact (fun e => p ⟨base e, off e + idx e, 1, wb e⟩)
      WordEncoding.encode WordEncoding.encode
      (fun w e s => Fits w (off e + idx e) ∧ Fits w 1 ∧ safe w ⟨base e, off e + idx e, 1, wb e⟩ s)
      (fun _ _ => 0) :=
  bindPure (Wire.pureAdd wO wI) (bindPure (Wire.pureConst 1)
    (realizes_bitAccess wB.liftFst.liftFst Wire.fst.projSnd Wire.snd wW.liftFst.liftFst hp))

private theorem realizes_stridedAccess {ε α : Type} [WordEncoding ε] [WordEncoding α]
    {base off i stride j width wb : ε → ℕ}
    (wB : Wire base) (wO : Wire off) (wI : Wire i) (wS : Wire stride) (wJ : Wire j)
    (wK : Wire width) (wW : Wire wb)
    {p : BitAccess → Memory.Prog α} {safe : ℕ → BitAccess → Memory.State → Prop}
    (hp : Realizes .exact p WordEncoding.encode WordEncoding.encode safe (fun _ _ => 0)) :
    Realizes .exact (fun e => p ⟨base e, off e + (i e * stride e + j e) * width e, width e, wb e⟩)
      WordEncoding.encode WordEncoding.encode
      (fun w e s => Fits w (i e) ∧ Fits w (stride e) ∧ Fits w (i e * stride e + j e) ∧
        Fits w (width e) ∧ Fits w (off e + (i e * stride e + j e) * width e) ∧
        safe w ⟨base e, off e + (i e * stride e + j e) * width e, width e, wb e⟩ s)
      (fun _ _ => 0) :=
  ((bindPure (Wire.pureMulAdd wI wS wJ)
      (bindPure (Wire.pureMulAdd Wire.snd wK.liftFst wO.liftFst)
        (realizes_bitAccess wB.liftFst.liftFst Wire.snd wK.liftFst.liftFst wW.liftFst.liftFst
          hp))).congr fun _ => congrArg p (congrArg (BitAccess.mk _ · _ _) (Nat.add_comm _ _)))
    |>.consequence_valid fun _ e _ _ _ _ ⟨h1, h2, h3, h4, h5, h6⟩ =>
      ⟨⟨h1, h2, h3⟩, ⟨h3, h4, Nat.add_comm (off e) _ ▸ h5⟩, Nat.add_comm (off e) _ ▸ h6⟩

/-! ### 2. Pure and Word-RAM circular successor scan (`scanCircleNextProg`) -/

/-- Six-word accumulator state for the circular successor scan on `[0, N)`. -/
structure ScanCircleState where
  /-- Current item index `z` (`0 ≤ z ≤ N`). -/
  z : ℕ
  /-- Flag `1` iff at least one active item `z₀ < z` satisfies `perm z₀ > pa`. -/
  fg : ℕ
  /-- Minimum `perm z₀` among active items with `perm z₀ > pa` (initialized to `N`). -/
  mgp : ℕ
  /-- Item index `z₀` achieving `mgp`. -/
  mgz : ℕ
  /-- Global minimum `perm z₀` among all active items (initialized to `N`). -/
  map_ : ℕ
  /-- Item index `z₀` achieving `map_`. -/
  maz : ℕ
  deriving DecidableEq

private abbrev ScanStateTuple := ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)

private abbrev ScanCircleState.toTuple (s : ScanCircleState) : ScanStateTuple :=
  (((s.z, s.fg), (s.mgp, s.mgz)), (s.map_, s.maz))

private def encScanCircleState : ScanCircleState ↪ (Fin 6 → ℕ) :=
  ⟨fun s => WordEncoding.encode s.toTuple, fun ⟨_, _, _, _, _, _⟩ ⟨_, _, _, _, _, _⟩ h => by
    have := WordEncoding.encode.injective h
    simp only [ScanCircleState.toTuple, Prod.mk.injEq] at this
    rcases this with ⟨⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩, ⟨rfl, rfl⟩⟩
    rfl⟩

private instance : WordEncoding ScanCircleState := ⟨6, encScanCircleState⟩
private abbrev wToSS : Wire (fun t : ScanStateTuple =>
    ScanCircleState.mk t.1.1.1 t.1.1.2 t.1.2.1 t.1.2.2 t.2.1 t.2.2) := ⟨id, fun _ _ => rfl⟩
private abbrev wFromSS : Wire ScanCircleState.toTuple := ⟨id, fun _ _ => rfl⟩

private theorem pureScanState {ε : Type} [WordEncoding ε] {z fg mgp mgz map_ maz : ε → ℕ}
    (w0 : Wire z) (w1 : Wire fg) (w2 : Wire mgp) (w3 : Wire mgz) (w4 : Wire map_)
    (w5 : Wire maz) :
    Realizes .exact
      (fun e => (pure (ScanCircleState.mk (z e) (fg e) (mgp e) (mgz e) (map_ e) (maz e)) :
        Memory.Prog ScanCircleState))
      WordEncoding.encode WordEncoding.encode (fun _ _ _ => True) (fun _ _ => 0) :=
  (wToSS.comp (((w0.prod w1).prod (w2.prod w3)).prod (w4.prod w5))).pureWire

/-- Extracts the next clockwise item index `mgz` (when `fg = 1`) or `maz` from
`ScanCircleState`. -/
abbrev scanCircleNextIdx (out : ScanCircleState) : ℕ :=
  if out.fg = 1 then out.mgz else out.maz

private abbrev ScanCircleEnv := ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ)

private abbrev MinimapScanEnv.toScanCircleEnv (env : MinimapScanEnv) : ScanCircleEnv :=
  (((env.elem.base.ctx.env.w, env.elem.base.ctx.env.streamBase),
    (env.elem.base.ctx.env.uLeaf, env.elem.base.ctx.env.nLeaf)),
    ((env.elem.idBits, env.schemeOff), env.actOff))

private abbrev wScanToSE : Wire MinimapScanEnv.toScanCircleEnv :=
  (((mmW 0 encMinimapEnv_coord_0).prod (mmW 1 encMinimapEnv_coord_1)).prod
    ((mmW 2 encMinimapEnv_coord_2).prod (mmW 3 encMinimapEnv_coord_3))).prod
  ((wScanId.prod ⟨_, fun e j => (encMinimapScanEnv_schemeOff e j).symm⟩).prod wScanAct)

/-- Pure accumulator step tracking both the minimal active element with `perm z > pa` and the
global minimal active element on `[0, N)`. -/
@[expose] def scanCircleStepPure (act perm : ℕ → ℕ) (pa : ℕ) :
    ScanCircleState → ScanCircleState
  | ⟨z, fg, mgp, mgz, map_, maz⟩ =>
    if act z = 1 then
      let pz := perm z
      let fg' := if pa < pz ∧ pz < mgp then 1 else fg
      let mgp' := if pa < pz ∧ pz < mgp then pz else mgp
      let mgz' := if pa < pz ∧ pz < mgp then z else mgz
      let map' := if pz < map_ then pz else map_
      let maz' := if pz < map_ then z else maz
      ⟨z + 1, fg', mgp', mgz', map', maz'⟩
    else
      ⟨z + 1, fg, mgp, mgz, map_, maz⟩

private def ScanCirclePureInv (act perm : ℕ → ℕ) (pa N k : ℕ) : ScanCircleState → Prop
  | ⟨z, fg, mgp, mgz, map_, maz⟩ =>
    z = k ∧
    ((fg = 0 ∧ mgp = N ∧ ∀ z₀ < k, act z₀ = 1 → perm z₀ ≤ pa) ∨
      (fg = 1 ∧ mgz < k ∧ act mgz = 1 ∧ perm mgz = mgp ∧ pa < mgp ∧ mgp < N ∧
        ∀ z₀ < k, act z₀ = 1 → pa < perm z₀ → mgp ≤ perm z₀)) ∧
    (((∀ z₀ < k, act z₀ ≠ 1) ∧ map_ = N) ∨
      (maz < k ∧ act maz = 1 ∧ perm maz = map_ ∧ map_ < N ∧
        ∀ z₀ < k, act z₀ = 1 → map_ ≤ perm z₀))

private theorem scanCirclePureInv_step {act perm : ℕ → ℕ} {pa N k : ℕ}
    (hk : k < N) (hperm : ∀ z₀ < N, perm z₀ < N)
    {st : ScanCircleState} (hinv : ScanCirclePureInv act perm pa N k st) :
    ScanCirclePureInv act perm pa N (k + 1) (scanCircleStepPure act perm pa st) := by
  rcases st with ⟨z, fg, mgp, mgz, map_, maz⟩
  obtain ⟨hz, hgt, hall⟩ := hinv
  subst z
  have hpk := hperm k hk
  have ext {P : ℕ → Prop} (h1 : ∀ z₀ < k, P z₀) (h2 : P k) : ∀ z₀ < k + 1, P z₀ :=
    fun z₀ hz₀ => (eq_or_lt_of_le (Nat.lt_succ_iff.mp hz₀)).elim (· ▸ h2) (h1 z₀)
  dsimp only [scanCircleStepPure, ScanCirclePureInv]
  by_cases ha : act k = 1
  · simp only [ha, ↓reduceIte]
    refine ⟨trivial, ?_, ?_⟩
    · by_cases hc : pa < perm k ∧ perm k < mgp
      · simp only [hc, and_self, ↓reduceIte]
        exact .inr ⟨trivial, Nat.lt_succ_self k, ha, trivial, trivial, hpk,
          ext (fun z₀ hz₀ ha₀ hp₀ => hgt.elim
            (fun h => absurd hp₀ (Nat.not_lt.mpr (h.2.2 z₀ hz₀ ha₀)))
            fun h => hc.2.le.trans (h.2.2.2.2.2.2 z₀ hz₀ ha₀ hp₀)) fun _ _ => le_rfl⟩
      · simp only [hc, ↓reduceIte]
        exact hgt.imp (fun ⟨h1, h2, h3⟩ => ⟨h1, h2, ext h3 fun _ => by omega⟩)
          fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ =>
            ⟨h1, Nat.lt_succ_of_lt h2, h3, h4, h5, h6, ext h7 fun _ _ => by omega⟩
    · by_cases hc : perm k < map_
      · simp only [hc, ↓reduceIte]
        exact .inr ⟨Nat.lt_succ_self k, ha, trivial, hpk, ext (fun z₀ hz₀ ha₀ =>
          hall.elim (fun h => absurd ha₀ (h.1 z₀ hz₀)) fun h =>
            hc.le.trans (h.2.2.2.2 z₀ hz₀ ha₀)) fun _ => le_rfl⟩
      · simp only [hc, ↓reduceIte]
        exact .inr (hall.elim (fun h => by omega) fun ⟨h1, h2, h3, h4, h5⟩ =>
          ⟨Nat.lt_succ_of_lt h1, h2, h3, h4, ext h5 fun _ => by omega⟩)
  · simp only [ha, ↓reduceIte]
    exact ⟨trivial, hgt.imp (fun ⟨h1, h2, h3⟩ => ⟨h1, h2, ext h3 fun h => absurd h ha⟩)
        (fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ =>
          ⟨h1, Nat.lt_succ_of_lt h2, h3, h4, h5, h6, ext h7 fun h => absurd h ha⟩),
      hall.imp (fun ⟨h1, h2⟩ => ⟨ext h1 ha, h2⟩) fun ⟨h1, h2, h3, h4, h5⟩ =>
        ⟨Nat.lt_succ_of_lt h1, h2, h3, h4, ext h5 fun h => absurd h ha⟩⟩

private theorem scanCirclePureInv_iter (act perm : ℕ → ℕ) (pa N : ℕ)
    (hperm : ∀ z₀ < N, perm z₀ < N) :
    ∀ k ≤ N, ScanCirclePureInv act perm pa N k
      ((scanCircleStepPure act perm pa)^[k] ⟨0, 0, N, 0, N, 0⟩)
  | 0, _ => by simp [ScanCirclePureInv]
  | k + 1, hk => by
    rw [Function.iterate_succ_apply']
    exact scanCirclePureInv_step hk hperm (scanCirclePureInv_iter act perm pa N hperm k (by omega))

private theorem scanCircle_mem_iff {U' n' : ℕ} (A : Finset (Fin U')) (B : Finset (Fin n'))
    {act : ℕ → ℕ}
    (hact : ∀ z : Fin (U' + n'), act z.val = 1 ↔
      (if h : z.val < U' then (⟨z.val, h⟩ : Fin U') ∈ A else ⟨z.val - U', by omega⟩ ∈ B))
    (z : Fin (U' + n')) :
    ((∃ a' ∈ A, z = Fin.castAdd n' a') ∨ (∃ b' ∈ B, z = Fin.natAdd U' b')) ↔ act z.val = 1 := by
  rw [hact z]
  cases z using Fin.addCases with
  | left a =>
    simp only [Fin.val_castAdd, a.isLt, ↓reduceDIte, Fin.eta]
    exact ⟨fun h => h.elim
      (fun ⟨a', ha, heq⟩ => (Fin.ext (congrArg Fin.val heq).symm : a' = a) ▸ ha)
      fun ⟨b', _, heq⟩ => absurd (congrArg Fin.val heq)
        (Nat.ne_of_lt (a.isLt.trans_le (Nat.le_add_right U' b'.val))), fun ha => .inl ⟨a, ha, rfl⟩⟩
  | right b =>
    simp only [Fin.val_natAdd, Nat.not_lt.mpr (Nat.le_add_right U' b.val), ↓reduceDIte,
      Nat.add_sub_cancel_left, Fin.eta]
    exact ⟨fun h => h.elim (fun ⟨a', _, heq⟩ => absurd (congrArg Fin.val heq)
        (Nat.ne_of_gt (a'.isLt.trans_le (Nat.le_add_right U' b.val))))
      fun ⟨_, hb, heq⟩ => Fin.ext (Nat.add_left_cancel (congrArg Fin.val heq)).symm ▸ hb,
      fun hb => .inr ⟨b, hb, rfl⟩⟩

/-- Output index `nextZ` from `N = U' + n'` steps of `scanCircleStepPure` is an active element
satisfying the circular-successor minimality condition around `π (Fin.castAdd n' a)`. -/
theorem scanCircleStepPure_nextZ_spec {U' n' : ℕ} (π : DynamicMatching.RoundPerm U' n')
    (A : Finset (Fin U')) (B : Finset (Fin n')) (a : Fin U') (ha : a ∈ A)
    (act perm : ℕ → ℕ)
    (hact : ∀ z : Fin (U' + n'), act z.val = 1 ↔
      (if h : z.val < U' then (⟨z.val, h⟩ : Fin U') ∈ A else ⟨z.val - U', by omega⟩ ∈ B))
    (hperm : ∀ z : Fin (U' + n'), perm z.val = (π z).val) :
    let N := U' + n'
    let pa := (π (Fin.castAdd n' a)).val
    let out := (scanCircleStepPure act perm pa)^[N] ⟨0, 0, N, 0, N, 0⟩
    let nextZ := scanCircleNextIdx out
    ∃ hlt : nextZ < N,
      let nz : Fin (U' + n') := ⟨nextZ, hlt⟩
      ((∃ a' ∈ A, nz = Fin.castAdd n' a') ∨ (∃ b' ∈ B, nz = Fin.natAdd U' b')) ∧
      ((π (Fin.castAdd n' a) < π nz ∧
          ∀ z : Fin (U' + n'),
            ((∃ a' ∈ A, z = Fin.castAdd n' a') ∨ (∃ b' ∈ B, z = Fin.natAdd U' b')) →
            π (Fin.castAdd n' a) < π z → π nz ≤ π z) ∨
        ((∀ z : Fin (U' + n'),
            ((∃ a' ∈ A, z = Fin.castAdd n' a') ∨ (∃ b' ∈ B, z = Fin.natAdd U' b')) →
            π z ≤ π (Fin.castAdd n' a)) ∧
          ∀ z : Fin (U' + n'),
            ((∃ a' ∈ A, z = Fin.castAdd n' a') ∨ (∃ b' ∈ B, z = Fin.natAdd U' b')) →
            π nz ≤ π z)) := by
  intro N pa out nextZ
  have hinv : ScanCirclePureInv act perm pa N N out := scanCirclePureInv_iter act perm pa N
    (fun z₀ hz₀ => hperm ⟨z₀, hz₀⟩ ▸ (π ⟨z₀, hz₀⟩).isLt) N le_rfl
  rcases h_out : out with ⟨z, fg, mgp, mgz, map_, maz⟩
  obtain ⟨_, hgt, hall⟩ := h_out ▸ hinv
  have hmem := scanCircle_mem_iff A B hact
  rcases hall with ⟨hnone, _⟩ | ⟨hmaz, hamaz, hpm, _, hmin_all⟩
  · exact absurd ((hact (Fin.castAdd n' a)).mpr (by simp [a.isLt, ha]))
      (hnone a.val (Nat.lt_of_lt_of_le a.isLt (Nat.le_add_right _ _)))
  rcases hgt with ⟨hfg, _, hle⟩ | ⟨hfg, hmgz, hamgz, hpm', hpa, _, hmin_gt⟩
  · simp only [nextZ, h_out, hfg]
    exact ⟨hmaz, (hmem ⟨maz, hmaz⟩).mpr hamaz, .inr
      ⟨fun w hw => Fin.le_def.mpr (hperm w ▸ hle w.val w.isLt ((hmem w).mp hw)),
        fun w hw => Fin.le_def.mpr (hperm ⟨maz, hmaz⟩ ▸ hperm w ▸ hpm ▸
          hmin_all w.val w.isLt ((hmem w).mp hw))⟩⟩
  · simp only [nextZ, h_out, hfg]
    exact ⟨hmgz, (hmem ⟨mgz, hmgz⟩).mpr hamgz, .inl
      ⟨Fin.lt_def.mpr (hperm ⟨mgz, hmgz⟩ ▸ hpm' ▸ hpa), fun w hw hlt =>
        Fin.le_def.mpr (hperm ⟨mgz, hmgz⟩ ▸ hperm w ▸ hpm' ▸
          hmin_gt w.val w.isLt ((hmem w).mp hw) (hperm w ▸ Fin.lt_def.mp hlt))⟩⟩

/-- Exact correspondence between the pure circular-scan successor `nextZ` and
`DynamicMatching.roundMatchOpt π A B a`. -/
theorem scanCircleStepPure_spec {U' n' : ℕ} (π : DynamicMatching.RoundPerm U' n')
    (A : Finset (Fin U')) (B : Finset (Fin n')) (a : Fin U') (ha : a ∈ A)
    (act perm : ℕ → ℕ)
    (hact : ∀ z : Fin (U' + n'), act z.val = 1 ↔
      (if h : z.val < U' then (⟨z.val, h⟩ : Fin U') ∈ A else ⟨z.val - U', by omega⟩ ∈ B))
    (hperm : ∀ z : Fin (U' + n'), perm z.val = (π z).val) :
    let N := U' + n'
    let pa := (π (Fin.castAdd n' a)).val
    let out := (scanCircleStepPure act perm pa)^[N] ⟨0, 0, N, 0, N, 0⟩
    let nextZ := scanCircleNextIdx out
    (if h : U' ≤ nextZ then some (⟨nextZ - U', by
      have : nextZ < N := (scanCircleStepPure_nextZ_spec π A B a ha act perm hact hperm).1
      omega⟩ : Fin n') else none) = DynamicMatching.roundMatchOpt π A B a := by
  intro N pa out nextZ
  obtain ⟨hlt, hact_nz, hcw⟩ := scanCircleStepPure_nextZ_spec π A B a ha act perm hact hperm
  have hlt' : nextZ < U' + n' := hlt
  set nz : Fin (U' + n') := ⟨nextZ, hlt⟩
  ext b
  rw [DynamicMatching.roundMatchOpt_eq_some_iff]
  refine ⟨fun hif => ?_, fun ⟨_, hbB, hcw_b⟩ => ?_⟩
  · split_ifs at hif with hge
    cases Option.some.inj hif
    refine ⟨ha, hact_nz.elim
      (fun ⟨a', _, heq⟩ => absurd (congrArg Fin.val heq) (Nat.ne_of_gt (a'.isLt.trans_le hge)))
      fun ⟨b', hb', heq⟩ => (Fin.ext (Nat.eq_sub_of_add_eq' (congrArg Fin.val heq).symm) :
        b' = ⟨nextZ - U', by omega⟩) ▸ hb',
      (Fin.ext (Nat.add_sub_of_le hge).symm :
        nz = Fin.natAdd U' ⟨nextZ - U', by omega⟩).symm ▸ hcw⟩
  · have hbin : (∃ a' ∈ A, Fin.natAdd U' b = Fin.castAdd n' a') ∨
        (∃ b' ∈ B, Fin.natAdd U' b = Fin.natAdd U' b') := .inr ⟨b, hbB, rfl⟩
    have hp_eq : π nz = π (Fin.natAdd U' b) := by
      rcases hcw with ⟨h1, m1⟩ | ⟨M1, m1⟩ <;> rcases hcw_b with ⟨h2, m2⟩ | ⟨M2, m2⟩
      · exact le_antisymm (m1 _ hbin h2) (m2 _ hact_nz h1)
      · exact absurd h1 (not_lt_of_ge (M2 nz hact_nz))
      · exact absurd h2 (not_lt_of_ge (M1 _ hbin))
      · exact le_antisymm (m1 _ hbin) (m2 _ hact_nz)
    have hnz_val : nextZ = U' + b.val := congrArg Fin.val (π.injective hp_eq)
    rw [dite_eq_left (hnz_val ▸ Nat.le_add_right U' b.val)]
    exact congrArg some (Fin.ext (by simp only [hnz_val, Nat.add_sub_cancel_left]))

/-- Translates bit-level active ball/bin tables at `actOff` into the Finset membership predicate
required by `scanCircleStepPure_nextZ_spec` and `scanCircleStepPure_spec`. -/
theorem round_act_mem_iff {U' n' : ℕ} (A : Finset (Fin U')) (B : Finset (Fin n'))
    {mem : ℕ → ℕ} {actOff w streamBase : ℕ}
    (hA : ∀ u : Fin U', readBitsAt streamBase (actOff + u.val) 1 w mem = if u ∈ A then 1 else 0)
    (hB : ∀ b : Fin n',
      readBitsAt streamBase (actOff + U' + b.val) 1 w mem = if b ∈ B then 1 else 0)
    (z : Fin (U' + n')) :
    readBitsAt streamBase (actOff + z.val) 1 w mem = 1 ↔
      (if h : z.val < U' then (⟨z.val, h⟩ : Fin U') ∈ A else ⟨z.val - U', by omega⟩ ∈ B) := by
  cases z using Fin.addCases with
  | left a =>
    simp only [Fin.val_castAdd, a.isLt, ↓reduceDIte, Fin.eta, hA a]
    split_ifs with h <;> simp [h]
  | right b =>
    simp only [Fin.val_natAdd, Nat.not_lt.mpr (Nat.le_add_right U' b.val), ↓reduceDIte,
      Nat.add_sub_cancel_left, Fin.eta, ← Nat.add_assoc, hB b]
    split_ifs with h <;> simp [h]

private def scanCircleBodyProg :
    ((ScanCircleEnv × (ℕ × ℕ)) × ℕ) × ScanCircleState → Memory.Prog ScanCircleState
  | ((((((w, streamBase), (uLeaf, nLeaf)), ((idBits, schemeOff), actOff)), roundIdx, pa), z),
      ⟨_, fg, mgp, mgz, map_, maz⟩) => do
    let actZ ← readBitsAtGenProg ⟨streamBase, actOff + z, 1, w⟩
    if actZ = 1 then do
      let pz ← readBitsAtGenProg
        ⟨streamBase, schemeOff + (roundIdx * (uLeaf + nLeaf) + z) * (idBits + 1), idBits + 1, w⟩
      if pa < pz ∧ pz < mgp then
        if pz < map_ then pure ⟨z + 1, 1, pz, z, pz, z⟩
        else pure ⟨z + 1, 1, pz, z, map_, maz⟩
      else
        if pz < map_ then pure ⟨z + 1, fg, mgp, mgz, pz, z⟩
        else pure ⟨z + 1, fg, mgp, mgz, map_, maz⟩
    else pure ⟨z + 1, fg, mgp, mgz, map_, maz⟩

private def ScanCircleBodyPre (w : ℕ) :
    ((ScanCircleEnv × (ℕ × ℕ)) × ℕ) × ScanCircleState → Memory.State → Prop
  | (((se, roundIdx, pa), z), ⟨_, fg, mgp, mgz, map_, maz⟩), s =>
    ∃ (env : MinimapScanEnv) (X : ℕ), env.toScanCircleEnv = se ∧
      env.elem.base.ctx.env.w = w ∧ env.Valid X s.frontier ∧
      roundIdx < se.1.2.1 ∧ pa < se.1.2.1 + se.1.2.2 ∧ z < se.1.2.1 + se.1.2.2 ∧
      fg ≤ 1 ∧ mgp ≤ se.1.2.1 + se.1.2.2 ∧ mgz ≤ se.1.2.1 + se.1.2.2 ∧
      map_ ≤ se.1.2.1 + se.1.2.2 ∧ maz ≤ se.1.2.1 + se.1.2.2

private theorem scanCircleLoop_step_bd {roundIdx k : ℕ} {env : MinimapScanEnv}
    (hrnd : roundIdx < env.elem.base.ctx.env.uLeaf)
    (hk : k < env.elem.base.ctx.env.uLeaf + env.elem.base.ctx.env.nLeaf) :
    env.actOff + k < env.endBit ∧
    env.schemeOff +
      (roundIdx * (env.elem.base.ctx.env.uLeaf + env.elem.base.ctx.env.nLeaf) + k) *
        (env.elem.idBits + 1) < env.endBit := by
  have h1 := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk _) (StrideOmega.mul_add_le_of_lt hrnd)
  have h2 := StrideOmega.mul_add_le_of_lt (s := env.elem.idBits + 1) h1
  refine ⟨(Nat.add_lt_add_left hk _).trans_le ((Nat.le_max_right _ _).trans (Nat.le_max_right _ _)),
    lt_of_lt_of_le ?_ (Nat.le_max_left _ _)⟩
  dsimp only [MinimapScanEnv.schemeEndBit]
  omega

private abbrev ScanBodyArg := ((ScanCircleEnv × (ℕ × ℕ)) × ℕ) × ScanCircleState

private theorem realizes_scanCircleBody :
    Realizes .exact scanCircleBodyProg WordEncoding.encode WordEncoding.encode
      ScanCircleBodyPre (fun _ _ => 0) := by
  let wArg : Wire (fun x : ScanBodyArg => x.1) := Wire.fst
  let wSE := wArg.projFst.projFst
  let wSt := wFromSS.comp (Wire.snd : Wire (fun x : ScanBodyArg => x.2))
  let wZ := wArg.projSnd
  let pArg : Wire (fun x : ((ScanBodyArg × ℕ) × ℕ) × ℕ => x.1.1.1) := Wire.fst.liftFst.liftFst
  let pPz : Wire (fun x : ((ScanBodyArg × ℕ) × ℕ) × ℕ => x.1.1.2) := Wire.fst.projFst.projSnd
  let pSt := wSt.comp pArg
  let hAll := Wire.branchLt pPz pSt.projSnd.projFst
    (pureScanState Wire.fst.projSnd pSt.projFst.projFst.projSnd pSt.projFst.projSnd.projFst
      pSt.projFst.projSnd.projSnd pPz (wZ.comp pArg))
    (pureScanState Wire.fst.projSnd pSt.projFst.projFst.projSnd pSt.projFst.projSnd.projFst
      pSt.projFst.projSnd.projSnd pSt.projSnd.projFst pSt.projSnd.projSnd)
  let hBoth := Wire.branchLt pPz pSt.projSnd.projFst
    (pureScanState Wire.fst.projSnd Wire.snd pPz (wZ.comp pArg) pPz (wZ.comp pArg))
    (pureScanState Wire.fst.projSnd Wire.snd pPz (wZ.comp pArg) pSt.projSnd.projFst
      pSt.projSnd.projSnd)
  have hUpd := bindPure (Wire.addConst wZ.liftFst 1) (bindPure (Wire.pureConst 1)
    ((Wire.branchLt (wArg.projFst.projSnd.projSnd.comp pArg) pPz
      (Wire.branchLt pPz pSt.projFst.projSnd.projFst hBoth hAll) hAll).consequence_valid
      (safe' := fun _ _ _ => True) fun _ _ _ _ _ _ _ => by split_ifs))
  have hReadPz := bindPure (Wire.pureAdd wSE.projFst.projSnd.projFst wSE.projFst.projSnd.projSnd)
    (bindPure (Wire.addConst wSE.projSnd.projFst.projFst.liftFst 1)
      (realizes_stridedAccess wSE.projFst.projFst.projSnd.liftFst.liftFst
        wSE.projSnd.projFst.projSnd.liftFst.liftFst wArg.projFst.projSnd.projFst.liftFst.liftFst
        Wire.fst.projSnd wZ.liftFst.liftFst Wire.snd wSE.projFst.projFst.projFst.liftFst.liftFst
        realizes_readBitsAtGen))
  have hElse := bindPure (Wire.addConst wZ 1) (pureScanState Wire.snd
    wSt.projFst.projFst.projSnd.liftFst wSt.projFst.projSnd.projFst.liftFst
    wSt.projFst.projSnd.projSnd.liftFst wSt.projSnd.projFst.liftFst wSt.projSnd.projSnd.liftFst)
  refine (((realizes_bit1Access wSE.projFst.projFst.projSnd wSE.projSnd.projSnd wZ
    wSE.projFst.projFst.projFst realizes_readBitsAtGen).bind₀
    (Wire.branchEqConst Wire.snd 1
      (Wire.fst.realizes (hReadPz.bind₀ hUpd)) (Wire.fst.realizes hElse))).congr
    fun ⟨⟨⟨⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, ⟨⟨_, _⟩, _⟩⟩, ⟨_, _⟩⟩, _⟩, ⟨_, _, _, _, _, _⟩⟩ => by
      dsimp only [scanCircleBodyProg]
      refine congrArg (PFunctor.FreeM.bind _) (funext fun actZ => ?_)
      split_ifs
      · exact congrArg (PFunctor.FreeM.bind _) (funext fun _ => (ite_and ..).symm)
      · rfl).consequence_valid fun _ ⟨⟨⟨_, roundIdx, _⟩, z⟩, _⟩ s _ _ _
    ⟨env, X, hse, hew, hv, hrnd, _, hz, _⟩ => ?_
  subst hse hew
  obtain ⟨ha_bd, hp_bd⟩ := scanCircleLoop_step_bd hrnd hz
  have hun := hv.uLeaf_add_nLeaf_lt_pow
  refine ⟨hv.bit1Access_ok ha_bd, Nat.one_lt_two_pow (Nat.ne_of_gt hv.w_pos), ?_⟩
  rw [clientState_readBitsAtGenProg]
  split_ifs
  · exact ⟨⟨hun, hv.idBits_succ_le_w.trans_lt Nat.lt_two_pow_self,
      hv.stridedAccess_ok (hrnd.trans (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hun)) hun
        (Nat.succ_pos _) hv.idBits_succ_le_w hp_bd⟩, Nat.lt_of_le_of_lt hz hun,
      Nat.one_lt_two_pow (Nat.ne_of_gt hv.w_pos), trivial⟩
  · exact ⟨Nat.lt_of_le_of_lt hz hun, trivial⟩

private theorem scanCircleLoopProg_ft {X roundIdx pa : ℕ} {env : MinimapScanEnv}
    {s : Memory.State} (hv : env.Valid X s.frontier)
    (hrnd : roundIdx < env.elem.base.ctx.env.uLeaf)
    (hpa : pa < env.elem.base.ctx.env.uLeaf + env.elem.base.ctx.env.nLeaf) :
    let act := fun z => readBitsAt env.elem.base.ctx.env.streamBase
      (env.actOff + z) 1 env.elem.base.ctx.env.w s.mem
    let perm := fun z => readBitsAt env.elem.base.ctx.env.streamBase
      (env.schemeOff +
        (roundIdx * (env.elem.base.ctx.env.uLeaf + env.elem.base.ctx.env.nLeaf) + z) *
          (env.elem.idBits + 1))
      (env.elem.idBits + 1) env.elem.base.ctx.env.w s.mem
    let N := env.elem.base.ctx.env.uLeaf + env.elem.base.ctx.env.nLeaf
    forRangeFoldSafe scanCircleBodyProg ScanCircleBodyPre env.elem.base.ctx.env.w
      (env.toScanCircleEnv, roundIdx, pa) N ⟨0, 0, N, 0, N, 0⟩ s ∧
    Memory.FramedTriple env.elem.base.ctx.env.w s
      (forRangeFoldProg scanCircleBodyProg (env.toScanCircleEnv, roundIdx, pa) N ⟨0, 0, N, 0, N, 0⟩)
      (4 * N) ∅ fun out s' =>
      out = (scanCircleStepPure act perm pa)^[N] ⟨0, 0, N, 0, N, 0⟩ ∧ s' = s ∧
      out.mgz ≤ N ∧ out.maz ≤ N := by
  intro act perm N
  refine forRangeFoldProg_framed
    (fun k st t =>
      t = s ∧ st = (scanCircleStepPure act perm pa)^[k] ⟨0, 0, N, 0, N, 0⟩ ∧
      st.z = k ∧ st.fg ≤ 1 ∧ st.mgp ≤ N ∧ st.mgz ≤ N ∧ st.map_ ≤ N ∧ st.maz ≤ N)
    ⟨rfl, rfl, rfl, Nat.zero_le _, le_rfl, Nat.zero_le _, le_rfl, Nat.zero_le _⟩
    (fun k hk ⟨z, fg, mgp, mgz, map_, maz⟩ t ⟨ht, hst, hz, hfg, hmgp, hmgz, hmap, hmaz⟩ _ => by
      dsimp only at hz hfg hmgp hmgz hmap hmaz
      subst ht z
      obtain ⟨ha_bd, hp_bd⟩ := scanCircleLoop_step_bd hrnd hk
      refine ⟨⟨env, X, rfl, rfl, hv, hrnd, hpa, hk, hfg, hmgp, hmgz, hmap, hmaz⟩,
        readBitsAtGenProg_framedTriple_bind (c₂ := 2) hv.w_pos _ _ 1 ha_bd hv.scanFrontier_le ?_⟩
      by_cases h1 : act k = 1
      · rw [ite_eq_left h1]
        refine readBitsAtGenProg_framedTriple_bind (c₂ := 0) hv.w_pos _ _ _ hp_bd
          hv.scanFrontier_le ?_
        split_ifs with hc1 hc2 hc2
        all_goals
          refine Memory.FramedTriple.pure ?_
          dsimp only
          exact ⟨rfl, by simp only [Function.iterate_succ_apply', ← hst,
            scanCircleStepPure, h1, perm, hc1, hc2, and_self, ↓reduceIte],
            rfl, by omega, by omega, by omega, by omega, by omega⟩
      · rw [ite_eq_right h1]
        exact (Memory.FramedTriple.pure ⟨rfl, by
          simp only [Function.iterate_succ_apply', ← hst, scanCircleStepPure, h1, ↓reduceIte],
          rfl, hfg, hmgp, hmgz, hmap, hmaz⟩).mono (Nat.zero_le _) fun _ _ h => h)
    fun _ _ ⟨ht, hst, _, _, _, hmgz, _, hmaz⟩ _ => ⟨hst, ht, hmgz, hmaz⟩

private theorem clientState_scanCircleBody {d z a s} :
    (Memory.spec 0).clientState s (scanCircleBodyProg ((d, z), a)) = s := by
  simp only [scanCircleBodyProg, StateTransitionSpec.clientState_bind,
    clientState_readBitsAtGenProg]
  split_ifs
  · rw [StateTransitionSpec.clientState_bind, clientState_readBitsAtGenProg]
    split_ifs <;> rfl
  · rfl

/-- Word-RAM program returning the circular successor `nextZ` after `pa` on the active elements of
`act[0..U'+n')` in round `roundIdx`. -/
def scanCircleNextProg : MinimapScanEnv × (ℕ × ℕ) → Memory.Prog ℕ
  | (env, roundIdx, pa) => do
    let n := env.elem.base.ctx.env.uLeaf + env.elem.base.ctx.env.nLeaf
    let out ← forRangeFoldProg scanCircleBodyProg
      (env.toScanCircleEnv, roundIdx, pa) n ⟨0, 0, n, 0, n, 0⟩
    if out.fg = 1 then pure out.mgz else pure out.maz

/-- Safety precondition for `scanCircleNextProg` at machine word width `w`. -/
@[expose] def ScanCircleNextPre (w : ℕ) : MinimapScanEnv × (ℕ × ℕ) → Memory.State → Prop
  | (env, roundIdx, pa), s =>
    ∃ X, env.elem.base.ctx.env.w = w ∧ env.Valid X s.frontier ∧
      roundIdx < env.elem.base.ctx.env.uLeaf ∧
      pa < env.elem.base.ctx.env.uLeaf + env.elem.base.ctx.env.nLeaf

/-- Uniform `Realizes .exact` certificate for `scanCircleNextProg`. -/
theorem realizes_scanCircleNext :
    Realizes .exact scanCircleNextProg WordEncoding.encode WordEncoding.encode
      ScanCircleNextPre (fun _ _ => 0) := by
  let hloop := realizes_forRangeFoldProg realizes_scanCircleBody fun
    | ⟨⟨⟨⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, ⟨⟨_, _⟩, _⟩⟩, ⟨_, _⟩⟩, _⟩, ⟨_, _, _, _, _, _⟩⟩, _ => by
      rw [scanCircleBodyProg, memoryCost_bind', memoryCost_readBitsAtGenProg]
      omega
  let wN : Wire (fun x : ((MinimapScanEnv × (ℕ × ℕ)) × ℕ) × ℕ => x.1.2) := Wire.fst.projSnd
  let wOut := wFromSS.comp
    (Wire.snd : Wire (fun x : ((MinimapScanEnv × (ℕ × ℕ)) × ℕ) × ScanCircleState => x.2))
  refine ((bindPure (Wire.pureAdd (mmW 2 encMinimapEnv_coord_2).liftFst
      (mmW 3 encMinimapEnv_coord_3).liftFst)
    ((bindPure (Wire.pureConst 0)
        ((((wScanToSE.comp Wire.fst.liftFst.projFst).prod Wire.fst.liftFst.projSnd).prod wN).prod
          (wToSS.comp (((Wire.snd.prod Wire.snd).prod (wN.prod Wire.snd)).prod
            (wN.prod Wire.snd))) |>.realizes hloop)).bind₀
      (Wire.branchEqConst wOut.projFst.projFst.projSnd 1
        wOut.projFst.projSnd.projSnd.pureWire wOut.projSnd.projSnd.pureWire))).congr
    fun ⟨_, _, _⟩ => rfl).consequence_valid fun _ ⟨_, _, _⟩ _ _ _ _ ⟨_, hew, hv, hrnd, hpa⟩ => ?_
  subst hew
  exact ⟨hv.uLeaf_add_nLeaf_lt_pow, ⟨fits_zero _, (scanCircleLoopProg_ft hv hrnd hpa).1⟩,
    Nat.one_lt_two_pow (Nat.ne_of_gt hv.w_pos), by split_ifs⟩

/-- `scanCircleNextProg` leaves memory state unchanged. -/
theorem clientState_scanCircleNextProg {env : MinimapScanEnv} {roundIdx pa : ℕ}
    {s : Memory.State} :
    (Memory.spec 0).clientState s (scanCircleNextProg (env, roundIdx, pa)) = s := by
  simp only [scanCircleNextProg, StateTransitionSpec.clientState_bind,
    forRangeFoldProg_state fun _ _ _ => clientState_scanCircleBody]
  split_ifs <;> rfl

/-- `Memory.FramedTriple` specification of `scanCircleNextProg`, running in cost at most
`4 * (uLeaf + nLeaf)` with empty modified footprint `∅`. -/
theorem scanCircleNextProg_ft {X roundIdx pa : ℕ} {env : MinimapScanEnv}
    {s : Memory.State} (hv : env.Valid X s.frontier)
    (hrnd : roundIdx < env.elem.base.ctx.env.uLeaf)
    (hpa : pa < env.elem.base.ctx.env.uLeaf + env.elem.base.ctx.env.nLeaf) :
    let act := fun z => readBitsAt env.elem.base.ctx.env.streamBase
      (env.actOff + z) 1 env.elem.base.ctx.env.w s.mem
    let perm := fun z => readBitsAt env.elem.base.ctx.env.streamBase
      (env.schemeOff +
        (roundIdx * (env.elem.base.ctx.env.uLeaf + env.elem.base.ctx.env.nLeaf) + z) *
          (env.elem.idBits + 1))
      (env.elem.idBits + 1) env.elem.base.ctx.env.w s.mem
    let N := env.elem.base.ctx.env.uLeaf + env.elem.base.ctx.env.nLeaf
    let out := (scanCircleStepPure act perm pa)^[N] ⟨0, 0, N, 0, N, 0⟩
    Memory.FramedTriple env.elem.base.ctx.env.w s (scanCircleNextProg (env, roundIdx, pa))
      (4 * N) ∅ fun nz s' =>
      nz = scanCircleNextIdx out ∧ s' = s :=
  Memory.FramedTriple.call (c₂ := 0) (scanCircleLoopProg_ft hv hrnd hpa).2 Set.Subset.rfl
    fun _ _ ⟨hr, ht, _⟩ _ => by
      subst ht hr
      dsimp only [scanCircleNextIdx]
      split_ifs <;> exact Memory.FramedTriple.pure ⟨rfl, rfl⟩

/-! ### 3. Clearing `subTab[subIdx]` and active balls (`clearSubActProg`) -/

private def clearSubActBodyProg : (MinimapScanEnv × ℕ) × ℕ → Memory.Prog Unit
  | ((env, subIdx), u) => do
    writeBitsAtGenProg
      (⟨env.elem.base.ctx.env.streamBase,
        env.elem.base.ctx.env.subTabOff +
          (subIdx * env.elem.base.ctx.env.uLeaf + u) * env.elem.base.ctx.env.subEntryBits,
        env.elem.base.ctx.env.subEntryBits, env.elem.base.ctx.env.w⟩, 0)
    writeBitsAtGenProg
      (⟨env.elem.base.ctx.env.streamBase, env.actOff + u, 1, env.elem.base.ctx.env.w⟩, 0)

private def ClearSubActStepPre (w : ℕ) : (MinimapScanEnv × ℕ) × ℕ → Memory.State → Prop
  | ((env, subIdx), u), s =>
    ∃ X, env.elem.base.ctx.env.w = w ∧ env.Valid X s.frontier ∧
      subIdx < env.elem.base.chooseUn ∧ u < env.elem.base.ctx.env.uLeaf

private theorem realizes_clearSubActBody :
    Realizes .exact clearSubActBodyProg WordEncoding.encode WordEncoding.encode
      ClearSubActStepPre (fun _ _ => 0) := by
  let wE : Wire (fun x : (MinimapScanEnv × ℕ) × ℕ => x.1.1) := Wire.fst.projFst
  let wB := (mmW 1 encMinimapEnv_coord_1).comp wE
  let wW := (mmW 0 encMinimapEnv_coord_0).comp wE
  let hWr0 := Wire.appConst Wire.id 0 realizes_writeBitsAtGen
  refine (((realizes_stridedAccess wB ((mmW 8 encMinimapEnv_coord_8).comp wE)
      Wire.fst.projSnd ((mmW 2 encMinimapEnv_coord_2).comp wE) Wire.snd
      ((mmW 6 encMinimapEnv_coord_6).comp wE) wW hWr0).bind₀
    (realizes_bit1Access wB.liftFst (wScanAct.comp wE).liftFst
      (Wire.snd : Wire (fun x : (MinimapScanEnv × ℕ) × ℕ => x.2)).liftFst
      wW.liftFst hWr0)).congr fun ⟨⟨_, _⟩, _⟩ => rfl).consequence_valid
    fun _ ⟨⟨env, subIdx⟩, u⟩ _ _ _ _ ⟨_, hew, hv, hsub, hu⟩ => ?_
  subst hew
  have hst : env.elem.base.ctx.env.subTabOff +
      (subIdx * env.elem.base.ctx.env.uLeaf + u) * env.elem.base.ctx.env.subEntryBits <
      env.endBit :=
    ((Nat.lt_add_of_pos_right hv.subEntryBits_pos).trans_le ((Nat.add_assoc _ _ _).symm ▸
      Nat.add_le_add_left (StrideOmega.mul_add_le_of_lt (Nat.lt_of_lt_of_le
        (Nat.add_lt_add_left hu _) (Nat.succ_mul subIdx _).symm.le)) _)).trans_le
      ((hv.subTab_writeEnd hsub).trans (Nat.le_max_right _ _))
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hv.stridedAccess_ok (hsub.trans hv.chooseUn_lt_pow_w)
    (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hv.uLeaf_add_nLeaf_lt_pow)
    hv.subEntryBits_pos hv.subEntryBits_le_w hst
  obtain ⟨hb1, hb2, hb3⟩ := hv.bit1Access_ok
    ((Nat.add_lt_add_left (hu.trans_le (Nat.le_add_right _ _)) _).trans_le
      ((Nat.le_max_right _ _).trans (Nat.le_max_right _ _)))
  exact ⟨⟨h1, h2, h3, h4, h5, fits_zero _, h6⟩, hb1, hb2, fits_zero _,
    (clientState_writeBitsAtGenProg ..).symm ▸ hb3⟩

private theorem clearSubAct_row_act_disjoint {X fr subIdx : ℕ} {env : MinimapScanEnv}
    (hv : env.Valid X fr) (hsub : subIdx < env.elem.base.chooseUn) :
    env.elem.base.ctx.env.subTabOff +
        (subIdx + 1) * env.elem.base.ctx.env.uLeaf * env.elem.base.ctx.env.subEntryBits ≤
        env.actOff ∨
      env.actOff + env.elem.base.ctx.env.uLeaf ≤
        env.elem.base.ctx.env.subTabOff +
          subIdx * env.elem.base.ctx.env.uLeaf * env.elem.base.ctx.env.subEntryBits :=
  have ⟨h1, h2⟩ := hv.subTab_hi_le_tables hsub
  hv.tables_act_disjoint.imp (h2.trans ·) fun h =>
    (Nat.add_le_add_left (Nat.le_add_right _ _) _).trans (h.trans h1)

private theorem clearSubActLoopProg_ft {X subIdx : ℕ} {env : MinimapScanEnv} {s : Memory.State}
    (hv : env.Valid X s.frontier) (hwf : Memory.WellFormed env.elem.base.ctx.env.w s)
    (hsub : subIdx < env.elem.base.chooseUn) :
    forRangeSafe clearSubActBodyProg ClearSubActStepPre env.elem.base.ctx.env.w (env, subIdx)
      env.elem.base.ctx.env.uLeaf s ∧
    Memory.FramedTriple env.elem.base.ctx.env.w s
      (forRangeProg clearSubActBodyProg (env, subIdx) env.elem.base.ctx.env.uLeaf)
      (8 * env.elem.base.ctx.env.uLeaf) env.writeRegion fun _ s' =>
      Memory.WellFormed env.elem.base.ctx.env.w s' ∧ s'.frontier = s.frontier ∧
      (∀ u < env.elem.base.ctx.env.uLeaf,
        readBitsAt env.elem.base.ctx.env.streamBase
          (env.elem.base.ctx.env.subTabOff +
            (subIdx * env.elem.base.ctx.env.uLeaf + u) * env.elem.base.ctx.env.subEntryBits)
          env.elem.base.ctx.env.subEntryBits env.elem.base.ctx.env.w s'.mem = 0) ∧
      (∀ u < env.elem.base.ctx.env.uLeaf,
        readBitsAt env.elem.base.ctx.env.streamBase (env.actOff + u) 1
          env.elem.base.ctx.env.w s'.mem = 0) ∧
      (∀ off width,
        (off + width ≤ env.elem.base.ctx.env.subTabOff +
            subIdx * env.elem.base.ctx.env.uLeaf * env.elem.base.ctx.env.subEntryBits ∨
          env.elem.base.ctx.env.subTabOff +
            (subIdx + 1) * env.elem.base.ctx.env.uLeaf *
              env.elem.base.ctx.env.subEntryBits ≤ off) →
        (off + width ≤ env.actOff ∨ env.actOff + env.elem.base.ctx.env.uLeaf ≤ off) →
        readBitsAt env.elem.base.ctx.env.streamBase off width env.elem.base.ctx.env.w s'.mem =
          readBitsAt env.elem.base.ctx.env.streamBase off width env.elem.base.ctx.env.w s.mem) := by
  let subLo := env.elem.base.ctx.env.subTabOff +
    subIdx * env.elem.base.ctx.env.uLeaf * env.elem.base.ctx.env.subEntryBits
  let subHi := env.elem.base.ctx.env.subTabOff +
    (subIdx + 1) * env.elem.base.ctx.env.uLeaf * env.elem.base.ctx.env.subEntryBits
  let subPos (v : ℕ) := env.elem.base.ctx.env.subTabOff +
    (subIdx * env.elem.base.ctx.env.uLeaf + v) * env.elem.base.ctx.env.subEntryBits
  have hsub_in {v : ℕ} (hv_lt : v < env.elem.base.ctx.env.uLeaf) :
      subLo ≤ subPos v ∧ subPos v + env.elem.base.ctx.env.subEntryBits ≤ subHi :=
    ⟨Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)) _,
      (Nat.add_assoc _ _ _).symm ▸ Nat.add_le_add_left (StrideOmega.mul_add_le_of_lt
        (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hv_lt _) (Nat.succ_mul subIdx _).symm.le)) _⟩
  exact forRangeProg_framed (c := 8) (S := env.writeRegion)
    (fun k t =>
      Memory.WellFormed env.elem.base.ctx.env.w t ∧ t.frontier = s.frontier ∧
      (∀ v < k, readBitsAt env.elem.base.ctx.env.streamBase (subPos v)
        env.elem.base.ctx.env.subEntryBits env.elem.base.ctx.env.w t.mem = 0) ∧
      (∀ v < k, readBitsAt env.elem.base.ctx.env.streamBase (env.actOff + v) 1
        env.elem.base.ctx.env.w t.mem = 0) ∧
      (∀ off width, (off + width ≤ subLo ∨ subHi ≤ off) →
        (off + width ≤ env.actOff ∨ env.actOff + env.elem.base.ctx.env.uLeaf ≤ off) →
        readBitsAt env.elem.base.ctx.env.streamBase off width env.elem.base.ctx.env.w t.mem =
          readBitsAt env.elem.base.ctx.env.streamBase off width env.elem.base.ctx.env.w s.mem))
    ⟨hwf, rfl, fun _ h => absurd h (Nat.not_lt_zero _),
      fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ _ => rfl⟩
    (fun k hk t ⟨hwft, hfrt, hsub_t, hact_t, hdisjt⟩ _ =>
      have hv_t : env.Valid X t.frontier := hfrt.symm ▸ hv
      have hrow := clearSubAct_row_act_disjoint hv hsub
      have ⟨hlo1, hhi1⟩ := hsub_in hk
      ⟨⟨X, rfl, hv_t, hsub, hk⟩,
        Memory.FramedTriple.call (c₂ := 4)
          (writeBitsAt_scan_region_ft hv_t hwft hv.subEntryBits_le_w hlo1 hhi1
            (lt_of_lt_of_le (Nat.lt_add_of_pos_right hv.subEntryBits_pos)
              (hhi1.trans (hv.subTab_writeEnd hsub)))
            (Nat.pow_pos two_pos) (val := 0)) Set.Subset.rfl
          fun _ _ ⟨hwf1, hfr1, hs0, hbp1, hreg1⟩ _ =>
            (writeBitsAt_scan_region_ft (hfr1.symm ▸ hv_t) hwf1 hv.w_pos (Nat.le_add_right _ _)
              (hi := env.actOff + env.elem.base.ctx.env.uLeaf) (Nat.add_le_add_left hk _)
              ((Nat.add_lt_add_left (hk.trans_le (Nat.le_add_right _ _)) _).trans_le
                (Nat.le_max_right _ _)) (Nat.pow_pos two_pos) (val := 0)).mono le_rfl
              fun _ _ ⟨hwf2, hfr2, ha0, hbp2, hreg2⟩ =>
                ⟨hwf2, hfr2.trans (hfr1.trans hfrt), fun v hv_lt =>
                  have ⟨_, _⟩ := hsub_in (lt_of_le_of_lt (Nat.lt_succ_iff.mp hv_lt) hk)
                  (hreg2 _ _ (by omega)).trans <| (eq_or_lt_of_le (Nat.lt_succ_iff.mp hv_lt)).elim
                    (· ▸ hs0) fun hvlt => (hbp1 _ _ (.inl ((Nat.add_assoc _ _ _).symm ▸
                      Nat.add_le_add_left (StrideOmega.mul_add_le_of_lt
                        (s := env.elem.base.ctx.env.subEntryBits)
                        (Nat.add_lt_add_left hvlt _)) _))).trans (hsub_t v hvlt),
                  fun v hv_lt => (eq_or_lt_of_le (Nat.lt_succ_iff.mp hv_lt)).elim
                    (· ▸ ha0) fun hvlt => (hbp2 _ _ (.inl (by omega))).trans
                      ((hreg1 _ _ (by omega)).trans (hact_t v hvlt)),
                  fun off wid d1 d2 => (hreg2 off wid d2).trans
                    ((hreg1 off wid d1).trans (hdisjt off wid d1 d2))⟩⟩)
    fun _ h _ => h

/-- Parameter-free Word-RAM program clearing `subTab[subIdx]` and `act[0..uLeaf)`. -/
def clearSubActProg : MinimapScanEnv × ℕ → Memory.Prog Unit
  | (env, subIdx) => forRangeProg clearSubActBodyProg (env, subIdx) env.elem.base.ctx.env.uLeaf

/-- Safety precondition for `clearSubActProg` at machine word width `w`. -/
@[expose] def ClearSubActPre (w : ℕ) : MinimapScanEnv × ℕ → Memory.State → Prop
  | (env, subIdx), s =>
    ∃ X, env.elem.base.ctx.env.w = w ∧ env.Valid X s.frontier ∧ Memory.WellFormed w s ∧
      subIdx < env.elem.base.chooseUn

/-- Uniform parameter-free `Realizes .exact` certificate for `clearSubActProg`. -/
theorem realizes_clearSubAct :
    Realizes .exact clearSubActProg WordEncoding.encode WordEncoding.encode
      ClearSubActPre (fun _ _ => 0) := by
  let hloop := realizes_forRangeProg realizes_clearSubActBody fun ⟨⟨_, _⟩, _⟩ _ => by
    rw [clearSubActBodyProg, memoryCost_bind', memoryCost_writeBitsAtGenProg]
    omega
  exact (((Wire.id.prod (mmW 2 encMinimapEnv_coord_2).liftFst).realizes hloop).congr
    fun ⟨_, _⟩ => rfl).consequence_valid fun _ ⟨_, _⟩ _ _ _ _ ⟨_, hew, hv, hwf, hsub⟩ =>
      hew ▸ (clearSubActLoopProg_ft hv (hew ▸ hwf) hsub).1

/-- `Memory.FramedTriple` specification for `clearSubActProg`, zeroing `subTab[subIdx]` and
`act[0..uLeaf)` within `8 * uLeaf` cost and `env.writeRegion`. -/
theorem clearSubActProg_ft {X subIdx : ℕ} {env : MinimapScanEnv} {s : Memory.State}
    (hv : env.Valid X s.frontier) (hwf : Memory.WellFormed env.elem.base.ctx.env.w s)
    (hsub : subIdx < env.elem.base.chooseUn) :
    Memory.FramedTriple env.elem.base.ctx.env.w s (clearSubActProg (env, subIdx))
      (8 * env.elem.base.ctx.env.uLeaf) env.writeRegion fun _ s' =>
      Memory.WellFormed env.elem.base.ctx.env.w s' ∧ s'.frontier = s.frontier ∧
      (∀ u < env.elem.base.ctx.env.uLeaf,
        readBitsAt env.elem.base.ctx.env.streamBase
          (env.elem.base.ctx.env.subTabOff +
            (subIdx * env.elem.base.ctx.env.uLeaf + u) * env.elem.base.ctx.env.subEntryBits)
          env.elem.base.ctx.env.subEntryBits env.elem.base.ctx.env.w s'.mem = 0) ∧
      (∀ u < env.elem.base.ctx.env.uLeaf,
        readBitsAt env.elem.base.ctx.env.streamBase (env.actOff + u) 1
          env.elem.base.ctx.env.w s'.mem = 0) ∧
      (∀ off width,
        (off + width ≤ env.elem.base.ctx.env.subTabOff +
            subIdx * env.elem.base.ctx.env.uLeaf * env.elem.base.ctx.env.subEntryBits ∨
          env.elem.base.ctx.env.subTabOff +
            (subIdx + 1) * env.elem.base.ctx.env.uLeaf *
              env.elem.base.ctx.env.subEntryBits ≤ off) →
        (off + width ≤ env.actOff ∨ env.actOff + env.elem.base.ctx.env.uLeaf ≤ off) →
        readBitsAt env.elem.base.ctx.env.streamBase off width env.elem.base.ctx.env.w s'.mem =
          readBitsAt env.elem.base.ctx.env.streamBase off width env.elem.base.ctx.env.w s.mem) :=
  (clearSubActLoopProg_ft hv hwf hsub).2

/-! ### 4. Marking active bins (`setActBinsProg`) and active balls (`setActBallsProg`) -/

private def setActBinsBodyProg : MinimapScanEnv × ℕ → Memory.Prog Unit
  | (env, b) =>
    writeBitsAtGenProg
      (⟨env.elem.base.ctx.env.streamBase, env.actOff + env.elem.base.ctx.env.uLeaf + b, 1,
        env.elem.base.ctx.env.w⟩, 1)

private def SetActBinsStepPre (w : ℕ) : MinimapScanEnv × ℕ → Memory.State → Prop
  | (env, b), s => ∃ X, env.elem.base.ctx.env.w = w ∧ env.Valid X s.frontier ∧
      b < env.elem.base.ctx.env.nLeaf

private theorem realizes_setActBinsBody :
    Realizes .exact setActBinsBodyProg WordEncoding.encode WordEncoding.encode
      SetActBinsStepPre (fun _ _ => 0) := by
  refine ((bindPure (Wire.pureAdd wScanAct.liftFst (mmW 2 encMinimapEnv_coord_2).liftFst)
    (realizes_bit1Access (mmW 1 encMinimapEnv_coord_1).liftFst.liftFst Wire.snd Wire.fst.projSnd
      (mmW 0 encMinimapEnv_coord_0).liftFst.liftFst
      (Wire.appConst Wire.id 1 realizes_writeBitsAtGen))).congr
    fun ⟨_, _⟩ => rfl).consequence_valid fun _ ⟨env, b⟩ _ _ _ _ ⟨_, hew, hv, hb⟩ => ?_
  subst hew
  obtain ⟨h1, h2, h3⟩ := hv.bit1Access_ok ((Nat.add_assoc env.actOff _ _ ▸
    Nat.add_lt_add_left (Nat.add_lt_add_left hb env.elem.base.ctx.env.uLeaf) env.actOff).trans_le
      ((Nat.le_max_right _ _).trans (Nat.le_max_right _ _)))
  exact ⟨lt_of_le_of_lt (Nat.le_add_right _ b) h1, h1, h2, h2, h3⟩

private theorem setActBinsLoopProg_ft {X : ℕ} {env : MinimapScanEnv} {s : Memory.State}
    (hv : env.Valid X s.frontier) (hwf : Memory.WellFormed env.elem.base.ctx.env.w s) :
    forRangeSafe setActBinsBodyProg SetActBinsStepPre env.elem.base.ctx.env.w env
      env.elem.base.ctx.env.nLeaf s ∧
    Memory.FramedTriple env.elem.base.ctx.env.w s
      (forRangeProg setActBinsBodyProg env env.elem.base.ctx.env.nLeaf)
      (4 * env.elem.base.ctx.env.nLeaf) env.writeRegion fun _ s' =>
      Memory.WellFormed env.elem.base.ctx.env.w s' ∧ s'.frontier = s.frontier ∧
      (∀ b < env.elem.base.ctx.env.nLeaf,
        readBitsAt env.elem.base.ctx.env.streamBase (env.actOff + env.elem.base.ctx.env.uLeaf + b)
          1 env.elem.base.ctx.env.w s'.mem = 1) ∧
      (∀ off width,
        (off + width ≤ env.actOff + env.elem.base.ctx.env.uLeaf ∨ env.actEndBit ≤ off) →
        readBitsAt env.elem.base.ctx.env.streamBase off width env.elem.base.ctx.env.w s'.mem =
          readBitsAt env.elem.base.ctx.env.streamBase off width env.elem.base.ctx.env.w s.mem) :=
  forRangeProg_framed (c := 4) (S := env.writeRegion)
    (fun k t =>
      Memory.WellFormed env.elem.base.ctx.env.w t ∧ t.frontier = s.frontier ∧
      (∀ j < k, readBitsAt env.elem.base.ctx.env.streamBase
        (env.actOff + env.elem.base.ctx.env.uLeaf + j) 1 env.elem.base.ctx.env.w t.mem = 1) ∧
      (∀ off width, (off + width ≤ env.actOff + env.elem.base.ctx.env.uLeaf ∨ env.actEndBit ≤ off) →
        readBitsAt env.elem.base.ctx.env.streamBase off width env.elem.base.ctx.env.w t.mem =
          readBitsAt env.elem.base.ctx.env.streamBase off width env.elem.base.ctx.env.w s.mem))
    ⟨hwf, rfl, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ => rfl⟩
    (fun k hk t ⟨hwft, hfrt, hbt, hdisjt⟩ _ =>
      have hv_t : env.Valid X t.frontier := hfrt.symm ▸ hv
      have hlt : env.actOff + env.elem.base.ctx.env.uLeaf + k < env.actEndBit :=
        Nat.add_assoc _ _ _ ▸ Nat.add_lt_add_left (Nat.add_lt_add_left hk _) _
      ⟨⟨X, rfl, hv_t, hk⟩,
        (writeBitsAt_scan_region_ft hv_t hwft hv.w_pos (Nat.le_add_right _ _) hlt
          (hlt.trans_le (Nat.le_max_right _ _)) (by decide) (val := 1)).mono le_rfl
          fun _ _ ⟨hwf', hfr', hval', hbp, hreg⟩ =>
            ⟨hwf', hfr'.trans hfrt, fun j hj => (eq_or_lt_of_le (Nat.lt_succ_iff.mp hj)).elim
              (· ▸ hval') fun hjlt => (hbp _ _ (.inl (by omega))).trans (hbt j hjlt),
              fun off wid hd => (hreg off wid hd).trans (hdisjt off wid hd)⟩⟩)
    fun _ h _ => h

/-- Parameter-free Word-RAM program setting all active-bin bits `act[uLeaf..uLeaf+nLeaf)` to `1`. -/
def setActBinsProg (env : MinimapScanEnv) : Memory.Prog Unit :=
  forRangeProg setActBinsBodyProg env env.elem.base.ctx.env.nLeaf

/-- Safety precondition for `setActBinsProg` at machine word width `w`. -/
@[expose] def SetActBinsPre (w : ℕ) (env : MinimapScanEnv) (s : Memory.State) : Prop :=
  ∃ X, env.elem.base.ctx.env.w = w ∧ env.Valid X s.frontier ∧ Memory.WellFormed w s

/-- Uniform parameter-free `Realizes .exact` certificate for `setActBinsProg`. -/
theorem realizes_setActBins :
    Realizes .exact setActBinsProg WordEncoding.encode WordEncoding.encode
      SetActBinsPre (fun _ _ => 0) := by
  let hloop := realizes_forRangeProg realizes_setActBinsBody fun ⟨_, _⟩ _ => by
    rw [setActBinsBodyProg, memoryCost_writeBitsAtGenProg]
    decide
  exact (((Wire.id.prod (mmW 3 encMinimapEnv_coord_3)).realizes hloop).congr
    fun _ => rfl).consequence_valid fun _ _ _ _ _ _ ⟨_, hew, hv, hwf⟩ =>
      hew ▸ (setActBinsLoopProg_ft hv (hew ▸ hwf)).1

/-- `Memory.FramedTriple` specification for `setActBinsProg`, setting `act[uLeaf..uLeaf+nLeaf)`
to `1` within `4 * nLeaf` cost and `env.writeRegion`. -/
theorem setActBinsProg_ft {X : ℕ} {env : MinimapScanEnv} {s : Memory.State}
    (hv : env.Valid X s.frontier) (hwf : Memory.WellFormed env.elem.base.ctx.env.w s) :
    Memory.FramedTriple env.elem.base.ctx.env.w s (setActBinsProg env)
      (4 * env.elem.base.ctx.env.nLeaf) env.writeRegion fun _ s' =>
      Memory.WellFormed env.elem.base.ctx.env.w s' ∧ s'.frontier = s.frontier ∧
      (∀ b < env.elem.base.ctx.env.nLeaf,
        readBitsAt env.elem.base.ctx.env.streamBase (env.actOff + env.elem.base.ctx.env.uLeaf + b)
          1 env.elem.base.ctx.env.w s'.mem = 1) ∧
      (∀ off width,
        (off + width ≤ env.actOff + env.elem.base.ctx.env.uLeaf ∨ env.actEndBit ≤ off) →
        readBitsAt env.elem.base.ctx.env.streamBase off width env.elem.base.ctx.env.w s'.mem =
          readBitsAt env.elem.base.ctx.env.streamBase off width env.elem.base.ctx.env.w s.mem) :=
  (setActBinsLoopProg_ft hv hwf).2

private def setActBallsBodyProg : (MinimapScanEnv × ℕ) × ℕ → Memory.Prog Unit
  | ((env, subIdx), r) => do
    let a ← readBitsAtGenProg
      ⟨env.elem.base.ctx.env.streamBase,
        env.elem.elemOff + (subIdx * env.elem.base.ctx.env.nLeaf + r) * env.elem.idBits,
        env.elem.idBits, env.elem.base.ctx.env.w⟩
    writeBitsAtGenProg
      (⟨env.elem.base.ctx.env.streamBase, env.actOff + a, 1, env.elem.base.ctx.env.w⟩, 1)

private def SetActBallsStepPre (w : ℕ) : (MinimapScanEnv × ℕ) × ℕ → Memory.State → Prop
  | ((env, subIdx), r), s =>
    ∃ X, env.elem.base.ctx.env.w = w ∧ env.Valid X s.frontier ∧
      subIdx < env.elem.base.chooseUn ∧ r < env.elem.base.ctx.env.nLeaf

private theorem elemTab_bit_lt_endBit {X fr subIdx r : ℕ} {env : MinimapScanEnv}
    (hv : env.Valid X fr) (hsub : subIdx < env.elem.base.chooseUn)
    (hr : r < env.elem.base.ctx.env.nLeaf) :
    env.elem.elemOff + (subIdx * env.elem.base.ctx.env.nLeaf + r) * env.elem.idBits <
      env.endBit :=
  have ⟨_, hhi, hend⟩ := env.elem.elemEntry_bounds hsub hr
  ((Nat.lt_add_of_pos_right hv.idBits_pos).trans_le (hhi.trans hend)).trans_le
    (((Nat.le_max_right _ _).trans (Nat.le_max_left _ _)).trans (Nat.le_max_right _ _))

private theorem realizes_setActBallsBody :
    Realizes .exact setActBallsBodyProg WordEncoding.encode WordEncoding.encode
      SetActBallsStepPre (fun _ _ => 0) := by
  let wE : Wire (fun x : (MinimapScanEnv × ℕ) × ℕ => x.1.1) := Wire.fst.projFst
  let wB := (mmW 1 encMinimapEnv_coord_1).comp wE
  let wW := (mmW 0 encMinimapEnv_coord_0).comp wE
  let wEl : Wire (fun e : MinimapScanEnv => e.elem.elemOff) :=
    ⟨fun _ => Fin.castAdd 1 (Fin.castAdd 1 (Fin.natAdd (16 + 1) (0 : Fin 1))), fun e _ =>
      ((encMinimapScanEnv_elem e _).trans (encMinimapElemEnv_elemOff e.elem 0)).symm⟩
  refine (((realizes_stridedAccess wB (wEl.comp wE) Wire.fst.projSnd
      ((mmW 3 encMinimapEnv_coord_3).comp wE) Wire.snd (wScanId.comp wE) wW
      realizes_readBitsAtGen).bind₀
    (realizes_bit1Access wB.liftFst (wScanAct.comp wE).liftFst Wire.snd wW.liftFst
      (Wire.appConst Wire.id 1 realizes_writeBitsAtGen))).congr
    fun ⟨⟨_, _⟩, _⟩ => rfl).consequence_valid fun _ ⟨⟨env, subIdx⟩, r⟩ s _ _ _
    ⟨_, hew, hv, hsub, hr⟩ => ?_
  subst hew
  obtain ⟨hb1, hb2, hb3⟩ := hv.bit1Access_ok
    ((Nat.add_lt_add_left ((hv.uLeaf_eq ▸ readBitsAt_lt _ _ _ _ _).trans_le
      (Nat.le_add_right _ _)) env.actOff).trans_le
      ((Nat.le_max_right _ _).trans (Nat.le_max_right _ _)))
  exact ⟨hv.stridedAccess_ok (hsub.trans hv.chooseUn_lt_pow_w)
    (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hv.uLeaf_add_nLeaf_lt_pow)
    hv.idBits_pos hv.idBits_le_w (elemTab_bit_lt_endBit hv hsub hr), by
    rw [clientState_readBitsAtGenProg, clientResult_readBitsAtGenProg]
    exact ⟨hb1, hb2, hb2, hb3⟩⟩

private theorem setActBallsLoopProg_ft {X subIdx : ℕ} {env : MinimapScanEnv} {s : Memory.State}
    (hv : env.Valid X s.frontier) (hwf : Memory.WellFormed env.elem.base.ctx.env.w s)
    (hsub : subIdx < env.elem.base.chooseUn) (helem : ElemTabRep env.elem s.mem)
    (hzero : ∀ u < env.elem.base.ctx.env.uLeaf,
      readBitsAt env.elem.base.ctx.env.streamBase (env.actOff + u) 1
        env.elem.base.ctx.env.w s.mem = 0) :
    let si : Fin (env.elem.base.ctx.env.uLeaf.choose env.elem.base.ctx.env.nLeaf) :=
      ⟨subIdx, hv.chooseUn_eq ▸ hsub⟩
    let S := (Cslib.BitString.subsetEquiv env.elem.base.ctx.env.uLeaf
      env.elem.base.ctx.env.nLeaf).symm si
    forRangeSafe setActBallsBodyProg SetActBallsStepPre env.elem.base.ctx.env.w (env, subIdx)
      env.elem.base.ctx.env.nLeaf s ∧
    Memory.FramedTriple env.elem.base.ctx.env.w s
      (forRangeProg setActBallsBodyProg (env, subIdx) env.elem.base.ctx.env.nLeaf)
      (6 * env.elem.base.ctx.env.nLeaf) env.writeRegion fun _ s' =>
      Memory.WellFormed env.elem.base.ctx.env.w s' ∧ s'.frontier = s.frontier ∧
      (∀ u : Fin env.elem.base.ctx.env.uLeaf,
        readBitsAt env.elem.base.ctx.env.streamBase (env.actOff + u.val) 1
          env.elem.base.ctx.env.w s'.mem =
          if u ∈ S.val then 1 else 0) ∧
      (∀ off width, (off + width ≤ env.actOff ∨ env.actOff + env.elem.base.ctx.env.uLeaf ≤ off) →
        readBitsAt env.elem.base.ctx.env.streamBase off width env.elem.base.ctx.env.w s'.mem =
          readBitsAt env.elem.base.ctx.env.streamBase off width env.elem.base.ctx.env.w s.mem) := by
  intro si S
  exact forRangeProg_framed (c := 6) (S := env.writeRegion)
    (fun k t =>
      Memory.WellFormed env.elem.base.ctx.env.w t ∧ t.frontier = s.frontier ∧
      (∀ u : Fin env.elem.base.ctx.env.uLeaf, readBitsAt env.elem.base.ctx.env.streamBase
        (env.actOff + u.val) 1 env.elem.base.ctx.env.w t.mem =
        if ∃ j : Fin env.elem.base.ctx.env.nLeaf,
          j.val < k ∧ S.val.orderEmbOfFin S.property j = u then 1 else 0) ∧
      (∀ off width, (off + width ≤ env.actOff ∨ env.actOff + env.elem.base.ctx.env.uLeaf ≤ off) →
        readBitsAt env.elem.base.ctx.env.streamBase off width env.elem.base.ctx.env.w t.mem =
          readBitsAt env.elem.base.ctx.env.streamBase off width env.elem.base.ctx.env.w s.mem))
    ⟨hwf, rfl, fun u => by simp [hzero u.val u.isLt], fun _ _ _ => rfl⟩
    (fun k hk t ⟨hwft, hfrt, hact_t, hdisjt⟩ _ =>
      have hv_t : env.Valid X t.frontier := hfrt.symm ▸ hv
      let ak := S.val.orderEmbOfFin S.property ⟨k, hk⟩
      have ha_eq : readBitsAt env.elem.base.ctx.env.streamBase
          (env.elem.elemOff + (subIdx * env.elem.base.ctx.env.nLeaf + k) * env.elem.idBits)
          env.elem.idBits env.elem.base.ctx.env.w t.mem = ak.val :=
        have ⟨_, hhi, hend⟩ := env.elem.elemEntry_bounds hsub hk
        (hdisjt _ _ (hv.elem_act_disjoint.imp (fun h => hhi.trans (hend.trans h)) fun h =>
          (Nat.add_le_add_left (Nat.le_add_right _ _) _).trans
            (h.trans (Nat.le_add_right _ _)))).trans (helem si ⟨k, hk⟩)
      ⟨⟨X, rfl, hv_t, hsub, hk⟩,
        readBitsAtGenProg_framedTriple_bind (c₂ := 4) hv.w_pos _ _ _
          (elemTab_bit_lt_endBit hv_t hsub hk) hv_t.scanFrontier_le (by
            rw [ha_eq]
            refine (writeBitsAt_scan_region_ft hv_t hwft hv.w_pos (Nat.le_add_right _ _)
              (hi := env.actOff + env.elem.base.ctx.env.uLeaf) (Nat.add_le_add_left ak.isLt _)
              ((Nat.add_lt_add_left (ak.isLt.trans_le (Nat.le_add_right _ _)) _).trans_le
                (Nat.le_max_right _ _)) (by decide) (val := 1)).mono le_rfl
              fun _ _ ⟨hwf', hfr', ha1, hbp, hreg⟩ =>
                ⟨hwf', hfr'.trans hfrt, fun u => ?_, fun off wid hd =>
                  (hreg off wid hd).trans (hdisjt off wid hd)⟩
            by_cases hu : u = ak
            · rw [hu, ite_eq_left ⟨⟨k, hk⟩, Nat.lt_succ_self k, rfl⟩]
              exact ha1
            · have := Fin.val_ne_of_ne (Ne.symm hu)
              rw [hbp _ _ (by omega), hact_t u]
              exact ite_congr (propext
                ⟨fun ⟨j, hj, h⟩ => ⟨j, Nat.lt_succ_of_lt hj, h⟩, fun ⟨j, hj, h⟩ =>
                  ⟨j, lt_of_le_of_ne (Nat.lt_succ_iff.mp hj) fun hjk =>
                    hu (h.symm.trans (congrArg _ (Fin.ext hjk))), h⟩⟩)
                (fun _ => rfl) fun _ => rfl)⟩)
    fun _ ⟨hwft, hfrt, hact_t, hdisjt⟩ _ => ⟨hwft, hfrt, fun u => (hact_t u).trans (by
      simp only [Fin.isLt, true_and, ← Finset.mem_coe, ← S.val.range_orderEmbOfFin S.property,
        Set.mem_range]), hdisjt⟩

/-- Parameter-free Word-RAM program marking all active balls of subset `subIdx` from `elemTab`
into `act[0..uLeaf)`. -/
def setActBallsProg : MinimapScanEnv × ℕ → Memory.Prog Unit
  | (env, subIdx) => forRangeProg setActBallsBodyProg (env, subIdx) env.elem.base.ctx.env.nLeaf

/-- Safety precondition for `setActBallsProg` at machine word width `w`. -/
@[expose] def SetActBallsPre (w : ℕ) : MinimapScanEnv × ℕ → Memory.State → Prop
  | (env, subIdx), s =>
    ∃ X, env.elem.base.ctx.env.w = w ∧ env.Valid X s.frontier ∧ Memory.WellFormed w s ∧
      subIdx < env.elem.base.chooseUn ∧ ElemTabRep env.elem s.mem ∧
      ∀ u < env.elem.base.ctx.env.uLeaf,
        readBitsAt env.elem.base.ctx.env.streamBase (env.actOff + u) 1 w s.mem = 0

/-- Uniform parameter-free `Realizes .exact` certificate for `setActBallsProg`. -/
theorem realizes_setActBalls :
    Realizes .exact setActBallsProg WordEncoding.encode WordEncoding.encode
      SetActBallsPre (fun _ _ => 0) := by
  let hloop := realizes_forRangeProg realizes_setActBallsBody fun ⟨⟨_, _⟩, _⟩ _ => by
    rw [setActBallsBodyProg, memoryCost_bind', memoryCost_readBitsAtGenProg]
    omega
  refine (((Wire.id.prod (mmW 3 encMinimapEnv_coord_3).liftFst).realizes hloop).congr
    fun ⟨_, _⟩ => rfl).consequence_valid fun _ ⟨_, _⟩ _ _ _ _
    ⟨_, hew, hv, hwf, hsub, helem, hz⟩ => ?_
  subst hew
  exact (setActBallsLoopProg_ft hv hwf hsub helem hz).1

/-- `Memory.FramedTriple` specification for `setActBallsProg`, marking exactly the elements of
subset `subIdx` in `act[0..uLeaf)` within `6 * nLeaf` cost and `env.writeRegion`. -/
theorem setActBallsProg_ft {X subIdx : ℕ} {env : MinimapScanEnv} {s : Memory.State}
    (hv : env.Valid X s.frontier) (hwf : Memory.WellFormed env.elem.base.ctx.env.w s)
    (hsub : subIdx < env.elem.base.chooseUn) (helem : ElemTabRep env.elem s.mem)
    (hzero : ∀ u < env.elem.base.ctx.env.uLeaf,
      readBitsAt env.elem.base.ctx.env.streamBase (env.actOff + u) 1
        env.elem.base.ctx.env.w s.mem = 0) :
    let si : Fin (env.elem.base.ctx.env.uLeaf.choose env.elem.base.ctx.env.nLeaf) :=
      ⟨subIdx, hv.chooseUn_eq ▸ hsub⟩
    let S := (Cslib.BitString.subsetEquiv env.elem.base.ctx.env.uLeaf
      env.elem.base.ctx.env.nLeaf).symm si
    Memory.FramedTriple env.elem.base.ctx.env.w s (setActBallsProg (env, subIdx))
      (6 * env.elem.base.ctx.env.nLeaf) env.writeRegion fun _ s' =>
      Memory.WellFormed env.elem.base.ctx.env.w s' ∧ s'.frontier = s.frontier ∧
      (∀ u : Fin env.elem.base.ctx.env.uLeaf,
        readBitsAt env.elem.base.ctx.env.streamBase (env.actOff + u.val) 1
          env.elem.base.ctx.env.w s'.mem =
          if u ∈ S.val then 1 else 0) ∧
      (∀ off width, (off + width ≤ env.actOff ∨ env.actOff + env.elem.base.ctx.env.uLeaf ≤ off) →
        readBitsAt env.elem.base.ctx.env.streamBase off width env.elem.base.ctx.env.w s'.mem =
          readBitsAt env.elem.base.ctx.env.streamBase off width env.elem.base.ctx.env.w s.mem) :=
  (setActBallsLoopProg_ft hv hwf hsub helem hzero).2

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy

end
