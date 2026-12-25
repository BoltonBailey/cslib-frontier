/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.KickTree.LevelTabsProg
public import CslibFrontier.DataStructure.Dictionary.WordRAM.KickTree.QuotientCodeProg.Env
public import CslibFrontier.DataStructure.Dictionary.WordRAM.KickTree.VarBitArrayRead
public import CslibFrontier.DataStructure.Dictionary.WordRAM.KickTree.Z2PoolProg
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Foundations.Data.Nat.Power
import CslibFrontier.Tactic.StrideOmega

/-!
# Large-Regime Physical-Slot `EncodedKey` Reconstruction and `O(1)` Match Checking

This module provides the runtime context (`SlotPayloadCtx`, bundling `FRTablesParams`,
`SlotRouterCtx`, `VarBitArray` dimensions `SlotVBADims`, and primary layout offsets
`SlotArrayOffsets`), together with `O(1)` physical-slot `EncodedKey` reconstruction
(`readSlotEKGenProg`) and `O(1)` key-match verification without inverse permutation
(`checkSlotMatchGenProg`) for the large-capacity quotiented `k`-kick tree
([BenderFarachColtonKuszmaulKuszmaulLiu2022], `arXiv:2111.00602v2`, Sections 5.1–5.3), without
assuming a specific layout constructor (deferred to `#5186` layout assembly).

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.SlotVBADims`, `slotVBADimsWords`,
  `SlotArrayOffsets`, `slotArrayOffsetsWords`, `SlotPayloadCtx`, `slotPayloadCtxWords`: compact
  `26`-word payload-access context and left-associated register encodings, with projections `.ltp`,
  `.coVBA`, and `.offVBA`.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.SlotPayloadEnv`, `SlotPayloadPre`: word-size
  safety envelope and frontier-bounded precondition (`SlotPayloadEnv` derives `LevelTabsEnv`
  when `0 < numCubbies`; when `numCubbies = 0`, `z1Slots = 0` so `LevelTabs` is not read, and
  `SlotPayloadPre.haOcc` bounds the accessed `nMax`-bit `Occupancy` span).
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.reconstructZ1SPref`, `slotRecordAt`: pure
  Zone-1 `sPref` reconstruction and physical-slot `(EncodedKey, val)` extraction.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.SlotReadOut`, `slotReadOutWords`,
  `SlotReadOut.ofRecord`, `SlotMatchInput`, `slotMatchInputWords`: register-encoded output and
  key-match input records.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.readSlotEKGenProg`,
  `checkSlotMatchGenProg`: non-exposed irreducible `O(1)` Word-RAM slot reconstruction and match
  checking subroutines (`Memory.charge ≤ 32`; native `Basis.exact` cost scales as
  `C * (memoryCost + 1)` via `RealizesBounded .exact`).

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.reconstructZ1SPref_eq`: exact recovery of
  `P.preferredSlot hx` from intra-cubby slot `r`, depth-gated bin size, and in-bin offset.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.realizesBounded_readSlotEKGen`,
  `realizesBounded_checkSlotMatchGen`: uniform parameter-free `RealizesBounded .exact`
  (`¬ReadsWidth`) certificates.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.readSlotEKGenProg_framedTriple`,
  `checkSlotMatchGenProg_framedTriple`: read-only `Memory.FramedTriple` specifications (`∅` frame,
  `Memory.charge ≤ 32`) matching `slotRecordAt` for all `slot : ℕ`.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.clientResult_readSlotEKGenProg_bounds`:
  field-width bounds on `res.ek` whenever `readSlotEKGenProg` returns `res.found ≠ 0`.

## Interface lemmas

* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.ltp_packedWords_le`: level-table auxiliary
  region width bound (`packedWords (rc.ell + 2) rc.ell w ≤ rc.regWords`).
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.vbaPre_of_pre`: project `VBAPre` (`coVBA`
  and `offVBA`) and `LevelTabsPre` from `SlotPayloadPre` when `0 < pcx.rc.numCubbies`.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.slotPayloadPre_mono`: frontier monotonicity
  for `SlotPayloadPre`.

## References

* [M. A. Bender, M. Farach-Colton, J. Kuszmaul, W. Kuszmaul, and M. Liu,
  *On the Optimal Time/Space Tradeoff for Hash Tables*][BenderFarachColtonKuszmaulKuszmaulLiu2022],
  STOC 2022, pp. 1284–1297 (`arXiv:2111.00602v2`).
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.KickTree

open Cslib.WordRAM
open Cslib.WordRAM.Realization
open scoped Cslib.WordRAM
open Cslib.DataStructure
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.KickTree
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.FourRussians

/-! ### 1. Runtime context, safety envelope, and pure `slotRecordAt` extraction -/

/-- Auxiliary `VarBitArray` dimensions `(cPerFac, coDepthG, baseG, maxPages)` for
`SlotPayloadCtx`. -/
structure SlotVBADims where
  /-- Cubbies per facility `cubbiesPerFac n_max`. -/
  cPerFac : ℕ
  /-- Co-depth sub-chunk size `cubbyCoDepthG ell`. -/
  coDepthG : ℕ
  /-- General sub-chunk entry count for `SlotOffset` and `Bucket`. -/
  baseG : ℕ
  /-- Slice page limit `vbaSlicePages p ell`. -/
  maxPages : ℕ
deriving Repr, DecidableEq

/-- Explicit 4-word register encoding of `SlotVBADims`. -/
word_enc_structure slotVBADimsWords : SlotVBADims where
  cPerFac : wordWords,
  coDepthG : wordWords,
  baseG : wordWords,
  maxPages : wordWords

instance : WordEncoding SlotVBADims := ⟨4, slotVBADimsWords⟩

/-- Primary layout offsets and widths `(offQuot, quotBits, offVal, valBits, offOcc, offMeta)` for
`SlotPayloadCtx`. -/
structure SlotArrayOffsets where
  /-- Word offset `offQuot p`. -/
  offQuot : ℕ
  /-- Quotient bit width `quotBits p = fullQuotBits U n_max`. -/
  quotBits : ℕ
  /-- Word offset `offVal p`. -/
  offVal : ℕ
  /-- Value bit width `valBits V`. -/
  valBits : ℕ
  /-- Word offset `offOcc p`. -/
  offOcc : ℕ
  /-- Word offset `offMeta p`. -/
  offMeta : ℕ
deriving Repr, DecidableEq

/-- Explicit 6-word register encoding of `SlotArrayOffsets`. -/
word_enc_structure slotArrayOffsetsWords : SlotArrayOffsets where
  offQuot : wordWords,
  quotBits : wordWords,
  offVal : wordWords,
  valBits : wordWords,
  offOcc : wordWords,
  offMeta : wordWords

instance : WordEncoding SlotArrayOffsets := ⟨6, slotArrayOffsetsWords⟩

/-- Unified runtime context for physical-slot payload access and `VarBitArray` instances
(`coVBA` and `offVBA`). -/
structure SlotPayloadCtx where
  /-- Four-Russians lookup table parameters (`AuxRegions 0, 2, 3`). -/
  frp : FRTablesParams
  /-- Slot-router and Zone-2 spillover context. -/
  rc : SlotRouterCtx
  /-- `VarBitArray` sub-chunk dimensions and `cubbiesPerFac`. -/
  dims : SlotVBADims
  /-- Primary `Layout` array offsets and bit-widths. -/
  arrs : SlotArrayOffsets
deriving Repr, DecidableEq

/-- Explicit 26-word left-associated register encoding of `SlotPayloadCtx`. -/
word_enc_structure slotPayloadCtxWords : SlotPayloadCtx where
  frp : frTablesParamsWords,
  rc : slotRouterCtxWords,
  dims : slotVBADimsWords,
  arrs : slotArrayOffsetsWords

instance : WordEncoding SlotPayloadCtx := ⟨26, slotPayloadCtxWords⟩

/-- `LevelTabsParams` (`AuxRegion 1`) projected from `pcx : SlotPayloadCtx`. -/
@[expose] def SlotPayloadCtx.ltp (pcx : SlotPayloadCtx) : LevelTabsParams :=
  ⟨pcx.frp, pcx.rc.offReg 1, pcx.rc.ell⟩

/-- Co-depth `VBAParams` (`instIdx = 0`, `AuxRegions 14..16`) projected from `pcx`. -/
@[expose] def SlotPayloadCtx.coVBA (pcx : SlotPayloadCtx) : VBAParams :=
  ⟨pcx.frp, pcx.dims.coDepthG, pcx.rc.ell, pcx.rc.numCubbies, pcx.rc.offReg 14,
    pcx.rc.regWords, pcx.arrs.offMeta, 0, pcx.dims.maxPages⟩

/-- Slot-offset `VBAParams` (`instIdx = 2`, `AuxRegions 17..19`) projected from `pcx`. -/
@[expose] def SlotPayloadCtx.offVBA (pcx : SlotPayloadCtx) : VBAParams :=
  ⟨pcx.frp, pcx.dims.baseG, pcx.rc.ell, pcx.rc.numCubbies, pcx.rc.offReg 17,
    pcx.rc.regWords, pcx.arrs.offMeta, 2, pcx.dims.maxPages⟩

/-- Word-size safety envelope for `pcx : SlotPayloadCtx` on a `w`-bit Word RAM. -/
structure SlotPayloadEnv (w : ℕ) (pcx : SlotPayloadCtx) : Prop where
  /-- Embedded slot-router envelope. -/
  rcEnv : SlotRouterEnv w pcx.rc
  /-- Embedded co-depth `VarBitArray` envelope. -/
  coEnv : VBAEnv w pcx.coVBA
  /-- Embedded slot-offset `VarBitArray` envelope. -/
  offEnv : VBAEnv w pcx.offVBA
  /-- Shared base word address between `frp` and `rc`. -/
  frp_base_eq : pcx.frp.base = pcx.rc.base
  /-- Positive cubbies-per-facility stride. -/
  cPerFac_pos : 0 < pcx.dims.cPerFac
  /-- Quotient bit-width fits in a machine word. -/
  quotBits_le : pcx.arrs.quotBits ≤ w
  /-- Value bit-width fits in a machine word. -/
  valBits_le : pcx.arrs.valBits ≤ w

/-- Combined `SlotPayloadEnv`, Four-Russians table validity, and frontier allocation bounds for
read-only `SlotPayloadCtx` routines. -/
structure SlotPayloadPre (w : ℕ) (pcx : SlotPayloadCtx) (s : Memory.State) : Prop where
  /-- State-independent word-size safety envelope. -/
  env : SlotPayloadEnv w pcx
  /-- Four-Russians table validity against `s.frontier`. -/
  frpValid : pcx.frp.Valid s.frontier
  /-- All `32` auxiliary regions lie below `s.frontier`. -/
  haAux : pcx.rc.base + pcx.rc.offAux0 + 32 * pcx.rc.regWords ≤ s.frontier
  /-- Primary `Quotients` array lies below `s.frontier`. -/
  haQuot : pcx.rc.base + pcx.arrs.offQuot + packedWords pcx.rc.nMax pcx.arrs.quotBits w ≤
    s.frontier
  /-- Primary `Values` array lies below `s.frontier`. -/
  haVal : pcx.rc.base + pcx.arrs.offVal + packedWords pcx.rc.nMax pcx.arrs.valBits w ≤ s.frontier
  /-- Primary `Occupancy` bitmap array (accessed over `< pcx.rc.nMax`) lies below `s.frontier`. -/
  haOcc : pcx.rc.base + pcx.arrs.offOcc + packedWords pcx.rc.nMax 1 w ≤ s.frontier
  /-- Sliced `SlotMeta` region for all three `VarBitArray` instances lies below `s.frontier`. -/
  haMeta : pcx.rc.base + pcx.arrs.offMeta +
    ((3 * pcx.dims.maxPages) * vbaPageBits pcx.rc.ell) / w + 2 ≤ s.frontier

/-- Pure Zone-1 `sPref` reconstruction from intra-cubby slot `r`, optional bin size `optBinSz`
(`0` when `d = 0`, `P.binSize d` when `1 ≤ d ≤ P.depth`), and in-bin offset `off`. -/
@[expose] def reconstructZ1SPref (r optBinSz off : ℕ) : ℕ :=
  if optBinSz = 0 then off else (r / optBinSz) * optBinSz + off

/-- Exact recovery of `(P.preferredSlot hx).val` via `reconstructZ1SPref` from `P.InBin hx d r`
and the in-bin offset `(P.preferredSlot hx).val % P.binSize d`. -/
theorem reconstructZ1SPref_eq {P : BallsToSlots.KickTree.Params}
    (hx : Fin (2 ^ P.hashBits)) (d : Fin (P.depth + 1)) (r : Fin P.slotCount)
    (hin : P.InBin hx d r) :
    reconstructZ1SPref r.val (if d.val = 0 then 0 else P.binSize d)
      ((P.preferredSlot hx).val % P.binSize d) = (P.preferredSlot hx).val := by
  unfold reconstructZ1SPref
  by_cases hd0 : d.val = 0
  · simp only [hd0, ↓reduceIte]
    have hd : d = ⟨0, Nat.zero_lt_succ P.depth⟩ := Fin.ext hd0
    have hsz : P.binSize d = P.slotCount := by
      rw [hd, BallsToSlots.KickTree.Params.binSize, P.binExp_zero]
    rw [hsz]
    exact Nat.mod_eq_of_lt (P.preferredSlot hx).isLt
  · simp only [hd0, ↓reduceIte]
    have hbs_ne : P.binSize d ≠ 0 := (Nat.two_pow_pos _).ne'
    simp only [hbs_ne, ↓reduceIte]
    unfold BallsToSlots.KickTree.Params.InBin at hin
    rw [hin]
    stride_omega

/-- Pure physical-slot extraction returning `some (ek, val)` on occupied Zone-1 or Zone-2 slots,
and `none` on out-of-range `slot`, zero dimensions, empty occupancy (`occ = 0`),
Zone-1 `co > P.depth`, or Zone-2 `fc ≥ numCubbies`. -/
@[expose] def slotRecordAt (pcx : SlotPayloadCtx) (k : ℕ) (mem : ℕ → ℕ)
    (coArr : ℕ → MiniArray ℕ pcx.dims.coDepthG)
    (offArr : ℕ → MiniArray ℕ pcx.dims.baseG) (slot : ℕ) : Option (EncodedKey × ℕ) :=
  if hslot : slot < pcx.rc.nMax ∧ 0 < pcx.dims.coDepthG ∧ 0 < pcx.dims.baseG ∧
      0 < pcx.dims.cPerFac then
    if readPacked (pcx.rc.base + pcx.arrs.offOcc) 1 pcx.rc.w mem slot = 0 then
      none
    else
      let quot := readPacked (pcx.rc.base + pcx.arrs.offQuot) pcx.arrs.quotBits pcx.rc.w mem slot
      let val := readPacked (pcx.rc.base + pcx.arrs.offVal) pcx.arrs.valBits pcx.rc.w mem slot
      let bWrap := bWrapAt pcx.rc mem slot
      let cubSz := 2 ^ (6 * pcx.rc.ell)
      if slot < pcx.rc.z1Slots then
        let fc := slot / cubSz
        let r := slot % cubSz
        let P := BallsToSlots.KickTree.standardParams (6 * pcx.rc.ell) (cubbyKickDepth k)
        let co := (coArr (slot / pcx.dims.coDepthG)).read
          ⟨slot % pcx.dims.coDepthG, Nat.mod_lt _ hslot.2.1⟩
        let off := (offArr (slot / pcx.dims.baseG)).read
          ⟨slot % pcx.dims.baseG, Nat.mod_lt _ hslot.2.2.1⟩
        if hd_le : co ≤ P.depth then
          let dLvl : Fin (P.depth + 1) := ⟨P.depth - co, by omega⟩
          let optBinSz := if dLvl.val = 0 then 0 else P.binSize dLvl
          let sPref := reconstructZ1SPref r optBinSz off &&& (cubSz - 1)
          some (⟨fc / pcx.dims.cPerFac, fc % pcx.dims.cPerFac, bWrap, sPref, quot⟩, val)
        else none
      else
        let z2Idx := slot - pcx.rc.z1Slots
        let fc := z2SlotFcAt pcx.rc mem z2Idx
        if fc < pcx.rc.numCubbies then
          let sPref := z2SlotSPrefAt pcx.rc mem z2Idx
          some (⟨fc / pcx.dims.cPerFac, fc % pcx.dims.cPerFac, bWrap, sPref, quot⟩, val)
        else none
  else none

/-! ### 2. `O(1)` physical-slot `EncodedKey` reader (`readSlotEKGenProg`) -/

/-- Word-encoded output `(found, val, ek)` of `readSlotEKGenProg`, where `found = 1` represents
`some (ek, val)` and `found = 0` represents `none`. -/
structure SlotReadOut where
  /-- Occupancy/validity flag (`1` = occupied and valid, `0` = empty/out-of-range). -/
  found : ℕ
  /-- Stored `valBits`-bit value word when `found = 1`. -/
  val : ℕ
  /-- Reconstructed `EncodedKey` when `found = 1`. -/
  ek : EncodedKey
deriving DecidableEq

/-- Explicit 7-word left-associated register encoding of `SlotReadOut`. -/
word_enc_structure slotReadOutWords : SlotReadOut where
  found : wordWords,
  val : wordWords,
  ek : encEncodedKey

instance : WordEncoding SlotReadOut := ⟨7, slotReadOutWords⟩

/-- Canonical conversion of `Option (EncodedKey × ℕ)` into `SlotReadOut`. -/
@[expose] def SlotReadOut.ofRecord : Option (EncodedKey × ℕ) → SlotReadOut
  | none => ⟨0, 0, ⟨0, 0, 0, 0, 0⟩⟩
  | some (ek, val) => ⟨1, val, ek⟩

private structure SlotSubInput where
  pcx : SlotPayloadCtx
  idx : ℕ
  quot : ℕ
  val : ℕ
  bWrap : ℕ

private word_enc_structure slotSubInputWords : SlotSubInput where
  pcx : slotPayloadCtxWords,
  idx : wordWords,
  quot : wordWords,
  val : wordWords,
  bWrap : wordWords

private theorem auxReg_le_frontier {w : ℕ} {pcx : SlotPayloadCtx} {s : Memory.State}
    (hpre : SlotPayloadPre w pcx s) (r : ℕ) {span k : ℕ} (hspan : span ≤ k * pcx.rc.regWords)
    (hrk : r + k ≤ 32) :
    pcx.rc.base + pcx.rc.offReg r + span ≤ s.frontier := by
  have := hpre.haAux
  dsimp only [SlotRouterCtx.offReg]
  nlinarith

/-- Level-table auxiliary region width bound: `packedWords (rc.ell + 2) rc.ell w ≤ rc.regWords`
whenever `0 < rc.numCubbies`. -/
theorem ltp_packedWords_le {w : ℕ} {rc : SlotRouterCtx} (hrc : SlotRouterEnv w rc)
    (hpos : 0 < rc.numCubbies) :
    packedWords (rc.ell + 2) rc.ell w ≤ rc.regWords := by
  have hEq := hrc.w_eq
  have hell := hrc.ell_ge
  have hsq : (rc.ell + 2) * rc.ell ≤ 2 ^ (2 * rc.ell) :=
    (Nat.mul_le_mul (Nat.add_two_le_two_pow (by omega)) Nat.lt_two_pow_self.le).trans_eq
      ((Nat.pow_add 2 rc.ell rc.ell).symm.trans (congrArg (2 ^ ·) (Nat.two_mul rc.ell).symm))
  have hbits : (rc.ell + 2) * rc.ell ≤ rc.nMax :=
    (hsq.trans (Nat.pow_le_pow_right two_pos (by omega))).trans
      ((Nat.le_mul_of_pos_left _ hpos).trans hrc.z1Slots_le)
  refine (?_ : _ ≤ packedWords rc.nMax 1 w).trans hrc.reg_nMax_1
  unfold packedWords
  exact Nat.add_le_add_right (Nat.div_le_div_right (by omega)) 2

private theorem ltpEnv_of_env {w : ℕ} {pcx : SlotPayloadCtx} (henv : SlotPayloadEnv w pcx)
    (hpos : 0 < pcx.rc.numCubbies) : LevelTabsEnv w pcx.ltp := by
  have hrc := henv.rcEnv
  have hell := hrc.ell_ge
  have hpw := ltp_packedWords_le hrc hpos
  have hle : pcx.ltp.frp.base + pcx.ltp.offLvl + packedWords (pcx.ltp.ell + 2) pcx.ltp.ell w ≤
      pcx.rc.base + pcx.rc.offAux0 + 32 * pcx.rc.regWords := by
    dsimp only [SlotPayloadCtx.ltp, SlotRouterCtx.offReg]
    rw [henv.frp_base_eq]
    stride_omega
  have := henv.coEnv.ell_mul_lt_b
  have := henv.coEnv.ptrBits_lt_w
  dsimp only [SlotPayloadCtx.coVBA] at *
  refine ⟨henv.coEnv.w_eq, hell, ?_, ?_, hrc.auxEnd_fits.of_le hle⟩
  · dsimp only [SlotPayloadCtx.ltp]
    omega
  · dsimp only [SlotPayloadCtx.ltp]
    omega

/-- Project the two `VarBitArray` preconditions (`coVBA`, `offVBA`) and `LevelTabsPre` from
`SlotPayloadPre` whenever `0 < pcx.rc.numCubbies`. -/
theorem vbaPre_of_pre {w : ℕ} {pcx : SlotPayloadCtx} {s : Memory.State}
    (hpre : SlotPayloadPre w pcx s) (hpos : 0 < pcx.rc.numCubbies) :
    VBAPre w pcx.coVBA s ∧ VBAPre w pcx.offVBA s ∧ LevelTabsPre w pcx.ltp s := by
  have hbase := hpre.env.frp_base_eq
  have hhaM := hpre.haMeta
  have haL : pcx.ltp.frp.base + pcx.ltp.offLvl +
      packedWords (pcx.ltp.ell + 2) pcx.ltp.ell w ≤ s.frontier :=
    hbase ▸ auxReg_le_frontier hpre 1 (k := 1)
      ((ltp_packedWords_le hpre.env.rcEnv hpos).trans_eq (Nat.one_mul _).symm) (by decide)
  have hcoA : pcx.coVBA.frp.base + pcx.coVBA.offAux + 3 * pcx.coVBA.regWords ≤ s.frontier :=
    hbase ▸ auxReg_le_frontier hpre 14 (k := 3) le_rfl (by decide)
  have hoffA : pcx.offVBA.frp.base + pcx.offVBA.offAux + 3 * pcx.offVBA.regWords ≤ s.frontier :=
    hbase ▸ auxReg_le_frontier hpre 17 (k := 3) le_rfl (by decide)
  have hm0 : ((0 + 1) * pcx.dims.maxPages) * vbaPageBits pcx.rc.ell ≤
      (3 * pcx.dims.maxPages) * vbaPageBits pcx.rc.ell :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
  have hcoM : pcx.coVBA.frp.base + pcx.coVBA.offMeta +
      (((pcx.coVBA.instIdx + 1) * pcx.coVBA.maxPages) * vbaPageBits pcx.coVBA.ell) /
        w + 2 ≤ s.frontier := by
    dsimp only [SlotPayloadCtx.coVBA]
    have hdiv := Nat.div_le_div_right (c := w) hm0
    omega
  have hoffM : pcx.offVBA.frp.base + pcx.offVBA.offMeta +
      (((pcx.offVBA.instIdx + 1) * pcx.offVBA.maxPages) * vbaPageBits pcx.offVBA.ell) /
        w + 2 ≤ s.frontier := by
    dsimp only [SlotPayloadCtx.offVBA]
    rw [show (2 + 1 : ℕ) = 3 by decide]
    omega
  exact ⟨⟨hpre.env.coEnv, hpre.frpValid, hcoA, hcoM⟩,
    ⟨hpre.env.offEnv, hpre.frpValid, hoffA, hoffM⟩,
    ⟨ltpEnv_of_env hpre.env hpos, hpre.frpValid, haL⟩⟩

private theorem slot_lt_vbaTotal {G numCubbies ell slot : ℕ}
    (hdvd : G ∣ 2 ^ (6 * ell)) (hslot : slot < numCubbies * 2 ^ (6 * ell)) :
    slot < numCubbies * (2 ^ (6 * ell) / G) * G := by
  rw [Nat.mul_assoc, Nat.div_mul_cancel hdvd]
  exact hslot

private def readSlotZ1SubProg (d : SlotSubInput) : Memory.Prog SlotReadOut := do
  let pcx := d.pcx
  let rc := pcx.rc
  let dims := pcx.dims
  let z0 ← pure 0
  let c1 ← pure 1
  let emptyOut ← pure (SlotReadOut.mk z0 z0 (EncodedKey.mk z0 z0 z0 z0 z0))
  if 0 < dims.cPerFac then
    let e6 ← pure (6 * rc.ell)
    if e6 < rc.w then
      let cubSz ← pure (1 <<< e6)
      let maskCub ← pure (cubSz - 1)
      let z1 ← pure (rc.numCubbies * cubSz)
      if d.idx < z1 then
        let fc ← pure (d.idx >>> e6)
        let r ← pure (d.idx &&& maskCub)
        let fac ← pure (fc / dims.cPerFac)
        let cLoc ← pure (fc % dims.cPerFac)
        let off1 ← pure (rc.offAux0 + rc.regWords)
        let off14 ← pure (rc.offAux0 + 14 * rc.regWords)
        let off17 ← pure (rc.offAux0 + 17 * rc.regWords)
        let i2 ← pure 2
        let D ← readCubbyDepthGenProg (LevelTabsParams.mk pcx.frp off1 rc.ell)
        let co ← vbaReadGenProg (VBAParams.mk pcx.frp dims.coDepthG rc.ell rc.numCubbies
          off14 rc.regWords pcx.arrs.offMeta z0 dims.maxPages, d.idx)
        let off ← vbaReadGenProg (VBAParams.mk pcx.frp dims.baseG rc.ell rc.numCubbies
          off17 rc.regWords pcx.arrs.offMeta i2 dims.maxPages, d.idx)
        if co ≤ D then
          let dVal ← pure (D - co)
          let optBinSz ← readCubbyOptBinSizeGenProg
            (LevelTabsParams.mk pcx.frp off1 rc.ell, dVal)
          if optBinSz = 0 then
            let rawSP ← pure (off &&& maskCub)
            pure (SlotReadOut.mk c1 d.val ⟨fac, cLoc, d.bWrap, rawSP, d.quot⟩)
          else
            let q ← pure (r / optBinSz)
            let baseBin ← pure (q * optBinSz)
            let offM ← pure (off &&& maskCub)
            let rawSP ← pure ((baseBin + offM) &&& maskCub)
            pure (SlotReadOut.mk c1 d.val ⟨fac, cLoc, d.bWrap, rawSP, d.quot⟩)
        else pure emptyOut
      else pure emptyOut
    else pure emptyOut
  else pure emptyOut

/-- Frontier monotonicity for `SlotPayloadPre`. -/
theorem slotPayloadPre_mono {w : ℕ} {pcx : SlotPayloadCtx} {s s' : Memory.State}
    (hs : s.frontier ≤ s'.frontier) (hpre : SlotPayloadPre w pcx s) :
    SlotPayloadPre w pcx s' :=
  ⟨hpre.env, hpre.frpValid.mono hs, hpre.haAux.trans hs, hpre.haQuot.trans hs,
    hpre.haVal.trans hs, hpre.haOcc.trans hs, hpre.haMeta.trans hs⟩

private theorem slotRouter_realize_bounds {w : ℕ} {rc : SlotRouterCtx} (hrc : SlotRouterEnv w rc) :
    (0 < rc.w) ∧ (65 ≤ rc.ell) ∧ (16 * rc.ell < rc.w) ∧ (2 < 2 ^ rc.w) ∧
      (1 <<< (6 * rc.ell) = 2 ^ (6 * rc.ell)) ∧ (2 ^ (6 * rc.ell) < 2 ^ rc.w) ∧
      (rc.z1Slots < 2 ^ rc.w) ∧ (rc.nMax < 2 ^ rc.w) ∧ (rc.w < 2 ^ rc.w) := by
  have hEq := hrc.w_eq
  have hw := hrc.w_pos
  have hell := hrc.ell_ge
  have h16e := hrc.ell16_lt
  have hcub := hrc.cubbiesSucc_lt
  have hn := hrc.nMax_lt.trans_le (Nat.pow_le_pow_right two_pos hrc.ptrB_le)
  subst hEq
  refine ⟨hw, hell, h16e,
    (by decide : 2 < 2 ^ 2).trans_le (Nat.pow_le_pow_right two_pos (by omega)),
    Nat.one_shiftLeft _,
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans_lt hcub,
    (Nat.mul_le_mul_right _ (Nat.le_succ _)).trans_lt hcub,
    hn, @Nat.lt_two_pow_self rc.w⟩

private theorem realizesBounded_readSlotZ1Sub :
    RealizesBounded .exact readSlotZ1SubProg slotSubInputWords slotReadOutWords
      (fun w d s => SlotPayloadPre w d.pcx s) (fun _ _ => 0) := by
  unfold readSlotZ1SubProg
  realize [realizesBounded_readCubbyDepthGen, realizesBounded_vbaReadGen,
    realizesBounded_readCubbyOptBinSizeGen]
  all_goals
    have hEq := h.env.rcEnv.w_eq
    subst hEq
    obtain ⟨hw, hell, h16e, hw2, h1_6e, hcub_w, hz1_w, _, hw_pow⟩ :=
      slotRouter_realize_bounds h.env.rcEnv
    have hz1_prod : d.pcx.rc.numCubbies * 2 ^ (6 * d.pcx.rc.ell) < 2 ^ d.pcx.rc.w := hz1_w
    have haAux := h.haAux
    have hsf : s.frontier < 2 ^ d.pcx.rc.w := hmem.frontier_fits
    have h2_6e : 2 ^ (6 * d.pcx.rc.ell) + 2 ^ (6 * d.pcx.rc.ell) ≤ 2 ^ d.pcx.rc.w :=
      ((Nat.mul_two _).symm.trans (Nat.pow_succ 2 (6 * d.pcx.rc.ell)).symm).trans_le
        (Nat.pow_le_pow_right two_pos (by omega))
  all_goals first
    | (have hpos : 0 < d.pcx.rc.numCubbies := Nat.pos_of_ne_zero fun h0 => by
         simp only [h0, zero_mul, Nat.not_lt_zero] at *
       obtain ⟨hco, hoff, _⟩ := vbaPre_of_pre h hpos
       first
         | exact (by simpa only [SlotPayloadCtx.ltp, SlotRouterCtx.offReg, Nat.one_mul] using
             ltpEnv_of_env h.env hpos)
         | exact hco.mono (Memory.frontier_le_clientState (w := 0) _ _)
         | exact (hoff.mono (Memory.frontier_le_clientState (w := 0) _ _)).mono
             (Memory.frontier_le_clientState (w := 0) _ _))
    | (rw [h1_6e] at *
       first
         | exact hcub_w
         | exact Nat.one_le_two_pow
         | exact ((Nat.div_mul_le_self _ _).trans_lt
             (Nat.and_two_pow_sub_one_lt _ _)).trans hcub_w
         | exact (Nat.add_lt_add ((Nat.div_mul_le_self _ _).trans_lt
             (Nat.and_two_pow_sub_one_lt _ _)) (Nat.and_two_pow_sub_one_lt _ _)).trans_le h2_6e
         | fits
         | omega)

private theorem readSlotZ1SubProg_framedTriple {w : ℕ} {pcx : SlotPayloadCtx} {k : ℕ}
    {s : Memory.State} (hpre : SlotPayloadPre w pcx s)
    (hfr_rep : FRTablesRep pcx.frp s.mem) (hlvl_rep : LevelTabsRep pcx.ltp k s.mem)
    {coArr : ℕ → MiniArray ℕ pcx.dims.coDepthG} {offArr : ℕ → MiniArray ℕ pcx.dims.baseG}
    (hco_rep : VarBitArrayRep pcx.coVBA coArr s.mem)
    (hoff_rep : VarBitArrayRep pcx.offVBA offArr s.mem)
    {slot : ℕ} (quot val bWrap : ℕ) (hz1 : slot < pcx.rc.z1Slots) :
    let cubSz := 2 ^ (6 * pcx.rc.ell)
    let P := BallsToSlots.KickTree.standardParams (6 * pcx.rc.ell) (cubbyKickDepth k)
    let hcG : 0 < pcx.dims.coDepthG := (by decide : 0 < 2).trans_le hpre.env.coEnv.G_ge
    let hbG : 0 < pcx.dims.baseG := (by decide : 0 < 2).trans_le hpre.env.offEnv.G_ge
    let co := (coArr (slot / pcx.dims.coDepthG)).read ⟨slot % pcx.dims.coDepthG, Nat.mod_lt _ hcG⟩
    let off := (offArr (slot / pcx.dims.baseG)).read ⟨slot % pcx.dims.baseG, Nat.mod_lt _ hbG⟩
    Memory.FramedTriple w s (readSlotZ1SubProg ⟨pcx, slot, quot, val, bWrap⟩) 24 ∅
      fun res t => t = s ∧ res = SlotReadOut.ofRecord (
        if hd_le : co ≤ P.depth then
          let dLvl : Fin (P.depth + 1) := ⟨P.depth - co, by omega⟩
          let optBinSz := if dLvl.val = 0 then 0 else P.binSize dLvl
          let sPref := reconstructZ1SPref (slot % cubSz) optBinSz off &&& (cubSz - 1)
          some (⟨slot / cubSz / pcx.dims.cPerFac, slot / cubSz % pcx.dims.cPerFac,
            bWrap, sPref, quot⟩, val)
        else none) := by
  have hrc := hpre.env.rcEnv
  have hEq := hrc.w_eq
  have hpos_nc : 0 < pcx.rc.numCubbies := Nat.pos_of_ne_zero fun h0 => by
    simp only [SlotRouterCtx.z1Slots, h0, zero_mul, Nat.not_lt_zero] at hz1
  obtain ⟨hcoPre, hoffPre, hltpPre⟩ := vbaPre_of_pre hpre hpos_nc
  have hcG : 0 < pcx.dims.coDepthG := (by decide : 0 < 2).trans_le hpre.env.coEnv.G_ge
  have hbG : 0 < pcx.dims.baseG := (by decide : 0 < 2).trans_le hpre.env.offEnv.G_ge
  have h1_6e : 1 <<< (6 * pcx.rc.ell) = 2 ^ (6 * pcx.rc.ell) := Nat.one_shiftLeft _
  have hz1_prog : pcx.rc.numCubbies * (1 <<< (6 * pcx.rc.ell)) = pcx.rc.z1Slots :=
    congrArg (pcx.rc.numCubbies * ·) h1_6e
  have h16e := hrc.ell16_lt
  have hw_lt : 6 * pcx.rc.ell < pcx.rc.w := hEq ▸ (by omega)
  dsimp only [SlotPayloadCtx.ltp, SlotPayloadCtx.coVBA, SlotPayloadCtx.offVBA,
    SlotRouterCtx.offReg] at hltpPre hcoPre hoffPre hlvl_rep hco_rep hoff_rep
  rw [Nat.one_mul] at hltpPre hlvl_rep
  unfold readSlotZ1SubProg
  dsimp only
  simp only [hpre.env.cPerFac_pos, hw_lt, hz1_prog, hz1, pure_bind, ↓reduceIte]
  refine Memory.FramedTriple.call_eq
    ((framedTriple_readCubbyDepthGen hltpPre.1 hlvl_rep hltpPre.2.2).mono le_rfl
      fun _ _ h => ⟨h.2, h.1⟩) (Set.empty_subset _) (c₂ := 22) ?_
  refine Memory.FramedTriple.call_eq
    ((framedTriple_vbaReadGen hcoPre hfr_rep hco_rep
      (slot_lt_vbaTotal hpre.env.coEnv.G_dvd hz1)).mono le_rfl fun _ _ h => ⟨h.2, h.1⟩)
    (Set.empty_subset _) (c₂ := 12) ?_
  refine Memory.FramedTriple.call_eq
    ((framedTriple_vbaReadGen hoffPre hfr_rep hoff_rep
      (slot_lt_vbaTotal hpre.env.offEnv.G_dvd hz1)).mono le_rfl fun _ _ h => ⟨h.2, h.1⟩)
    (Set.empty_subset _) (c₂ := 2) ?_
  set P := BallsToSlots.KickTree.standardParams (6 * pcx.rc.ell) (cubbyKickDepth k)
  set co := (coArr (slot / pcx.dims.coDepthG)).read ⟨slot % pcx.dims.coDepthG, Nat.mod_lt _ hcG⟩
  by_cases hco : co ≤ P.depth
  · rw [ite_eq_left hco, dite_eq_left hco]
    dsimp only [SlotReadOut.ofRecord]
    let dFin : Fin (P.depth + 1) := ⟨P.depth - co, Nat.lt_succ_of_le (Nat.sub_le _ _)⟩
    refine Memory.FramedTriple.call_eq
      ((framedTriple_readCubbyOptBinSizeGen hltpPre.1 hlvl_rep hltpPre.2.2 dFin).mono le_rfl
        fun _ _ h => ⟨h.2, h.1⟩) (Set.empty_subset _) (c₂ := 0) ?_
    have hsh : slot >>> (6 * pcx.rc.ell) = slot / 2 ^ (6 * pcx.rc.ell) :=
      Nat.shiftRight_eq_div_pow _ _
    unfold reconstructZ1SPref
    framed_triple
    · rename_i hopt0
      dsimp only [dFin, P, co] at hopt0
      simp only [hopt0, ↓reduceIte, h1_6e, hsh, and_self]
    · rename_i hopt_ne
      dsimp only [dFin, P, co] at hopt_ne
      simp only [ite_eq_right hopt_ne, h1_6e, hsh]
      refine ⟨trivial, ?_⟩
      congr 2
      dsimp only [dFin, P, co]
      simp only [Nat.and_two_pow_sub_one_eq_mod, Nat.add_mod_mod]
  · rw [ite_eq_right hco, dite_eq_right hco]
    dsimp only [SlotReadOut.ofRecord]
    framed_triple

private theorem clientResult_readSlotZ1Sub_bounds (d : SlotSubInput) (s : Memory.State)
    (hfound : ((Memory.spec 0).clientResult s (readSlotZ1SubProg d)).found ≠ 0) :
    0 < d.pcx.dims.cPerFac ∧
    ((Memory.spec 0).clientResult s (readSlotZ1SubProg d)).ek.fac * d.pcx.dims.cPerFac +
      ((Memory.spec 0).clientResult s (readSlotZ1SubProg d)).ek.cLocal < d.pcx.rc.numCubbies ∧
    ((Memory.spec 0).clientResult s (readSlotZ1SubProg d)).ek.cLocal < d.pcx.dims.cPerFac ∧
    ((Memory.spec 0).clientResult s (readSlotZ1SubProg d)).ek.bWrap = d.bWrap ∧
    ((Memory.spec 0).clientResult s (readSlotZ1SubProg d)).ek.sPref < 2 ^ (6 * d.pcx.rc.ell) ∧
    ((Memory.spec 0).clientResult s (readSlotZ1SubProg d)).ek.quot = d.quot := by
  unfold readSlotZ1SubProg at hfound ⊢
  dsimp only at hfound ⊢
  simp only [pure_bind] at hfound ⊢
  split_ifs at hfound ⊢ with hcPF _ hz1
  · have hfc : d.idx >>> (6 * d.pcx.rc.ell) < d.pcx.rc.numCubbies := by
      rw [Nat.one_shiftLeft] at hz1
      rw [Nat.shiftRight_eq_div_pow]
      stride_omega
    rw [StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_bind,
      StateTransitionSpec.clientResult_bind] at hfound ⊢
    split_ifs at hfound ⊢ with hco
    · rw [StateTransitionSpec.clientResult_bind] at hfound ⊢
      split_ifs at hfound ⊢
      all_goals rw [StateTransitionSpec.clientResult_pure] at hfound ⊢
      all_goals
        refine ⟨hcPF, ?_, Nat.mod_lt _ hcPF, rfl, ?_, rfl⟩
        · stride_omega
        · rw [Nat.one_shiftLeft]
          exact Nat.and_two_pow_sub_one_lt _ _
    · exact absurd rfl hfound
  all_goals exact absurd rfl hfound

attribute [irreducible] readSlotZ1SubProg

private def readSlotZ2SubProg (d : SlotSubInput) : Memory.Prog SlotReadOut := do
  let pcx := d.pcx
  let rc := pcx.rc
  let dims := pcx.dims
  let z0 ← pure 0
  let c1 ← pure 1
  let emptyOut ← pure (SlotReadOut.mk z0 z0 (EncodedKey.mk z0 z0 z0 z0 z0))
  if 0 < dims.cPerFac then
    let e6 ← pure (6 * rc.ell)
    if e6 < rc.w then
      let cubSz ← pure (1 <<< e6)
      let z1 ← pure (rc.numCubbies * cubSz)
      if z1 ≤ rc.nMax then
        let cap ← pure (rc.nMax - z1)
        if d.idx < cap then do
          let off7 ← pure (rc.offAux0 + 7 * rc.regWords)
          let off23 ← pure (rc.offAux0 + 23 * rc.regWords)
          let fc ← readPackedGenProg (((rc.base, off7), (rc.ptrB, rc.w)), d.idx)
          if fc < rc.numCubbies then do
            let sPref ← readPackedGenProg (((rc.base, off23), (e6, rc.w)), d.idx)
            let fac ← pure (fc / dims.cPerFac)
            let cLoc ← pure (fc % dims.cPerFac)
            pure (SlotReadOut.mk c1 d.val ⟨fac, cLoc, d.bWrap, sPref, d.quot⟩)
          else pure emptyOut
        else pure emptyOut
      else pure emptyOut
    else pure emptyOut
  else pure emptyOut

private theorem realizesBounded_readSlotZ2Sub :
    RealizesBounded .exact readSlotZ2SubProg slotSubInputWords slotReadOutWords
      (fun w d s => SlotPayloadPre w d.pcx s) (fun _ _ => 0) := by
  unfold readSlotZ2SubProg
  realize [realizesBounded_readPackedGen]
  all_goals
    have hrc := h.env.rcEnv
    have hEq := hrc.w_eq
    have hz1_eq : d.pcx.rc.numCubbies * (1 <<< (6 * d.pcx.rc.ell)) = d.pcx.rc.z1Slots :=
      congrArg (d.pcx.rc.numCubbies * ·) (Nat.one_shiftLeft _)
    have hcap_eq : d.pcx.rc.nMax - d.pcx.rc.z1Slots = d.pcx.rc.z2Cap := rfl
    simp only [hz1_eq, hcap_eq] at *
    subst hEq
    obtain ⟨hw, hell, h16e, hw2, _, hcub_w, hz1_w, hn_w, hw_pow⟩ :=
      slotRouter_realize_bounds hrc
    have hpBw := hrc.ptrB_le
    have hsf : s.frontier < 2 ^ d.pcx.rc.w := hmem.frontier_fits
    have hz2_w : d.pcx.rc.z2Cap < 2 ^ d.pcx.rc.w := (Nat.sub_le _ _).trans_lt hn_w
    have hnc_w : d.pcx.rc.numCubbies < 2 ^ d.pcx.rc.w := h.env.coEnv.numCubbies_lt_two_pow_w
    have hfr7 : Fits d.pcx.rc.w (d.pcx.rc.base + (d.pcx.rc.offAux0 + 7 * d.pcx.rc.regWords) +
        packedWords d.pcx.rc.z2Cap d.pcx.rc.ptrB d.pcx.rc.w) :=
      hmem.frontier_fits.of_le (auxReg_le_frontier h 7 (k := 1)
        (hrc.reg_z2Cap_ptrB.trans_eq (Nat.one_mul _).symm) (by decide))
    have hfr23 : Fits d.pcx.rc.w (d.pcx.rc.base + (d.pcx.rc.offAux0 + 23 * d.pcx.rc.regWords) +
        packedWords d.pcx.rc.z2Cap (6 * d.pcx.rc.ell) d.pcx.rc.w) :=
      hmem.frontier_fits.of_le (auxReg_le_frontier h 23 (k := 1)
        (hrc.reg_z2Cap_6e.trans_eq (Nat.one_mul _).symm) (by decide))
  all_goals first
    | exact ⟨d.pcx.rc.z2Cap, rfl, hw, hpBw, by omega, hfr7⟩
    | exact ⟨d.pcx.rc.z2Cap, rfl, hw, by omega, by omega, hfr23⟩
    | fits
    | omega

private theorem readSlotZ2SubProg_framedTriple {w : ℕ} {pcx : SlotPayloadCtx}
    {s : Memory.State} (hpre : SlotPayloadPre w pcx s) {z2Idx : ℕ} (quot val bWrap : ℕ)
    (hz2 : z2Idx < pcx.rc.z2Cap) :
    Memory.FramedTriple w s (readSlotZ2SubProg ⟨pcx, z2Idx, quot, val, bWrap⟩) 4 ∅
      fun res t => t = s ∧ res = SlotReadOut.ofRecord (
        let fc := z2SlotFcAt pcx.rc s.mem z2Idx
        if fc < pcx.rc.numCubbies then
          let sPref := z2SlotSPrefAt pcx.rc s.mem z2Idx
          some (⟨fc / pcx.dims.cPerFac, fc % pcx.dims.cPerFac, bWrap, sPref, quot⟩, val)
        else none) := by
  have hrc := hpre.env.rcEnv
  have hEq := hrc.w_eq
  have hw := hrc.w_pos
  have h16e := hrc.ell16_lt
  have hz1_prog : pcx.rc.numCubbies * (1 <<< (6 * pcx.rc.ell)) = pcx.rc.z1Slots :=
    congrArg (pcx.rc.numCubbies * ·) (Nat.one_shiftLeft _)
  have hcap_prog : pcx.rc.nMax - pcx.rc.z1Slots = pcx.rc.z2Cap := rfl
  subst hEq
  have ha7 := auxReg_le_frontier hpre 7 (k := 1)
    (hrc.reg_z2Cap_ptrB.trans_eq (Nat.one_mul _).symm) (by decide)
  have ha23 := auxReg_le_frontier hpre 23 (k := 1)
    (hrc.reg_z2Cap_6e.trans_eq (Nat.one_mul _).symm) (by decide)
  have hft7 := framedTriple_readPackedGen hw hz2 ha7
  have hft23 := framedTriple_readPackedGen hw hz2 ha23
  have hw_lt : 6 * pcx.rc.ell < pcx.rc.w := by omega
  unfold readSlotZ2SubProg
  dsimp only
  simp only [hpre.env.cPerFac_pos, hw_lt, hz1_prog, hrc.z1Slots_le, hcap_prog, hz2, pure_bind,
    ↓reduceIte]
  refine Memory.FramedTriple.call_eq hft7 (Set.empty_subset _) (c₂ := 2) ?_
  have hfc_eq : readPacked (pcx.rc.base + pcx.rc.offReg 7)
      pcx.rc.ptrB pcx.rc.w s.mem z2Idx = z2SlotFcAt pcx.rc s.mem z2Idx := rfl
  rw [hfc_eq]
  by_cases hfc : z2SlotFcAt pcx.rc s.mem z2Idx < pcx.rc.numCubbies
  · simp only [hfc, ↓reduceIte, SlotReadOut.ofRecord]
    refine Memory.FramedTriple.call_eq hft23 (Set.empty_subset _) (c₂ := 0) ?_
    framed_triple
  · simp only [hfc, ↓reduceIte, SlotReadOut.ofRecord]
    framed_triple

private theorem clientResult_readSlotZ2Sub_bounds (d : SlotSubInput) (s : Memory.State)
    (hfound : ((Memory.spec 0).clientResult s (readSlotZ2SubProg d)).found ≠ 0) :
    0 < d.pcx.dims.cPerFac ∧
    ((Memory.spec 0).clientResult s (readSlotZ2SubProg d)).ek.fac * d.pcx.dims.cPerFac +
      ((Memory.spec 0).clientResult s (readSlotZ2SubProg d)).ek.cLocal < d.pcx.rc.numCubbies ∧
    ((Memory.spec 0).clientResult s (readSlotZ2SubProg d)).ek.cLocal < d.pcx.dims.cPerFac ∧
    ((Memory.spec 0).clientResult s (readSlotZ2SubProg d)).ek.bWrap = d.bWrap ∧
    ((Memory.spec 0).clientResult s (readSlotZ2SubProg d)).ek.sPref < 2 ^ (6 * d.pcx.rc.ell) ∧
    ((Memory.spec 0).clientResult s (readSlotZ2SubProg d)).ek.quot = d.quot := by
  unfold readSlotZ2SubProg at hfound ⊢
  simp only [pure_bind] at hfound ⊢
  split_ifs at hfound ⊢ with hcPF _ _ _
  any_goals exact absurd rfl hfound
  rw [StateTransitionSpec.clientResult_bind] at hfound ⊢
  split_ifs at hfound ⊢ with hfc
  · rw [StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_pure] at hfound ⊢
    refine ⟨hcPF, by stride_omega, Nat.mod_lt _ hcPF, rfl, ?_, rfl⟩
    dsimp only [readPackedGenProg]
    rw [clientResult_readPackedProg]
    exact BitPackedArray.readPacked_lt _ _ _ _ _
  · exact absurd rfl hfound

attribute [irreducible] readSlotZ2SubProg

/-- Non-exposed `O(1)` Word-RAM subroutine reading `SlotReadOut` from physical slot `d.2` of
`d.1 : SlotPayloadCtx` (`cost ≤ 32`). -/
def readSlotEKGenProg : SlotPayloadCtx × ℕ → Memory.Prog SlotReadOut
  | (pcx, slot) => do
    let rc := pcx.rc
    let arrs := pcx.arrs
    let dims := pcx.dims
    let z0 ← pure 0
    let c1 ← pure 1
    let emptyOut ← pure (SlotReadOut.mk z0 z0 (EncodedKey.mk z0 z0 z0 z0 z0))
    if slot < rc.nMax then
      if 0 < dims.cPerFac then
        let e6 ← pure (6 * rc.ell)
        if e6 < rc.w then
          let cubSz ← pure (1 <<< e6)
          let z1 ← pure (rc.numCubbies * cubSz)
          if z1 ≤ rc.nMax then
            let occ ← readPackedGenProg (((rc.base, arrs.offOcc), (c1, rc.w)), slot)
            if occ = 0 then
              pure emptyOut
            else do
              let quot ← readPackedGenProg (((rc.base, arrs.offQuot), (arrs.quotBits, rc.w)), slot)
              let val ← readPackedGenProg (((rc.base, arrs.offVal), (arrs.valBits, rc.w)), slot)
              let off4 ← pure (rc.offAux0 + 4 * rc.regWords)
              let bWrap ← readPackedGenProg (((rc.base, off4), (c1, rc.w)), slot)
              if slot < z1 then
                readSlotZ1SubProg ⟨pcx, slot, quot, val, bWrap⟩
              else
                let z2Idx ← pure (slot - z1)
                readSlotZ2SubProg ⟨pcx, z2Idx, quot, val, bWrap⟩
          else pure emptyOut
        else pure emptyOut
      else pure emptyOut
    else pure emptyOut

/-- Uniform parameter-free frontier-bounded `RealizesBounded .exact` (`¬ReadsWidth`) certificate
for `readSlotEKGenProg`. -/
theorem realizesBounded_readSlotEKGen :
    RealizesBounded .exact readSlotEKGenProg
      (WordEncoding.encode (α := SlotPayloadCtx × ℕ)) (WordEncoding.encode (α := SlotReadOut))
      (fun w d s => SlotPayloadPre w d.1 s) (fun _ _ => 0) := by
  unfold readSlotEKGenProg
  realize [realizesBounded_readPackedGen, realizesBounded_readSlotZ1Sub,
    realizesBounded_readSlotZ2Sub]
  all_goals
    rcases d with ⟨pcx, slot⟩
    have hrc := h.env.rcEnv
    have hEq := hrc.w_eq
    have hz1_eq : pcx.rc.numCubbies * (1 <<< (6 * pcx.rc.ell)) = pcx.rc.z1Slots :=
      congrArg (pcx.rc.numCubbies * ·) (Nat.one_shiftLeft _)
    simp only [hz1_eq] at *
    subst hEq
    obtain ⟨hw, hell, h16e, hw2, _, hcub_w, hz1_w, hn_w, hw_pow⟩ :=
      slotRouter_realize_bounds hrc
    have hqB_w := h.env.quotBits_le
    have hvB_w := h.env.valBits_le
    have hsf : s.frontier < 2 ^ pcx.rc.w := hmem.frontier_fits
    have haB : pcx.rc.base + (pcx.rc.offAux0 + 4 * pcx.rc.regWords) +
        packedWords pcx.rc.nMax 1 pcx.rc.w ≤ s.frontier :=
      auxReg_le_frontier h 4 (k := 1)
        (hrc.reg_nMax_1.trans_eq (Nat.one_mul _).symm) (by decide)
  all_goals first
    | exact ⟨pcx.rc.nMax, rfl, hw, hw, by omega, hmem.frontier_fits.of_le h.haOcc⟩
    | exact ⟨pcx.rc.nMax, rfl, hw, hqB_w, by omega, hmem.frontier_fits.of_le h.haQuot⟩
    | exact ⟨pcx.rc.nMax, rfl, hw, hvB_w, by omega, hmem.frontier_fits.of_le h.haVal⟩
    | exact ⟨pcx.rc.nMax, rfl, hw, hw, by omega, hmem.frontier_fits.of_le haB⟩
    | refine slotPayloadPre_mono ?_ h
    | fits
    | omega
  all_goals
    iterate 4 refine le_trans ?_ (Memory.frontier_le_clientState (w := 0) _ _)
    exact le_rfl

private theorem slotReadOut_val_lt {P : Prop} [Decidable P] {ek : P → EncodedKey}
    {v M : ℕ} (hv : v < M) :
    (SlotReadOut.ofRecord (if h : P then some (ek h, v) else none)).val < M := by
  by_cases h : P
  · simp only [h, ↓reduceDIte, SlotReadOut.ofRecord]
    exact hv
  · simp only [h, ↓reduceDIte, SlotReadOut.ofRecord]
    exact Nat.zero_lt_of_lt hv

/-- **Read-only `Memory.FramedTriple` specification of `readSlotEKGenProg`**: preserves `s`,
issues empty-frame read-only steps (`Memory.charge ≤ 32`), and returns
`SlotReadOut.ofRecord (slotRecordAt pcx k s.mem coArr offArr slot)` with
`res.val < 2 ^ pcx.arrs.valBits` for every `slot : ℕ`. -/
theorem readSlotEKGenProg_framedTriple {w : ℕ} {pcx : SlotPayloadCtx} {k : ℕ}
    {s : Memory.State} (hpre : SlotPayloadPre w pcx s)
    (hfr_rep : FRTablesRep pcx.frp s.mem) (hlvl_rep : LevelTabsRep pcx.ltp k s.mem)
    {coArr : ℕ → MiniArray ℕ pcx.dims.coDepthG} {offArr : ℕ → MiniArray ℕ pcx.dims.baseG}
    (hco_rep : VarBitArrayRep pcx.coVBA coArr s.mem)
    (hoff_rep : VarBitArrayRep pcx.offVBA offArr s.mem) {slot : ℕ} :
    Memory.FramedTriple w s (readSlotEKGenProg (pcx, slot)) 32 ∅ fun res t =>
      t = s ∧ res = SlotReadOut.ofRecord (slotRecordAt pcx k s.mem coArr offArr slot) ∧
      res.val < 2 ^ pcx.arrs.valBits := by
  unfold slotRecordAt readSlotEKGenProg
  dsimp only
  by_cases hslot : slot < pcx.rc.nMax
  · have hcG : 0 < pcx.dims.coDepthG := (by decide : 0 < 2).trans_le hpre.env.coEnv.G_ge
    have hbG : 0 < pcx.dims.baseG := (by decide : 0 < 2).trans_le hpre.env.offEnv.G_ge
    have hrc := hpre.env.rcEnv
    have hEq := hrc.w_eq
    have hw := hrc.w_pos
    have h16e := hrc.ell16_lt
    have hz1_prog : pcx.rc.numCubbies * (1 <<< (6 * pcx.rc.ell)) = pcx.rc.z1Slots :=
      congrArg (pcx.rc.numCubbies * ·) (Nat.one_shiftLeft _)
    subst hEq
    have hw_lt : 6 * pcx.rc.ell < pcx.rc.w := by omega
    simp only [hslot, hcG, hbG, hpre.env.cPerFac_pos, hw_lt, hz1_prog, hrc.z1Slots_le, and_self,
      pure_bind, ↓reduceDIte, ↓reduceIte]
    refine Memory.FramedTriple.call_eq (framedTriple_readPackedGen hw hslot hpre.haOcc)
      (Set.empty_subset _) (c₂ := 30) ?_
    by_cases hocc0 : readPacked (pcx.rc.base + pcx.arrs.offOcc) 1 pcx.rc.w s.mem slot = 0
    · rw [ite_eq_left hocc0, ite_eq_left hocc0]
      framed_triple
      exact ⟨rfl, rfl, Nat.two_pow_pos _⟩
    · rw [ite_eq_right hocc0, ite_eq_right hocc0]
      set quot := readPacked (pcx.rc.base + pcx.arrs.offQuot) pcx.arrs.quotBits pcx.rc.w s.mem slot
      set val := readPacked (pcx.rc.base + pcx.arrs.offVal) pcx.arrs.valBits pcx.rc.w s.mem slot
      set bWrap := readPacked (pcx.rc.base + (pcx.rc.offAux0 + 4 * pcx.rc.regWords))
        1 pcx.rc.w s.mem slot
      have hv_lt : val < 2 ^ pcx.arrs.valBits := BitPackedArray.readPacked_lt _ _ _ _ _
      have haB := auxReg_le_frontier hpre 4 (k := 1)
        (hrc.reg_nMax_1.trans_eq (Nat.one_mul _).symm) (by decide)
      refine Memory.FramedTriple.call_eq (framedTriple_readPackedGen hw hslot hpre.haQuot)
        (Set.empty_subset _) (c₂ := 28) ?_
      refine Memory.FramedTriple.call_eq (framedTriple_readPackedGen hw hslot hpre.haVal)
        (Set.empty_subset _) (c₂ := 26) ?_
      refine Memory.FramedTriple.call_eq (framedTriple_readPackedGen hw hslot haB)
        (Set.empty_subset _) (c₂ := 24) ?_
      by_cases hz1 : slot < pcx.rc.z1Slots
      · rw [ite_eq_left hz1, ite_eq_left hz1]
        refine (readSlotZ1SubProg_framedTriple hpre hfr_rep hlvl_rep hco_rep hoff_rep quot val bWrap
          hz1).mono le_rfl fun _ _ ⟨ht, hres⟩ => ?_
        dsimp only [bWrapAt, SlotRouterCtx.offReg, bWrap] at hres ⊢
        exact ⟨ht, hres, hres ▸ slotReadOut_val_lt hv_lt⟩
      · rw [ite_eq_right hz1, ite_eq_right hz1]
        have hz2 : slot - pcx.rc.z1Slots < pcx.rc.z2Cap := by
          unfold SlotRouterCtx.z2Cap
          omega
        refine (readSlotZ2SubProg_framedTriple hpre quot val bWrap hz2).mono (by decide)
          fun _ _ ⟨ht, hres⟩ => ?_
        dsimp only [bWrapAt, SlotRouterCtx.offReg, bWrap] at hres ⊢
        refine ⟨ht, hres, hres ▸ ?_⟩
        dsimp only [SlotReadOut.ofRecord]
        split_ifs <;> [exact hv_lt; exact Nat.two_pow_pos _]
  · rw [dite_eq_right (fun h => hslot h.1)]
    simp only [pure_bind, ite_eq_right hslot]
    framed_triple
    exact ⟨rfl, rfl, Nat.two_pow_pos _⟩

/-- When `readSlotEKGenProg (pcx, slot)` reports `found ≠ 0`, the returned `EncodedKey` fields
are bounded by `pcx.rc.numCubbies`, `pcx.dims.cPerFac`, `2`, `2 ^ (6 * pcx.rc.ell)`, and
`2 ^ pcx.arrs.quotBits`. -/
theorem clientResult_readSlotEKGenProg_bounds {pcx : SlotPayloadCtx} {slot : ℕ}
    {s : Memory.State}
    (hfound : ((Memory.spec 0).clientResult s (readSlotEKGenProg (pcx, slot))).found ≠ 0) :
    ((Memory.spec 0).clientResult s (readSlotEKGenProg (pcx, slot))).ek.fac * pcx.dims.cPerFac +
      ((Memory.spec 0).clientResult s (readSlotEKGenProg (pcx, slot))).ek.cLocal <
      pcx.rc.numCubbies ∧
    ((Memory.spec 0).clientResult s (readSlotEKGenProg (pcx, slot))).ek.cLocal <
      pcx.dims.cPerFac ∧
    ((Memory.spec 0).clientResult s (readSlotEKGenProg (pcx, slot))).ek.bWrap < 2 ∧
    ((Memory.spec 0).clientResult s (readSlotEKGenProg (pcx, slot))).ek.sPref <
      2 ^ (6 * pcx.rc.ell) ∧
    ((Memory.spec 0).clientResult s (readSlotEKGenProg (pcx, slot))).ek.quot <
      2 ^ pcx.arrs.quotBits := by
  unfold readSlotEKGenProg at hfound ⊢
  simp only [pure_bind] at hfound ⊢
  split_ifs at hfound ⊢
  any_goals exact absurd rfl hfound
  all_goals
    rw [StateTransitionSpec.clientResult_bind] at hfound ⊢
    split_ifs at hfound ⊢
  any_goals exact absurd rfl hfound
  all_goals
    rw [StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_bind,
      StateTransitionSpec.clientResult_bind] at hfound ⊢
  all_goals
    first
    | obtain ⟨_, h1, h2, h3, h4, h5⟩ := clientResult_readSlotZ1Sub_bounds _ _ hfound
    | obtain ⟨_, h1, h2, h3, h4, h5⟩ := clientResult_readSlotZ2Sub_bounds _ _ hfound
  all_goals
    dsimp only [readPackedGenProg] at h3 h5 ⊢
    rw [h3, h5, clientResult_readPackedProg, clientResult_readPackedProg]
    exact ⟨h1, h2, (BitPackedArray.readPacked_lt _ _ _ _ _).trans_eq (pow_one 2),
      h4, BitPackedArray.readPacked_lt _ _ _ _ _⟩

attribute [irreducible] readSlotEKGenProg

/-! ### 3. Key-match verification (`checkSlotMatchGenProg`) -/

/-- Input record `(pcx, slot, target)` for `checkSlotMatchGenProg`. -/
structure SlotMatchInput where
  /-- Slot-payload runtime context. -/
  pcx : SlotPayloadCtx
  /-- Physical slot index. -/
  slot : ℕ
  /-- Target `EncodedKey` computed from the queried key. -/
  target : EncodedKey
deriving DecidableEq

/-- Explicit 32-word left-associated register encoding of `SlotMatchInput`. -/
word_enc_structure slotMatchInputWords : SlotMatchInput where
  pcx : slotPayloadCtxWords,
  slot : wordWords,
  target : encEncodedKey

instance : WordEncoding SlotMatchInput := ⟨32, slotMatchInputWords⟩

/-- Non-exposed `O(1)` Word-RAM subroutine checking whether physical slot `d.slot` is occupied by
`d.target` without calling `decodeKeyGenProg`, returning `some val` on match
(`Memory.charge ≤ 32`). -/
def checkSlotMatchGenProg (d : SlotMatchInput) : Memory.Prog (Option ℕ) := do
  let res ← readSlotEKGenProg (d.pcx, d.slot)
  if res.found = 0 then
    pure none
  else
    if res.ek.fac = d.target.fac then
      if res.ek.cLocal = d.target.cLocal then
        if res.ek.bWrap = d.target.bWrap then
          if res.ek.sPref = d.target.sPref then
            if res.ek.quot = d.target.quot then
              pure (some res.val)
            else pure none
          else pure none
        else pure none
      else pure none
    else pure none

/-- Uniform parameter-free frontier-bounded `RealizesBounded .exact` (`¬ReadsWidth`) certificate
for `checkSlotMatchGenProg`. -/
theorem realizesBounded_checkSlotMatchGen :
    RealizesBounded .exact checkSlotMatchGenProg slotMatchInputWords
      (WordEncoding.encode (α := Option ℕ))
      (fun w d s => SlotPayloadPre w d.pcx s) (fun _ _ => 0) := by
  unfold checkSlotMatchGenProg
  realize [realizesBounded_readSlotEKGen]
  all_goals
    have hw := h.env.rcEnv.w_pos
    have hw_pow : Fits w 1 := Nat.one_lt_two_pow hw.ne'
  all_goals first
    | exact h
    | exact hw_pow

/-- **Read-only `Memory.FramedTriple` specification of `checkSlotMatchGenProg`**: preserves `s`,
issues empty-frame read-only steps (`Memory.charge ≤ 32`), and returns `some val` iff
`slotRecordAt d.pcx k s.mem coArr offArr d.slot = some (d.target, val)` for any `d.slot : ℕ`. -/
theorem checkSlotMatchGenProg_framedTriple {w : ℕ} {d : SlotMatchInput} {k : ℕ}
    {s : Memory.State} (hpre : SlotPayloadPre w d.pcx s)
    (hfr_rep : FRTablesRep d.pcx.frp s.mem) (hlvl_rep : LevelTabsRep d.pcx.ltp k s.mem)
    {coArr : ℕ → MiniArray ℕ d.pcx.dims.coDepthG}
    {offArr : ℕ → MiniArray ℕ d.pcx.dims.baseG}
    (hco_rep : VarBitArrayRep d.pcx.coVBA coArr s.mem)
    (hoff_rep : VarBitArrayRep d.pcx.offVBA offArr s.mem) :
    Memory.FramedTriple w s (checkSlotMatchGenProg d) 32 ∅ fun res t =>
      t = s ∧ res = match slotRecordAt d.pcx k s.mem coArr offArr d.slot with
        | none => none
        | some (ek, val) => if ek = d.target then some val else none := by
  have hft := readSlotEKGenProg_framedTriple hpre hfr_rep hlvl_rep hco_rep hoff_rep (slot := d.slot)
  unfold checkSlotMatchGenProg
  refine Memory.FramedTriple.call_eq (hft.mono le_rfl fun _ _ h => ⟨h.2.1, h.1⟩)
    (Set.empty_subset _) (c₂ := 0) ?_
  cases hrec : slotRecordAt d.pcx k s.mem coArr offArr d.slot with
  | none =>
    dsimp only [SlotReadOut.ofRecord]
    framed_triple
  | some p =>
    rcases p with ⟨ek, val⟩
    simp only [SlotReadOut.ofRecord, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
    by_cases heq : ek = d.target
    · subst heq
      simp only [↓reduceIte]
      framed_triple
    · rw [ite_eq_right heq]
      framed_triple
      refine False.elim (heq ?_)
      rename_i h1 h2 h3 h4 h5
      rcases ek with ⟨f1, c1, b1, s1, q1⟩
      rcases d with ⟨_, _, ⟨f2, c2, b2, s2, q2⟩⟩
      dsimp only at h1 h2 h3 h4 h5
      subst h1 h2 h3 h4 h5
      rfl

attribute [irreducible] checkSlotMatchGenProg

end Cslib.DataStructure.Dictionary.WordRAM.KickTree

end
