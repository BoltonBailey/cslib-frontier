/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsCoordSpec
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample.ItemBuf
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.StrideOmega
import CslibFrontier.Tactic.ValidProg.Cost

/-!
# Leaf-Level Identifier Compression and Quotient Assembly (`compressLeafLoopProg`)

Intermediate Word-RAM realization step toward `#5349` ([LiLiangYuZhou2024],
[arXiv:2310.20536v1, Section 5.5, Algorithm 4](https://arxiv.org/html/2310.20536v1#S5)).
Provides this formalization's in-place item-buffer implementation of leaf-level identifier
compression and quotient assembly during subtree construction:

1. **Iteration loop (`compressLeafLoopProg`)**: traverses a slice `[e.lo, e.lo + e.len)` of packed
   item records at leaf level `P.depth`, reading `(f0 = xL, f1 = xR, f2 = qPrev)`, evaluating
   `idCompressorGenProg` to produce the compressed leaf identifier `id_d`, and updating
   `f0 := id_d` and `f2 := (qPrev <<< e.remPrev) + xR` while leaving fields `f1, f3, f4, f5` and
   all disjoint bitstream slices unchanged.
2. **Realization and framed cost (`realizes_compressLeafLoop`, `compressLeafLoop_spec`)**: certifies
   exact parameter-free (`¬ReadsWidth`, `work = 0`, `O(memoryCost + 1)` native instructions)
   Word-RAM realization via `CompressLeafLoopPre` and establishes `Memory.FramedTriple` execution
   with `cost ≤ e.len * (idCompressorCostBound P P.depth n_clmul + 14)` and `SeedEvalReady`
   preservation.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample.CompressLeafEnv`,
  `encCompressLeafEnv`: `18`-word register environment and faithful `WordEncoding`.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample.CompressLeafLoopPre`,
  `compressLeafLoopProg`: safety domain and parameter-free leaf-compression loop program.

## Main results

* `realizes_compressLeafLoop`: parameter-free `Realizes .exact` (`work = 0`) certificate for
  `compressLeafLoopProg`.
* `compressLeafLoop_spec`: framed functional, `SeedEvalReady`-preserving, and bitstream-preserving
  specification for `compressLeafLoopProg ((e, 0), e.len)`
  (`cost ≤ e.len * (idCompressorCostBound P P.depth n_clmul + 14)`).

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.SubconstantRedundancy
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.ClmulTabProg
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsCoordSpec
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RouterEvalProg
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.TrinomialEvalProg
open Cslib.Probability

/-! ## Section 1: Parameters, Step Program, and `Realizes` Certificate -/

/-- Runtime parameter record for `compressLeafLoopProg` on item slice `[lo, lo + len)` at leaf
level `P.depth`. -/
structure CompressLeafEnv where
  /-- Packed item buffer layout (`w`, `streamBase`, `itemsBitOff`, `fieldBits`, `stride`). -/
  buf : ItemBufEnv
  /-- Starting item index `lo` of the target leaf slice. -/
  lo : ℕ
  /-- Number of items `len` in the leaf slice. -/
  len : ℕ
  /-- Quotient remainder shift width `P.remBits (P.depth - 1)` from the parent level. -/
  remPrev : ℕ
  /-- Trinomial ID-compressor parameters for leaf level `P.depth`. -/
  tp : TrinomialEvalParams
  deriving DecidableEq

/-- Faithful `18`-word register encoding of `CompressLeafEnv`. -/
word_enc_structure encCompressLeafEnv : CompressLeafEnv where
  buf : encItemBufEnv,
  lo : wordWords,
  len : wordWords,
  remPrev : wordWords,
  tp : encTrinomialEvalParams

instance : WordEncoding CompressLeafEnv := ⟨18, encCompressLeafEnv⟩

private def compressLeafStepProg : CompressLeafEnv × ℕ → Memory.Prog ℕ
  | (e, i) => do
    let b := itemSlotBitOff e.buf (e.lo + i)
    let xL ← readBitsAtGenProg ⟨e.buf.streamBase, b, e.buf.fieldBits, e.buf.w⟩
    let xR ← readBitsAtGenProg ⟨e.buf.streamBase, b + e.buf.fieldBits, e.buf.fieldBits, e.buf.w⟩
    let qPrev ← readBitsAtGenProg
      ⟨e.buf.streamBase, b + 2 * e.buf.fieldBits, e.buf.fieldBits, e.buf.w⟩
    let (idVal, _) ← idCompressorGenProg (e.tp, (xL, xR))
    let qNew := (qPrev <<< e.remPrev) + xR
    writeBitsAtGenProg (⟨e.buf.streamBase, b, e.buf.fieldBits, e.buf.w⟩, idVal)
    writeBitsAtGenProg (⟨e.buf.streamBase, b + 2 * e.buf.fieldBits, e.buf.fieldBits, e.buf.w⟩, qNew)
    pure (i + 1)

private def CompressLeafStepPre (w : ℕ) : CompressLeafEnv × ℕ → Memory.State → Prop
  | (e, i), s =>
    ∃ totalBits cap,
      ItemBufValid w totalBits cap e.buf s ∧
      e.lo + e.len ≤ cap ∧ i < e.len ∧ e.remPrev < w ∧
      (let b := itemSlotBitOff e.buf (e.lo + i)
       let xL := readBitsAt e.buf.streamBase b e.buf.fieldBits w s.mem
       let xR := readBitsAt e.buf.streamBase (b + e.buf.fieldBits) e.buf.fieldBits w s.mem
       let qPrev := readBitsAt e.buf.streamBase (b + 2 * e.buf.fieldBits) e.buf.fieldBits w s.mem
       IdCompressorPre w (e.tp, (xL, xR)) s ∧
       (let s₁ := (Memory.spec 0).clientState s (idCompressorGenProg (e.tp, (xL, xR)))
        s₁.frontier = s.frontier ∧
        ((Memory.spec 0).clientResult s (idCompressorGenProg (e.tp, (xL, xR)))).1 <
          2 ^ e.buf.fieldBits ∧
        (qPrev <<< e.remPrev) + xR < 2 ^ e.buf.fieldBits))

private theorem itemBuf_step_pos {totalBits cap lo len i : ℕ} {e : ItemBufEnv}
    (hst : e.stride = 6 * e.fieldBits + 1)
    (hbd : e.itemsBitOff + cap * e.stride ≤ totalBits)
    (hlo : lo + len ≤ cap) (hi : i < len) :
    itemSlotBitOff e (lo + i) < totalBits ∧
    itemSlotBitOff e (lo + i) + e.fieldBits < totalBits ∧
    itemSlotBitOff e (lo + i) + 2 * e.fieldBits < totalBits ∧
    i + 1 ≤ cap ∧
    itemSlotBitOff e lo ≤ itemSlotBitOff e (lo + i) ∧
    itemSlotBitOff e (lo + i) + 3 * e.fieldBits ≤ itemSlotBitOff e (lo + len) ∧
    itemSlotBitOff e (lo + i) + 5 * e.fieldBits < totalBits := by
  dsimp only [itemSlotBitOff]
  exact ⟨by stride_omega, by stride_omega, by stride_omega, by omega,
    by stride_omega, by stride_omega, by stride_omega⟩

private theorem realizes_compressLeafStep :
    Realizes .exact compressLeafStepProg WordEncoding.encode WordEncoding.encode
      CompressLeafStepPre (fun _ _ => 0) := by
  unfold compressLeafStepProg
  realize [realizes_readBitsAtGen, realizes_idCompressorGen, realizes_writeBitsAtGen]
  all_goals (
    rcases d with ⟨e, i⟩
    dsimp only at *
    obtain ⟨totalBits, cap, ⟨hew, hfb1, hfbw, hst, hbd, hfit_tb, hfr⟩,
      hlo_len, hi_lt, hrem_w, hid_pre, hfr1, hid_lt, hq_lt⟩ := h
    have hw : 0 < w := by omega
    obtain ⟨hp0, hp1, hp2, hi1_cap, -, -, -⟩ := itemBuf_step_pos hst hbd hlo_len hi_lt
    have hpow_f : 2 ^ e.buf.fieldBits ≤ 2 ^ w := Nat.pow_le_pow_right Nat.two_pos hfbw
    have hcap_le : cap ≤ totalBits :=
      (Nat.le_mul_of_pos_right cap (hst ▸ Nat.succ_pos _)).trans
        (Nat.le_trans (Nat.le_add_left _ _) hbd)
    rw [hew] at *
    iterate 3 (try rw [clientState_readBitsAtGenProg] at *)
    iterate 3 (try rw [clientResult_readBitsAtGenProg] at *)
    iterate 2 (try rw [clientState_writeBitsAtGenProg] at *)
    first
      | fits
      | exact hid_pre
      | exact hq_lt.trans_le hpow_f
      | exact ⟨totalBits, hew, hw, hfbw, hp0, hfr⟩
      | exact ⟨totalBits, hew, hw, hfbw, hp1, hfr⟩
      | exact ⟨totalBits, hew, hw, hfbw, hp2, hfr⟩
      | exact ⟨totalBits, hew, hw, hfbw, hp0, hfr1.symm ▸ hfr⟩
      | exact ⟨totalBits, hew, hw, hfbw, hp2, hfr1.symm ▸ hfr⟩)

/-- Safety domain for `compressLeafLoopProg ((e, i), fuel)`: every step during `fuel` iterations
starting from index `i` remains inside the leaf-compression step domain. -/
def CompressLeafLoopPre (w : ℕ) : (CompressLeafEnv × ℕ) × ℕ → Memory.State → Prop
  | ((e, i), fuel), s => iterationSafe compressLeafStepProg CompressLeafStepPre w e fuel i s

/-- Parameter-free leaf-compression loop iterating `compressLeafStepProg` for `fuel` items
starting at item index `i`. -/
@[irreducible] def compressLeafLoopProg : (CompressLeafEnv × ℕ) × ℕ → Memory.Prog ℕ
  | ((e, i), fuel) => iterate compressLeafStepProg e fuel i

/-- Parameter-free (`¬ReadsWidth`, `work = 0`) `Realizes .exact` certificate for
`compressLeafLoopProg`. -/
theorem realizes_compressLeafLoop :
    Realizes .exact compressLeafLoopProg WordEncoding.encode WordEncoding.encode
      CompressLeafLoopPre (fun _ _ => 0) := by
  unfold compressLeafLoopProg
  exact Realizes.iterate₀ WordEncoding.encode WordEncoding.encode realizes_compressLeafStep
    fun ⟨_, _⟩ _ => by
      dsimp only [compressLeafStepProg]
      prog_cost [memoryCost_readBitsAtGenProg]

/-! ## Section 2: Step and Loop Functional Specifications -/

private noncomputable def compressLeafTuple (P : TreeSchedule)
    (θ : FeistelPerm.IdCompressorSeed (P.idBits P.depth) (P.idCompRightUniv P.depth))
    (remPrev : ℕ) (t₀ : ItemTuple)
    (hxL : t₀.f0 < 2 ^ P.idBits P.depth)
    (hxR : t₀.f1 < P.idCompRightUniv P.depth) : ItemTuple :=
  let idVal := (FeistelPerm.idCompressorHead (P.idBits P.depth) (P.idCompRightUniv P.depth)
    θ (⟨t₀.f0, hxL⟩, ⟨t₀.f1, hxR⟩)).val
  { t₀ with f0 := idVal, f2 := t₀.f2 * 2 ^ remPrev + t₀.f1 }

private theorem extractIdSeed_congr_disj {P : TreeSchedule}
    {totalBits lo len nodeBitOff n_clmul w : ℕ} {buf : ItemBufEnv} {mem mem' : ℕ → ℕ}
    (hseed_bd : nodeBitOff +
      FeistelPerm.idCompressorSeedBits (P.idBits P.depth) (P.idCompRightUniv P.depth) ≤
        totalBits)
    (hdisj_seed : nodeBitOff +
        FeistelPerm.idCompressorSeedBits (P.idBits P.depth) (P.idCompRightUniv P.depth) ≤
          itemSlotBitOff buf lo ∨
      itemSlotBitOff buf (lo + len) ≤ nodeBitOff)
    (hdisj_mem : ∀ off width, off < totalBits →
      (off + width ≤ itemSlotBitOff buf lo ∨ itemSlotBitOff buf (lo + len) ≤ off) →
      readBitsAt buf.streamBase off width w mem' = readBitsAt buf.streamBase off width w mem) :
    extractIdSeed P P.depth buf.streamBase nodeBitOff n_clmul w mem' =
      extractIdSeed P P.depth buf.streamBase nodeBitOff n_clmul w mem := by
  unfold extractIdSeed extractTrinomialSeed
  refine funext fun j => Fin.ext (packLimbs_congr fun m hm => ?_)
  set tS := trinomialStep (P.idCompRightUniv P.depth) (P.idBits P.depth)
  have hc := effChunkBits_pos n_clmul tS
  have h1 : (j.val * (2 * effHalfLimbs n_clmul tS) + m + 1) * effChunkBits n_clmul tS ≤
      FeistelPerm.idCompressorSeedBits (P.idBits P.depth) (P.idCompRightUniv P.depth) := by
    rw [FeistelPerm.idCompressorSeedBits_eq]
    dsimp only [trinomialDeg]
    exact ((Nat.mul_le_mul_right _ (Nat.add_le_add_left hm _)).trans_eq (by
      rw [Nat.add_mul, Nat.mul_assoc, ← Nat.succ_mul,
        two_mul_effHalfLimbs_mul_effChunkBits])).trans (Nat.mul_le_mul_right _ j.isLt)
  rw [Nat.succ_mul] at h1
  exact hdisj_mem _ _ (by omega)
    (hdisj_seed.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))

private theorem compressLeafStep_mem_disj {w totalBits i idVal qNew : ℕ}
    {e : CompressLeafEnv} {mem_s mem_id : ℕ → ℕ} (hw : 0 < w)
    (hst_id : ∀ a, e.buf.streamBase ≤ a → a < e.buf.streamBase + packedWords totalBits 1 w →
      mem_id a = mem_s a) :
    let b := itemSlotBitOff e.buf (e.lo + i)
    let mem1 := writeBitsAt e.buf.streamBase b e.buf.fieldBits w mem_id idVal
    let mem2 := writeBitsAt e.buf.streamBase (b + 2 * e.buf.fieldBits) e.buf.fieldBits w mem1 qNew
    ∀ off width, off < totalBits → (off + width ≤ b ∨ b + 3 * e.buf.fieldBits ≤ off) →
      readBitsAt e.buf.streamBase off width w mem2 =
        readBitsAt e.buf.streamBase off width w mem_s := by
  intro b mem1 mem2 off width htb hsep
  rw [readBitsAt_writeBitsAt_of_disjoint hw
      (hsep.elim (fun ha => Or.inr (by omega)) (fun hb => Or.inl (by omega))),
    readBitsAt_writeBitsAt_of_disjoint hw
      (hsep.elim (fun ha => Or.inr ha) (fun hb => Or.inl (by omega)))]
  exact readBitsAt_congr hw htb hst_id

private theorem compressLeafStep_mem_tuple {w totalBits i idVal qNew : ℕ}
    {e : CompressLeafEnv} {mem_s mem_id : ℕ → ℕ}
    (hew : e.buf.w = w) (hw : 0 < w)
    (hid_lt : idVal < 2 ^ e.buf.fieldBits) (hq_lt : qNew < 2 ^ e.buf.fieldBits)
    (hbd_i : itemSlotBitOff e.buf (e.lo + i) + 5 * e.buf.fieldBits < totalBits)
    (hst_id : ∀ a, e.buf.streamBase ≤ a → a < e.buf.streamBase + packedWords totalBits 1 w →
      mem_id a = mem_s a) :
    let b := itemSlotBitOff e.buf (e.lo + i)
    let mem1 := writeBitsAt e.buf.streamBase b e.buf.fieldBits w mem_id idVal
    let mem2 := writeBitsAt e.buf.streamBase (b + 2 * e.buf.fieldBits) e.buf.fieldBits w mem1 qNew
    readItemTuple e.buf mem2 (e.lo + i) =
      { readItemTuple e.buf mem_s (e.lo + i) with f0 := idVal, f2 := qNew } := by
  intro b mem1 mem2
  have hkeep (f : ℕ) (hf : f ≤ 5) (h0 : f ≠ 0) (h2 : f ≠ 2) :
      readBitsAt e.buf.streamBase (b + f * e.buf.fieldBits) e.buf.fieldBits w mem2 =
        readBitsAt e.buf.streamBase (b + f * e.buf.fieldBits) e.buf.fieldBits w mem_s :=
    (readBitsAt_writeBitsAt_of_disjoint hw ((by omega : f = 1 ∨ 3 ≤ f).elim
        (fun h1 => Or.inr (h1 ▸ by omega)) (fun h3 => Or.inl (by stride_omega))) _ _).trans
      ((readBitsAt_writeBitsAt_of_disjoint hw (Or.inl (by stride_omega)) _ _).trans
        (readBitsAt_congr hw (by stride_omega) hst_id))
  have hf1 := hkeep 1 (by decide) (by decide) (by decide)
  rw [Nat.one_mul] at hf1
  dsimp only [readItemTuple]
  rw [hew, readBitsAt_writeBitsAt_of_disjoint hw (Or.inr (by omega)),
    readBitsAt_writeBitsAt_self _ _ _ _ _ hid_lt, readBitsAt_writeBitsAt_self _ _ _ _ _ hq_lt,
    hf1, hkeep 3 (by decide) (by decide) (by decide), hkeep 4 (by decide) (by decide) (by decide),
    hkeep 5 (by decide) (by decide) (by decide)]

private theorem idCompressor_fst_eq {B U : ℕ}
    {θ : FeistelPerm.IdCompressorSeed B U} {xL : Fin (2 ^ B)} {xR : Fin U}
    {r : ℕ × ℕ} {out₂ : ℕ}
    (hres : r = ((FeistelPerm.idCompressorPerm B U θ (xL, xR)).1.val, out₂)) :
    r.1 = (FeistelPerm.idCompressorHead B U θ (xL, xR)).val := by
  have h := congrArg Prod.fst hres
  rwa [FeistelPerm.idCompressorPerm_apply, FeistelPerm.feistelPair,
    ← FeistelPerm.idCompressorHead_apply] at h

private theorem compressLeafStep_pre {P : TreeSchedule}
    {w totalBits cap clmulBase scratchBase n_clmul nodeBitOff i : ℕ}
    {e : CompressLeafEnv} {s : Memory.State}
    (he : ItemBufValid w totalBits cap e.buf s)
    (hlo_len : e.lo + e.len ≤ cap) (hi : i < e.len) (hrem_w : e.remPrev < w)
    (htp_eq : e.tp = mkIdTriParams P P.depth w e.buf.streamBase nodeBitOff
      clmulBase scratchBase n_clmul)
    (hid_fb : P.idBits P.depth ≤ e.buf.fieldBits)
    (ht_lt : let t := readItemTuple e.buf s.mem (e.lo + i)
      t.f0 < 2 ^ P.idBits P.depth ∧ t.f1 < P.idCompRightUniv P.depth ∧
      t.f2 * 2 ^ e.remPrev + t.f1 < 2 ^ e.buf.fieldBits)
    (hid_pre : IdCompressorPre w
      (mkIdTriParams P P.depth w e.buf.streamBase nodeBitOff clmulBase scratchBase n_clmul,
        ((readItemTuple e.buf s.mem (e.lo + i)).f0,
         (readItemTuple e.buf s.mem (e.lo + i)).f1)) s)
    (hid_ft : Memory.FramedTriple w s
      (idCompressorGenProg
        (mkIdTriParams P P.depth w e.buf.streamBase nodeBitOff clmulBase scratchBase n_clmul,
          ((readItemTuple e.buf s.mem (e.lo + i)).f0,
           (readItemTuple e.buf s.mem (e.lo + i)).f1)))
      (idCompressorCostBound P P.depth n_clmul)
      (triScratchSet w
        (mkIdTriParams P P.depth w e.buf.streamBase nodeBitOff clmulBase scratchBase n_clmul))
      (SeedEvalPost P w totalBits e.buf.streamBase clmulBase scratchBase n_clmul s
        ((FeistelPerm.idCompressorPerm (P.idBits P.depth) (P.idCompRightUniv P.depth)
            (extractIdSeed P P.depth e.buf.streamBase nodeBitOff n_clmul w s.mem)
            (⟨(readItemTuple e.buf s.mem (e.lo + i)).f0, ht_lt.1⟩,
             ⟨(readItemTuple e.buf s.mem (e.lo + i)).f1, ht_lt.2.1⟩)).1.val,
         (FeistelPerm.idCompressorPerm (P.idBits P.depth) (P.idCompRightUniv P.depth)
            (extractIdSeed P P.depth e.buf.streamBase nodeBitOff n_clmul w s.mem)
            (⟨(readItemTuple e.buf s.mem (e.lo + i)).f0, ht_lt.1⟩,
             ⟨(readItemTuple e.buf s.mem (e.lo + i)).f1, ht_lt.2.1⟩)).2.val))) :
    CompressLeafStepPre w (e, i) s := by
  rw [← htp_eq] at hid_pre hid_ft
  obtain ⟨r_id, s_id, hr_id, hs_id, -, -, hres, hfr1, -, -, -, _⟩ := hid_ft.exists_eq
  have hid_lt : r_id.1 < 2 ^ e.buf.fieldBits :=
    idCompressor_fst_eq hres ▸ (FeistelPerm.idCompressorHead _ _ _ _).isLt.trans_le
      (Nat.pow_le_pow_right Nat.two_pos hid_fb)
  refine ⟨totalBits, cap, he, hlo_len, hi, hrem_w, ?_⟩
  have hq := ht_lt.2.2
  dsimp only [readItemTuple] at hid_pre hr_id hs_id hq ⊢
  rw [he.1] at hid_pre hr_id hs_id hq
  rw [Nat.shiftLeft_eq]
  exact ⟨hid_pre, hs_id ▸ hfr1, (congrArg Prod.fst hr_id).symm ▸ hid_lt, hq⟩

private theorem compressLeafStep_ft {P : TreeSchedule}
    {w totalBits cap clmulBase scratchBase n_clmul nodeBitOff i : ℕ}
    {e : CompressLeafEnv} {s : Memory.State}
    (he : ItemBufValid w totalBits cap e.buf s) (hwf : Memory.WellFormed w s)
    (hr : SeedEvalReady P w totalBits e.buf.streamBase clmulBase scratchBase n_clmul s)
    (hdisj_cl : Disjoint (Set.Ico e.buf.streamBase (e.buf.streamBase + packedWords totalBits 1 w))
      (Set.Ico clmulBase (clmulBase +
        packedWords (2 ^ (2 * clmulChunkBits n_clmul)) (2 * clmulChunkBits n_clmul) w)))
    (hlo_len : e.lo + e.len ≤ cap) (hi : i < e.len) (hrem_w : e.remPrev < w)
    (hseed_bd : nodeBitOff +
      FeistelPerm.idCompressorSeedBits (P.idBits P.depth) (P.idCompRightUniv P.depth) ≤
        totalBits)
    (htp_eq : e.tp = mkIdTriParams P P.depth w e.buf.streamBase nodeBitOff
      clmulBase scratchBase n_clmul)
    (hid_fb : P.idBits P.depth ≤ e.buf.fieldBits)
    (ht_lt : let t := readItemTuple e.buf s.mem (e.lo + i)
      t.f0 < 2 ^ P.idBits P.depth ∧ t.f1 < P.idCompRightUniv P.depth ∧
      t.f2 * 2 ^ e.remPrev + t.f1 < 2 ^ e.buf.fieldBits) :
    let t := readItemTuple e.buf s.mem (e.lo + i)
    let θ := extractIdSeed P P.depth e.buf.streamBase nodeBitOff n_clmul w s.mem
    let S := triScratchSet w e.tp ∪
      Set.Ico e.buf.streamBase (e.buf.streamBase + packedWords totalBits 1 w)
    CompressLeafStepPre w (e, i) s ∧
    Memory.FramedTriple w s (compressLeafStepProg (e, i))
      (idCompressorCostBound P P.depth n_clmul + 14) S fun r s' =>
      r = i + 1 ∧ s'.frontier = s.frontier ∧ Memory.WellFormed w s' ∧
      SeedEvalReady P w totalBits e.buf.streamBase clmulBase scratchBase n_clmul s' ∧
      readItemTuple e.buf s'.mem (e.lo + i) =
        compressLeafTuple P θ e.remPrev t ht_lt.1 ht_lt.2.1 ∧
      ∀ off width, off < totalBits →
        (off + width ≤ itemSlotBitOff e.buf (e.lo + i) ∨
          itemSlotBitOff e.buf (e.lo + i) + 3 * e.buf.fieldBits ≤ off) →
        readBitsAt e.buf.streamBase off width w s'.mem =
          readBitsAt e.buf.streamBase off width w s.mem := by
  intro t θ S
  have ⟨hew, hfb1, hfbw, hst, hbd, _, hfr_st⟩ := he
  have hw : 0 < w := by omega
  obtain ⟨hp0, hp1, hp2, -, -, -, hp5⟩ := itemBuf_step_pos hst hbd hlo_len hi
  have hxR_fit : Fits w t.f1 :=
    (readItemTuple_ltPow e.buf s.mem (e.lo + i)).2.1.trans_le
      (Nat.pow_le_pow_right Nat.two_pos hfbw)
  obtain ⟨hid_pre, hid_ft⟩ := idCompressorProg_spec hr hwf (Nat.one_le_of_lt P.two_le_depth)
    le_rfl hseed_bd ⟨t.f0, ht_lt.1⟩ ⟨t.f1, ht_lt.2.1⟩ hxR_fit
  refine ⟨compressLeafStep_pre he hlo_len hi hrem_w htp_eq hid_fb ht_lt hid_pre hid_ft, ?_⟩
  rw [← htp_eq] at hid_ft
  set idVal := (FeistelPerm.idCompressorHead (P.idBits P.depth) (P.idCompRightUniv P.depth)
    θ (⟨t.f0, ht_lt.1⟩, ⟨t.f1, ht_lt.2.1⟩)).val
  have hid_lt : idVal < 2 ^ e.buf.fieldBits :=
    (FeistelPerm.idCompressorHead _ _ _ _).isLt.trans_le (Nat.pow_le_pow_right Nat.two_pos hid_fb)
  have hr0 := readBitsAtGenProg_framedTriple
    (a := ⟨e.buf.streamBase, itemSlotBitOff e.buf (e.lo + i), e.buf.fieldBits, w⟩)
    rfl hw hp0 hfr_st
  have hr1 := readBitsAtGenProg_framedTriple
    (a := ⟨e.buf.streamBase, itemSlotBitOff e.buf (e.lo + i) + e.buf.fieldBits,
      e.buf.fieldBits, w⟩) rfl hw hp1 hfr_st
  have hr2 := readBitsAtGenProg_framedTriple
    (a := ⟨e.buf.streamBase, itemSlotBitOff e.buf (e.lo + i) + 2 * e.buf.fieldBits,
      e.buf.fieldBits, w⟩) rfl hw hp2 hfr_st
  have ht0 : readBitsAt e.buf.streamBase (itemSlotBitOff e.buf (e.lo + i))
      e.buf.fieldBits w s.mem = t.f0 := congrArg (readBitsAt _ _ _ · s.mem) hew.symm
  have ht1 : readBitsAt e.buf.streamBase (itemSlotBitOff e.buf (e.lo + i) + e.buf.fieldBits)
      e.buf.fieldBits w s.mem = t.f1 := congrArg (readBitsAt _ _ _ · s.mem) hew.symm
  have ht2 : readBitsAt e.buf.streamBase (itemSlotBitOff e.buf (e.lo + i) + 2 * e.buf.fieldBits)
      e.buf.fieldBits w s.mem = t.f2 := congrArg (readBitsAt _ _ _ · s.mem) hew.symm
  unfold compressLeafStepProg
  dsimp only
  rw [hew]
  eapply Memory.FramedTriple.mono (hQ := fun _ _ => id)
  · iterate 3 framed_triple_step
    rw [ht0, ht1, ht2]
    refine hid_ft.call (c₂ := 4 + (4 + 0)) Set.subset_union_left
      fun res s_id ⟨hres, hfr1, hwf1, hr1, hst1, _⟩ _ => ?_
    rcases res with ⟨idRes, _⟩
    dsimp only
    rw [show idRes = idVal from idCompressor_fst_eq hres, Nat.shiftLeft_eq]
    have hw0 := (writeBitsAtGenProg_framedTriple_unit (val := idVal) hfbw hp0 hwf1
      (hfr1.symm ▸ hfr_st)).frame_mono (S' := S) Set.subset_union_right
    have hwf_m1 := hwf1.writeBitsAt (base := e.buf.streamBase)
      (bitPos := itemSlotBitOff e.buf (e.lo + i)) hfbw idVal
    have hw2 := (writeBitsAtGenProg_framedTriple_unit (val := t.f2 * 2 ^ e.remPrev + t.f1)
      hfbw hp2 hwf_m1 (hfr1.symm ▸ hfr_st)).frame_mono (S' := S) Set.subset_union_right
    iterate 3 framed_triple_step
    exact ⟨rfl, hfr1, hwf_m1.writeBitsAt (base := e.buf.streamBase)
      (bitPos := itemSlotBitOff e.buf (e.lo + i) + 2 * e.buf.fieldBits) hfbw _,
      hr1.congr_outside le_rfl fun a ha_lo ha_hi => by
        have ha_not := fun ha => Set.disjoint_right.mp hdisj_cl ⟨ha_lo, ha_hi⟩ ha
        dsimp only
        rw [writeBitsAt_outside hw hp2 _ _ ha_not, writeBitsAt_outside hw hp0 _ _ ha_not],
      compressLeafStep_mem_tuple hew hw hid_lt ht_lt.2.2 hp5 hst1,
      compressLeafStep_mem_disj hw hst1⟩
  · omega

private theorem readItemTuple_eq_of_step_disj {w totalBits cap lo len i j : ℕ} {e : ItemBufEnv}
    {mem mem' : ℕ → ℕ}
    (hew : e.w = w) (hst : e.stride = 6 * e.fieldBits + 1)
    (hbd : e.itemsBitOff + cap * e.stride ≤ totalBits)
    (hlo : lo + len ≤ cap) (hj : j < len) (hne : j ≠ i)
    (hdisj : ∀ off width, off < totalBits →
      (off + width ≤ itemSlotBitOff e (lo + i) ∨
        itemSlotBitOff e (lo + i) + 3 * e.fieldBits ≤ off) →
      readBitsAt e.streamBase off width w mem' = readBitsAt e.streamBase off width w mem) :
    readItemTuple e mem' (lo + j) = readItemTuple e mem (lo + j) := by
  refine readItemTuple_congr fun off width hlo_w hhi_w => ?_
  rw [hew]
  refine hdisj off width (by
    dsimp only [itemSlotBitOff, itemDoneBitOff] at hhi_w ⊢
    stride_omega) ?_
  rcases itemSlot_disjoint_of_ne hst (show lo + j ≠ lo + i by omega) with h1 | h2
  · exact Or.inl (hhi_w.trans (by
      dsimp only [itemDoneBitOff, itemSlotBitOff] at h1 ⊢
      omega))
  · refine Or.inr (le_trans ?_ hlo_w)
    dsimp only [itemDoneBitOff, itemSlotBitOff] at h2 ⊢
    omega

/-- Functional, `SeedEvalReady`-preserving, and bitstream-preserving specification of
`compressLeafLoopProg ((e, 0), e.len)` at leaf level `P.depth`
(`cost ≤ e.len * (idCompressorCostBound P P.depth n_clmul + 14)`). -/
theorem compressLeafLoop_spec {P : TreeSchedule}
    {w totalBits cap clmulBase scratchBase n_clmul nodeBitOff : ℕ}
    {e : CompressLeafEnv} {s₀ : Memory.State}
    (hwf₀ : Memory.WellFormed w s₀) (he : ItemBufValid w totalBits cap e.buf s₀)
    (hr : SeedEvalReady P w totalBits e.buf.streamBase clmulBase scratchBase n_clmul s₀)
    (hdisj_cl : Disjoint (Set.Ico e.buf.streamBase (e.buf.streamBase + packedWords totalBits 1 w))
      (Set.Ico clmulBase (clmulBase +
        packedWords (2 ^ (2 * clmulChunkBits n_clmul)) (2 * clmulChunkBits n_clmul) w)))
    (hlo_len : e.lo + e.len ≤ cap) (hrem_w : e.remPrev < w)
    (hseed_bd : nodeBitOff +
      FeistelPerm.idCompressorSeedBits (P.idBits P.depth) (P.idCompRightUniv P.depth) ≤
        totalBits)
    (hdisj_seed : nodeBitOff +
        FeistelPerm.idCompressorSeedBits (P.idBits P.depth) (P.idCompRightUniv P.depth) ≤
          itemSlotBitOff e.buf e.lo ∨
      itemSlotBitOff e.buf (e.lo + e.len) ≤ nodeBitOff)
    (htp_eq : e.tp = mkIdTriParams P P.depth w e.buf.streamBase nodeBitOff
      clmulBase scratchBase n_clmul)
    (hid_fb : P.idBits P.depth ≤ e.buf.fieldBits)
    (hx_rep : ∀ i : Fin e.len,
      let t := readItemTuple e.buf s₀.mem (e.lo + i.val)
      t.f0 < 2 ^ P.idBits P.depth ∧ t.f1 < P.idCompRightUniv P.depth ∧
      t.f2 * 2 ^ e.remPrev + t.f1 < 2 ^ e.buf.fieldBits) :
    let prog := compressLeafLoopProg ((e, 0), e.len)
    let θ := extractIdSeed P P.depth e.buf.streamBase nodeBitOff n_clmul w s₀.mem
    let S := triScratchSet w e.tp ∪
      Set.Ico e.buf.streamBase (e.buf.streamBase + packedWords totalBits 1 w)
    CompressLeafLoopPre w ((e, 0), e.len) s₀ ∧
    Memory.FramedTriple w s₀ prog
      (e.len * (idCompressorCostBound P P.depth n_clmul + 14)) S fun _ s' =>
      s'.frontier = s₀.frontier ∧ Memory.WellFormed w s' ∧
      SeedEvalReady P w totalBits e.buf.streamBase clmulBase scratchBase n_clmul s' ∧
      (∀ i : Fin e.len,
        let t₀ := readItemTuple e.buf s₀.mem (e.lo + i.val)
        let xL : Fin (2 ^ P.idBits P.depth) := ⟨t₀.f0, (hx_rep i).1⟩
        let xR : Fin (P.idCompRightUniv P.depth) := ⟨t₀.f1, (hx_rep i).2.1⟩
        readItemTuple e.buf s'.mem (e.lo + i.val) =
          { t₀ with
            f0 := (FeistelPerm.idCompressorHead (P.idBits P.depth)
              (P.idCompRightUniv P.depth) θ (xL, xR)).val
            f2 := t₀.f2 * 2 ^ e.remPrev + t₀.f1 }) ∧
      (∀ off width, off < totalBits →
        (off + width ≤ itemSlotBitOff e.buf e.lo ∨
          itemSlotBitOff e.buf (e.lo + e.len) ≤ off) →
        readBitsAt e.buf.streamBase off width w s'.mem =
          readBitsAt e.buf.streamBase off width w s₀.mem) := by
  intro prog θ S
  obtain ⟨hew, hfb1, hfbw, hst, hbd, hfit_tb, hfr_st⟩ := he
  have hw : 0 < w := by omega
  let inv (k cur : ℕ) (s : Memory.State) : Prop :=
    cur = k ∧ s.frontier = s₀.frontier ∧ Memory.WellFormed w s ∧
    SeedEvalReady P w totalBits e.buf.streamBase clmulBase scratchBase n_clmul s ∧
    (∀ j : Fin e.len, j.val < k →
      readItemTuple e.buf s.mem (e.lo + j.val) = compressLeafTuple P θ e.remPrev
        (readItemTuple e.buf s₀.mem (e.lo + j.val)) (hx_rep j).1 (hx_rep j).2.1) ∧
    (∀ j : Fin e.len, k ≤ j.val →
      readItemTuple e.buf s.mem (e.lo + j.val) = readItemTuple e.buf s₀.mem (e.lo + j.val)) ∧
    (∀ off width, off < totalBits →
      (off + width ≤ itemSlotBitOff e.buf e.lo ∨ itemSlotBitOff e.buf (e.lo + e.len) ≤ off) →
      readBitsAt e.buf.streamBase off width w s.mem =
        readBitsAt e.buf.streamBase off width w s₀.mem)
  dsimp only [prog]
  unfold compressLeafLoopProg
  refine (fun ⟨hsafe, hft⟩ => ⟨hsafe, hft.mono (Nat.mul_comm _ _).le fun _ _ h => h⟩)
    (Memory.FramedTriple.iterate inv
      ⟨rfl, rfl, hwf₀, hr, fun _ h => absurd h (Nat.not_lt_zero _),
        fun _ _ => rfl, fun _ _ _ _ => rfl⟩
      (fun k hk cur s ⟨hcur, hfr_s, hwf_s, hr_s, hdone, hrem, hdisj_s⟩ _ => by
        subst cur
        have he_s : ItemBufValid w totalBits cap e.buf s :=
          ⟨hew, hfb1, hfbw, hst, hbd, hfit_tb, hfr_s.symm ▸ hfr_st⟩
        have hcur_eq : readItemTuple e.buf s.mem (e.lo + k) =
            readItemTuple e.buf s₀.mem (e.lo + k) := hrem ⟨k, hk⟩ le_rfl
        have hseed_s : extractIdSeed P P.depth e.buf.streamBase nodeBitOff n_clmul w s.mem = θ :=
          extractIdSeed_congr_disj hseed_bd hdisj_seed hdisj_s
        have ht_lt_s := hx_rep ⟨k, hk⟩
        rw [← hcur_eq] at ht_lt_s
        obtain ⟨_, _, _, _, hk_lo, hk_hi, _⟩ := itemBuf_step_pos hst hbd hlo_len hk
        obtain ⟨hpre, hstep⟩ := compressLeafStep_ft he_s hwf_s hr_s hdisj_cl hlo_len hk hrem_w
          hseed_bd htp_eq hid_fb ht_lt_s
        refine ⟨hpre, hstep.mono le_rfl fun r s' ⟨hr_eq, hfr', hwf', hr', htup', hdisj'⟩ => ?_⟩
        refine ⟨hr_eq, hfr'.trans hfr_s, hwf', hr', fun j hj => ?_, fun j hj => ?_,
          fun off width htb hsep => ?_⟩
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
          · rw [readItemTuple_eq_of_step_disj hew hst hbd hlo_len j.isLt hlt.ne hdisj']
            exact hdone j hlt
          · have hj_eq : j = ⟨k, hk⟩ := Fin.ext heq
            subst hj_eq
            simpa only [compressLeafTuple, hcur_eq, hseed_s] using htup'
        · rw [readItemTuple_eq_of_step_disj hew hst hbd hlo_len j.isLt (by omega) hdisj']
          exact hrem j (by omega)
        · exact (hdisj' off width htb (hsep.elim (fun ha => Or.inl (ha.trans hk_lo))
            (fun hb => Or.inr (hk_hi.trans hb)))).trans (hdisj_s off width htb hsep))
      fun _ _ ⟨_, hfr, hwf, hr', hdone, _, hdisj⟩ _ =>
        ⟨hfr, hwf, hr', fun i => hdone i i.isLt, hdisj⟩)

/-! ## Section 3: Unconditional Non-Vacuity & Execution Witness -/

private def leafTestSched : TreeSchedule :=
  { univ := 8, valBound := 2, cap := 8, depth := 2, branchBits := fun _ => 1,
    nFloor := fun | 0 => 8 | 1 => 4 | _ => 2, delta := fun _ => 1,
    idBits := fun | 1 => 4 | _ => 2, quotOne := 2, epsInv := 12, alphaInv := 2,
    val_pos := by decide, two_le_cap := by decide, two_le_depth := by decide,
    quotOne_pos := by decide, nFloor_zero := rfl, inner_cap_le := fun _ _ _ => by omega,
    root_cap_le := by decide, univ_le_padded := by decide, branchBits_pos := fun _ _ => le_rfl,
    nFloor_pos := fun ℓ _ => by match ℓ with | 0 | 1 => decide | _ + 2 => exact Nat.le_succ 1,
    delta_lt_nFloor := fun ℓ _ _ => by match ℓ with | 0 | 1 | 2 => decide | _ + 3 => omega,
    nFloor_step_le := fun ℓ _ => by match ℓ with | 0 | 1 => decide | _ + 2 => omega,
    idBits_step_le := fun ℓ _ _ => by match ℓ with | 0 => omega | 1 => decide | _ + 2 => omega,
    nHigh_le_two_pow_idBits := fun ℓ _ _ => by
      match ℓ with | 0 => omega | 1 | 2 => decide | _ + 3 => omega }

private theorem leafTestSched_ready {s₀ : Memory.State} (hfr₀ : s₀.frontier = 512)
    (htab₀ : ClmulTabRep 0 (clmulChunkBits 1) 64 s₀.mem) :
    SeedEvalReady leafTestSched 64 4096 256 0 128 1 s₀ := by
  have hsafe {U M : ℕ} (hU : U ≤ 32) (hM : M ≤ 4) : ScratchSafeAt 64 4096 256 0 128 1
      (effHalfLimbs 1 (trinomialStep U M)) (effChunkBits 1 (trinomialStep U M)) s₀ := by
    have htarg : trinomialTargetBits U M ≤ 5 :=
      max_le ((Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (by omega)) (by omega)
    have hdeg : 2 * 3 ^ trinomialStep U M ≤ 15 :=
      (two_mul_three_pow_trinomialStepAux_le _).trans (by omega)
    have hmul := effHalfLimbs_mul_effChunkBits 1 (trinomialStep U M)
    have hhl : effHalfLimbs 1 (trinomialStep U M) ≤ 9 := by
      have hle := Nat.le_mul_of_pos_right (effHalfLimbs 1 (trinomialStep U M))
        (effChunkBits_pos 1 (trinomialStep U M))
      omega
    have hpk : packedWords (6 * effHalfLimbs 1 (trinomialStep U M))
        (effChunkBits 1 (trinomialStep U M)) 64 ≤ 3 := by
      unfold packedWords
      rw [Nat.mul_assoc, hmul]
      exact Nat.add_le_add_right (Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul (by omega))) 2
    exact ⟨(Nat.mul_le_mul_left 6 hhl).trans_lt (by decide),
      hfr₀ ▸ (Nat.add_le_add_left hpk 128).trans (by decide),
      Or.inl (by decide), Or.inr ((Nat.add_le_add_left hpk 128).trans (by decide))⟩
  exact
    { h2bTri_lt := by decide, htab := htab₀, hfit_tb := by decide,
      hfr_st := hfr₀ ▸ by decide, hfr_cl := hfr₀ ▸ by decide, hid1_lt := by decide,
      hnumNodes_fit := by decide,
      hid_tri_ready := fun ℓ _ hℓ => by
        dsimp only [TreeSchedule.idCompRightUniv, leafTestSched] at hℓ ⊢
        rcases ℓ with _ | _ | _ | _ <;> first | omega | exact hsafe (by decide) (by decide)
      hrouter_tri_ready := fun ℓ hℓ _ => by
        dsimp only [leafTestSched] at hℓ
        rcases ℓ with _ | _ | _ <;> first | exact hsafe (by decide) (by decide) | omega }

private example : ∃ (e : CompressLeafEnv) (s₀ s₁ : Memory.State),
    ItemBufValid 64 4096 2 e.buf s₀ ∧
    CompressLeafLoopPre 64 ((e, 0), e.len) s₀ ∧
    s₁ = (Memory.spec 0).clientState s₀ (compressLeafLoopProg ((e, 0), e.len)) ∧
    s₁.frontier = s₀.frontier := by
  have hcl_ft := initClmulTabGenProg_framedTriple (w := 64) (clmulBase := 0) (b_tri := 1)
    (s₀ := ⟨fun _ => 0, 512⟩) ⟨by decide, fun _ => Nat.two_pow_pos 64⟩ (by decide)
  obtain ⟨_, s₀, -, hs₀, -, hmod₀, hfr₀, hwf₀, htab₀⟩ := hcl_ft.exists_eq
  have hrdy := leafTestSched_ready hfr₀ htab₀
  let buf : ItemBufEnv := ⟨64, 256, 64, 4, 25⟩
  let e : CompressLeafEnv := ⟨buf, 0, 2, 1, mkIdTriParams leafTestSched 2 64 256 0 0 128 1⟩
  have he : ItemBufValid 64 4096 2 e.buf s₀ :=
    ⟨rfl, by decide, by decide, by decide, by decide, by decide, hfr₀ ▸ by decide⟩
  have hseed_bd : 0 + FeistelPerm.idCompressorSeedBits (leafTestSched.idBits 2)
      (leafTestSched.idCompRightUniv 2) ≤ 30 := by
    rw [FeistelPerm.idCompressorSeedBits_eq]
    have hcl : Nat.clog 2 (max (leafTestSched.idCompRightUniv 2) 2) ≤ 5 :=
      (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (by decide)
    have htarg : trinomialTargetBits (leafTestSched.idCompRightUniv 2)
        (leafTestSched.idBits 2) ≤ 5 := max_le hcl (by decide)
    have := two_mul_three_pow_trinomialStepAux_le (trinomialTargetBits
      (leafTestSched.idCompRightUniv 2) (leafTestSched.idBits 2))
    dsimp only [trinomialDeg, trinomialStep]
    omega
  have hx_rep : ∀ i : Fin e.len,
      let t := readItemTuple e.buf s₀.mem (e.lo + i.val)
      t.f0 < 2 ^ leafTestSched.idBits 2 ∧ t.f1 < leafTestSched.idCompRightUniv 2 ∧
      t.f2 * 2 ^ e.remPrev + t.f1 < 2 ^ e.buf.fieldBits := fun i => by
    have hmem0 : ∀ a, 256 ≤ a → a < 512 → s₀.mem a = 0 := fun a ha hlt =>
      hmod₀.2 a hlt fun hmem => absurd hmem.2 (not_lt_of_ge ((by decide : packedWords 4 2 64 ≤
        256).trans ha))
    have hrd : ∀ pos < 120, readBitsAt 256 pos 4 64 s₀.mem = 0 := fun pos _ => by
      unfold readBitsAt readBitSlice
      rw [hmem0 _ (by omega) (by omega), hmem0 _ (by omega) (by omega)]
      simp only [Nat.zero_shiftRight, Nat.zero_shiftLeft, Nat.zero_and, Nat.xor_self]
    dsimp only [readItemTuple, itemSlotBitOff, e, buf]
    rw [hrd _ (by omega), hrd _ (by omega), hrd _ (by omega)]
    decide
  obtain ⟨hpre, hft⟩ := compressLeafLoop_spec hwf₀ he hrdy (Set.Ico_disjoint_Ico.mpr (by decide))
    (by decide) (by decide) (hseed_bd.trans (by decide)) (Or.inl (hseed_bd.trans (by decide)))
    rfl (by decide) hx_rep
  obtain ⟨_, s₁, -, hs₁, -, -, hfr₁, -, -, -, -⟩ := hft.exists_eq
  exact ⟨e, s₀, s₁, he, hpre, hs₁.symm, hfr₁⟩

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample

end
