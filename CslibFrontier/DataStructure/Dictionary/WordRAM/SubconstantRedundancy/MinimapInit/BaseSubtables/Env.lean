/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.MinimapInit.ScanAct
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SchemeSampler
import CslibFrontier.Tactic.StrideOmega

/-!
# Shared `Minimap` Base-Subtables Environment, Validity, and Framed Access Helpers

Layout descriptor `MinimapBaseSubEnv`, pairwise slice-disjointness predicate
`MinimapBaseSubEnv.Valid`, bit-offset bounds, framed bitstream wrappers, circular-scan round
correspondence (`scanCircle_at_round`), and disjoint-write preservation helpers shared by
Stage 4b (`BaseSubtables.MatchRound`, `BaseSubtables.CommitRound`), Stage 4c
(`BaseSubtablesBuild`), `Layout.Schedule`, and `TransSetupMatch` toward `#5349`
([LiLiangYuZhou2024, Section 3.4 and Lemma 3.7],
[arXiv:2310.20536v1](https://arxiv.org/abs/2310.20536v1)).

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.MinimapBaseSubEnv`,
  `encMinimapBaseSubEnv`, `MinimapBaseSubEnv.writeRegion`, `MinimapBaseSubEnv.Valid`,
  `MinimapBaseSubEnv.Valid.subsetOf`: `21`-word layout descriptor, encoding, writable footprint,
  slice-disjointness validity, and indexed subset projection.

## Main results

* `MinimapBaseSubEnv.Valid.subTab_entry_in_tables`, `MinimapBaseSubEnv.Valid.subTab_entry_lt`,
  `MinimapBaseSubEnv.Valid.elem_entry_lt`, `MinimapBaseSubEnv.scheme_entry_lt`,
  `MinimapBaseSubEnv.Valid.buf_entry_lt`, `MinimapBaseSubEnv.act_entry_lt`,
  `MinimapBaseSubEnv.Valid.bitAccessPre`, `MinimapBaseSubEnv.Valid.roundFacts`,
  `readBitsAt_base_ft`, `readBitsAt_base_ft_val`, `writeBitsAt_base_ft`,
  `scanCircle_at_round`, `preserve_elem_of_disj`, `MinimapBaseSubEnv.preserve_scheme_of_disj`.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure Cslib.DataStructure.Memory
open BitPackedArray Bitstream LeafMinimap LeafMinimapReplace SchemeSampler

/-- Runtime descriptor extending `MinimapScanEnv` with scratch round-buffer offset `bufOff`
(`nLeaf` entries of `slotBits` bits) for Stage 4b (`BaseSubtables`). -/
structure MinimapBaseSubEnv where
  /-- Circle-scan and active-mask environment (`20` words). -/
  scan : MinimapScanEnv
  /-- Bit offset of scratch `nLeaf` slot/target buffer (`slotBits` bits/entry). -/
  bufOff : ℕ
  deriving DecidableEq

/-- Faithful `21`-word encoding of `MinimapBaseSubEnv`. -/
word_enc_structure encMinimapBaseSubEnv : MinimapBaseSubEnv where
  scan : encMinimapScanEnv, bufOff : wordWords

instance : WordEncoding MinimapBaseSubEnv := ⟨21, encMinimapBaseSubEnv⟩

/-- Underlying minimap parameter record (`mm`). -/
abbrev MinimapBaseSubEnv.mm (env : MinimapBaseSubEnv) : MinimapEnv :=
  env.scan.elem.base.ctx.env
/-- Bit-packed table layout (`rep`). -/
abbrev MinimapBaseSubEnv.rep (env : MinimapBaseSubEnv) : MinimapReplaceLayout :=
  env.scan.elem.base.ctx.layout
/-- Bit-width of `choose` table entries. -/
abbrev MinimapBaseSubEnv.chooseUn (env : MinimapBaseSubEnv) : ℕ := env.scan.elem.base.chooseUn
/-- Bit-width of `elem` table entries. -/
abbrev MinimapBaseSubEnv.idBits (env : MinimapBaseSubEnv) : ℕ := env.scan.elem.idBits
/-- Bit offset of the `elem` lookup table. -/
abbrev MinimapBaseSubEnv.elemOff (env : MinimapBaseSubEnv) : ℕ := env.scan.elem.elemOff
/-- Bit offset of the active-item bitmask `act`. -/
abbrev MinimapBaseSubEnv.actOff (env : MinimapBaseSubEnv) : ℕ := env.scan.actOff
/-- Bit offset of the sampled `scheme` array. -/
abbrev MinimapBaseSubEnv.schemeOff (env : MinimapBaseSubEnv) : ℕ := env.scan.schemeOff
/-- End bit offset of the scratch round buffer `bufTab`. -/
@[expose] def MinimapBaseSubEnv.bufEndBit (env : MinimapBaseSubEnv) : ℕ :=
  env.bufOff + env.scan.elem.base.ctx.env.nLeaf * env.scan.elem.base.ctx.layout.slotBits
/-- Highest bit offset written during Stage 4b (`ScanAct` writable slices plus `bufTab`). -/
@[expose] def MinimapBaseSubEnv.writeEndBit (env : MinimapBaseSubEnv) : ℕ :=
  max env.scan.writeEndBit env.bufEndBit
/-- Highest bit offset touched (read or written, including `schemeSlice`) during Stage 4b. -/
@[expose] def MinimapBaseSubEnv.endBit (env : MinimapBaseSubEnv) : ℕ :=
  max env.writeEndBit env.scan.schemeEndBit

attribute [local wram_arith] MinimapBaseSubEnv.bufEndBit MinimapScanEnv.schemeEndBit
  MinimapBaseSubEnv.idBits MinimapBaseSubEnv.schemeOff MinimapBaseSubEnv.bufOff

/-- Conservative word footprint (`Set.Ico streamBase (streamBase + packedWords writeEndBit 1 w)`)
covering Stage 4b writes (leaving bits in `[writeEndBit, endBit)` untouched; word-level
disjointness from `schemeSlice` additionally requires `packedWords env.writeEndBit 1 w * w ≤
env.schemeOff`). -/
@[expose] def MinimapBaseSubEnv.writeRegion (env : MinimapBaseSubEnv) : Set ℕ :=
  Set.Ico env.mm.streamBase (env.mm.streamBase + packedWords env.writeEndBit 1 env.mm.w)

/-- Complete pairwise slice-disjointness and memory-bound validity predicate extending
`MinimapScanEnv.Valid` for Stage 4b and downstream base-subtable construction. -/
structure MinimapBaseSubEnv.Valid (env : MinimapBaseSubEnv) (X : ℕ) (frontier : ℕ) : Prop extends
    toScanValid : env.scan.Valid X frontier where
  /-- Sampled `scheme` and lookup/transition/relocation tables occupy disjoint bit intervals. -/
  scheme_tables_disjoint : DisjointIntervals env.schemeOff env.scan.schemeEndBit
    env.mm.mmTabBitOff (mmTablesEndOff env.mm env.rep)
  /-- Sampled `scheme` and persistent `chooseTab` occupy disjoint bit intervals. -/
  scheme_choose_disjoint : DisjointIntervals env.schemeOff env.scan.schemeEndBit
    env.scan.elem.base.chooseOff env.scan.elem.base.chooseEndBit
  /-- Sampled `scheme` and scratch `elemTab` occupy disjoint bit intervals. -/
  scheme_elem_disjoint : DisjointIntervals env.schemeOff env.scan.schemeEndBit
    env.elemOff env.scan.elem.elemEndBit
  /-- Sampled `scheme` and scratch `actTab` occupy disjoint bit intervals. -/
  scheme_act_disjoint :
    DisjointIntervals env.schemeOff env.scan.schemeEndBit env.actOff env.scan.actEndBit
  /-- Sampled `scheme` and scratch `bufTab` occupy disjoint bit intervals. -/
  scheme_buf_disjoint :
    DisjointIntervals env.schemeOff env.scan.schemeEndBit env.bufOff env.bufEndBit
  /-- Lookup/transition/relocation tables and scratch `elemTab` occupy disjoint bit intervals. -/
  tables_elem_disjoint : DisjointIntervals env.mm.mmTabBitOff (mmTablesEndOff env.mm env.rep)
    env.elemOff env.scan.elem.elemEndBit
  /-- Lookup/transition/relocation tables and scratch `bufTab` occupy disjoint bit intervals. -/
  tables_buf_disjoint : DisjointIntervals env.mm.mmTabBitOff (mmTablesEndOff env.mm env.rep)
    env.bufOff env.bufEndBit
  /-- Persistent `chooseTab` and scratch `actTab` occupy disjoint bit intervals. -/
  choose_act_disjoint : DisjointIntervals env.scan.elem.base.chooseOff
    env.scan.elem.base.chooseEndBit env.actOff env.scan.actEndBit
  /-- Persistent `chooseTab` and scratch `bufTab` occupy disjoint bit intervals. -/
  choose_buf_disjoint : DisjointIntervals env.scan.elem.base.chooseOff
    env.scan.elem.base.chooseEndBit env.bufOff env.bufEndBit
  /-- Scratch `elemTab` and scratch `bufTab` occupy disjoint bit intervals. -/
  elem_buf_disjoint :
    DisjointIntervals env.elemOff env.scan.elem.elemEndBit env.bufOff env.bufEndBit
  /-- Scratch `actTab` and scratch `bufTab` occupy disjoint bit intervals. -/
  act_buf_disjoint : DisjointIntervals env.actOff env.scan.actEndBit env.bufOff env.bufEndBit
  /-- Total Stage 4b bit length (including `schemeSlice`) fits in a machine word. -/
  baseEndBit_fits : Fits env.mm.w env.endBit
  /-- Allocated bitstream words (including `schemeSlice`) lie strictly below `frontier`. -/
  baseFrontier_le : env.mm.streamBase + packedWords env.endBit 1 env.mm.w ≤ frontier

/-- Bit-region upper bound `bufEndBit ≤ writeEndBit`. -/
theorem MinimapBaseSubEnv.bufEndBit_le_writeEnd (env : MinimapBaseSubEnv) :
    env.bufEndBit ≤ env.writeEndBit := le_max_right _ _

/-- Bit-region upper bound `writeEndBit ≤ endBit`. -/
theorem MinimapBaseSubEnv.writeEndBit_le_endBit (env : MinimapBaseSubEnv) :
    env.writeEndBit ≤ env.endBit := le_max_left _ _

/-- Allocated frontier bound covering `writeEndBit` words. -/
theorem MinimapBaseSubEnv.Valid.frontier_writeEnd {env : MinimapBaseSubEnv} {X fr : ℕ}
    (hv : env.Valid X fr) : env.mm.streamBase + packedWords env.writeEndBit 1 env.mm.w ≤ fr :=
  (Nat.add_le_add_left
    (BitPackedArray.packedWords_mono env.writeEndBit_le_endBit (le_refl 1)) _).trans
    hv.baseFrontier_le

/-- Two-dimensional strided bit-index bound below `bnd`. -/
theorem strided_entry_lt {base n₁ n₂ w bnd i₁ i₂ : ℕ} (hi₁ : i₁ < n₁) (hi₂ : i₂ < n₂)
    (hw : 0 < w) (hb : base + n₁ * n₂ * w ≤ bnd) : base + (i₁ * n₂ + i₂) * w < bnd := by
  stride_omega

/-- Lower offset bound from `mmTabBitOff` to `subTabOff` for a valid base-subtables layout. -/
theorem MinimapBaseSubEnv.Valid.mmTabBitOff_le_subTabOff {env : MinimapBaseSubEnv} {X fr : ℕ}
    (hv : env.Valid X fr) : env.mm.mmTabBitOff ≤ env.mm.subTabOff :=
  hv.subTabOff_eq ▸ Nat.le_add_right _ _

/-- Bit-range containment of `subTab[subIdx, a]` inside `[mmTabBitOff, mmTablesEndOff)`. -/
theorem MinimapBaseSubEnv.Valid.subTab_entry_in_tables {env : MinimapBaseSubEnv}
    {X fr subIdx a : ℕ} (hv : env.Valid X fr) (hsub : subIdx < env.chooseUn)
    (ha : a < env.mm.uLeaf) :
    env.mm.mmTabBitOff ≤ env.mm.subTabOff + (subIdx * env.mm.uLeaf + a) * env.mm.subEntryBits ∧
    env.mm.subTabOff + (subIdx * env.mm.uLeaf + a) * env.mm.subEntryBits +
      env.mm.subEntryBits ≤ mmTablesEndOff env.mm env.rep := by
  have ⟨_, hhi⟩ := hv.toScanValid.subTab_hi_le_tables hsub
  have := hv.mmTabBitOff_le_subTabOff
  dsimp only [MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep] at *
  simp only [Nat.add_mul, Nat.one_mul] at hhi ⊢
  exact ⟨by omega, by stride_omega⟩

/-- Subtable bit position `(subIdx, u)` lies strictly below `writeEndBit`. -/
theorem MinimapBaseSubEnv.Valid.subTab_entry_lt {env : MinimapBaseSubEnv}
    {X fr subIdx u : ℕ} (hv : env.Valid X fr) (hsub : subIdx < env.chooseUn)
    (hu : u < env.mm.uLeaf) : env.mm.subTabOff + (subIdx * env.mm.uLeaf + u) *
        env.mm.subEntryBits < env.writeEndBit :=
  (Nat.lt_add_of_pos_right hv.toScanValid.subEntryBits_pos).trans_le
    ((hv.subTab_entry_in_tables hsub hu).2.trans
      (((le_max_left _ _).trans (le_max_left _ _)).trans
        ((le_max_left _ _).trans (le_max_left _ _))))

/-- Element-table bit position `(subIdx, r)` lies strictly below `endBit`. -/
theorem MinimapBaseSubEnv.Valid.elem_entry_lt {env : MinimapBaseSubEnv}
    {X fr subIdx r : ℕ} (hv : env.Valid X fr) (hsub : subIdx < env.chooseUn)
    (hr : r < env.mm.nLeaf) : env.elemOff + (subIdx * env.mm.nLeaf + r) * env.idBits <
      env.endBit :=
  strided_entry_lt hsub hr hv.idBits_pos
    (((le_max_right _ _).trans (le_max_left _ _)).trans
      ((le_max_left _ _).trans env.writeEndBit_le_endBit))

/-- Scheme-slice bit position `(rnd, z)` lies strictly below `endBit`. -/
theorem MinimapBaseSubEnv.scheme_entry_lt (env : MinimapBaseSubEnv)
    {rnd z : ℕ} (hrnd : rnd < env.mm.uLeaf) (hz : z < env.mm.uLeaf + env.mm.nLeaf) :
    env.schemeOff + (rnd * (env.mm.uLeaf + env.mm.nLeaf) + z) * (env.idBits + 1) < env.endBit :=
  strided_entry_lt hrnd hz (Nat.succ_pos _) (le_max_right _ _)

/-- Scratch-buffer bit position `r` lies strictly below `writeEndBit`. -/
theorem MinimapBaseSubEnv.Valid.buf_entry_lt {env : MinimapBaseSubEnv}
    {X fr r : ℕ} (hv : env.Valid X fr) (hr : r < env.mm.nLeaf) :
    env.bufOff + r * env.rep.slotBits < env.writeEndBit := by
  dsimp only [MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep] at *
  stride_omega [hv.two_le_slotBits hv.nLeaf_pos, env.bufEndBit_le_writeEnd]

/-- Bit-region upper bound `actEndBit ≤ writeEndBit`. -/
theorem MinimapBaseSubEnv.actEndBit_le_writeEnd (env : MinimapBaseSubEnv) :
    env.scan.actEndBit ≤ env.writeEndBit :=
  (le_max_right env.scan.elem.writeEndBit env.scan.actEndBit).trans
    (le_max_left env.scan.writeEndBit env.bufEndBit)

/-- Active-bitmask entry `z` lies strictly below `endBit`. -/
theorem MinimapBaseSubEnv.act_entry_lt (env : MinimapBaseSubEnv)
    {z : ℕ} (hz : z < env.mm.uLeaf + env.mm.nLeaf) : env.actOff + z < env.endBit :=
  (Nat.add_lt_add_left hz env.actOff).trans_le
    (env.actEndBit_le_writeEnd.trans env.writeEndBit_le_endBit)

/-- Buffer slot width `slotBits` fits inside machine word width `w`. -/
theorem MinimapBaseSubEnv.Valid.slotBits_le_w {env : MinimapBaseSubEnv}
    {X fr : ℕ} (hv : env.Valid X fr) : env.rep.slotBits ≤ env.mm.w :=
  hv.three_slotBits_le_w.trans' (Nat.le_mul_of_pos_left _ (by decide))

/-- The `nLeaf`-element subset of `Fin env.mm.uLeaf` indexed by `subIdx < env.chooseUn`. -/
abbrev MinimapBaseSubEnv.Valid.subsetOf {env : MinimapBaseSubEnv} {X fr subIdx : ℕ}
    (hv : env.Valid X fr) (hsub : subIdx < env.chooseUn) :
    { S : Finset (Fin env.mm.uLeaf) // S.card = env.mm.nLeaf } :=
  (Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm ⟨subIdx, hv.chooseUn_eq ▸ hsub⟩

/-- `BitAccessPre` witness for a bitstream access at `bitPos < env.endBit` of width `≤ w`. -/
theorem MinimapBaseSubEnv.Valid.bitAccessPre {env : MinimapBaseSubEnv} {X bitPos width : ℕ}
    {s : Memory.State} (hv : env.Valid X s.frontier) (hw : width ≤ env.mm.w)
    (hpos : bitPos < env.endBit) :
    BitAccessPre env.mm.w ⟨env.mm.streamBase, bitPos, width, env.mm.w⟩ s :=
  ⟨env.endBit, rfl, hv.w_pos, hw, hpos, hv.baseFrontier_le⟩

/-- Framed triple for reading `width` bits at `bitPos < env.endBit`. -/
theorem readBitsAt_base_ft {env : MinimapBaseSubEnv} {X : ℕ} {s : Memory.State}
    (hv : env.Valid X s.frontier) {bitPos width : ℕ} (hpos : bitPos < env.endBit) :
    Memory.FramedTriple env.mm.w s (readBitsAtGenProg ⟨env.mm.streamBase, bitPos, width, env.mm.w⟩)
      2 ∅ fun r t => r = readBitsAt env.mm.streamBase bitPos width env.mm.w s.mem ∧ t = s :=
  readBitsAtGenProg_framedTriple rfl hv.w_pos hpos hv.baseFrontier_le

/-- Framed triple for reading `width` bits at `bitPos < env.endBit` with known value `val`. -/
theorem readBitsAt_base_ft_val {env : MinimapBaseSubEnv} {X : ℕ} {s : Memory.State}
    (hv : env.Valid X s.frontier) {bitPos width val : ℕ} (hpos : bitPos < env.endBit)
    (heq : readBitsAt env.mm.streamBase bitPos width env.mm.w s.mem = val) :
    Memory.FramedTriple env.mm.w s
      (readBitsAtGenProg ⟨env.mm.streamBase, bitPos, width, env.mm.w⟩)
      2 ∅ fun r t => r = val ∧ t = s :=
  (readBitsAt_base_ft hv hpos).mono le_rfl fun _ _ h => ⟨h.1.trans heq, h.2⟩

/-- Framed triple for writing `val` across `width` bits at `bitPos < env.writeEndBit`. -/
theorem writeBitsAt_base_ft {env : MinimapBaseSubEnv} {X : ℕ} {s : Memory.State}
    (hv : env.Valid X s.frontier) (hwf : Memory.WellFormed env.mm.w s)
    {bitPos width val : ℕ} (hkw : width ≤ env.mm.w) (hpos : bitPos < env.writeEndBit) :
    Memory.FramedTriple env.mm.w s
      (writeBitsAtGenProg (⟨env.mm.streamBase, bitPos, width, env.mm.w⟩, val)) 4 env.writeRegion
      fun r t =>
        r = () ∧ t = ⟨writeBitsAt env.mm.streamBase bitPos width env.mm.w s.mem val, s.frontier⟩ :=
  writeBitsAtGenProg_framedTriple_unit hkw hpos hwf hv.frontier_writeEnd

/-- Derived machine-word and bit-width inequalities from `MinimapBaseSubEnv.Valid`. -/
theorem MinimapBaseSubEnv.Valid.roundFacts {env : MinimapBaseSubEnv}
    {X fr : ℕ} (hv : env.Valid X fr) :
    1 < 2 ^ env.mm.w ∧ 0 < 2 ^ env.mm.w ∧ env.mm.uLeaf < 2 ^ env.mm.w ∧
    env.mm.nLeaf < 2 ^ env.mm.w ∧ env.mm.uLeaf + env.mm.nLeaf < 2 ^ env.mm.w ∧
    env.chooseUn < 2 ^ env.mm.w ∧ 1 ≤ env.idBits ∧ 1 ≤ env.mm.subEntryBits ∧
    2 ≤ env.rep.slotBits ∧ env.rep.slotBits ≤ env.mm.w ∧ Fits env.mm.w env.endBit ∧
    env.mm.w < 2 ^ env.mm.w ∧ 2 * env.mm.nLeaf ≤ env.mm.uLeaf ∧ 1 ≤ env.mm.nLeaf ∧
    env.idBits + 1 ≤ env.mm.w ∧ 6 ≤ env.mm.w :=
  ⟨(by decide : 1 < 2 ^ 1).trans_le (Nat.pow_le_pow_right two_pos hv.w_pos), Nat.pow_pos two_pos,
    Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hv.uLeaf_add_nLeaf_lt_pow,
    Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hv.uLeaf_add_nLeaf_lt_pow,
    hv.uLeaf_add_nLeaf_lt_pow, hv.chooseUn_lt_pow_w,
    hv.idBits_pos, hv.toScanValid.subEntryBits_pos, hv.two_le_slotBits hv.nLeaf_pos,
    hv.slotBits_le_w, hv.baseEndBit_fits, Nat.lt_two_pow_self, hv.two_mul_nLeaf_le_uLeaf,
    hv.nLeaf_pos, hv.idBits_succ_le_w, hv.six_le_w⟩

/-- Circular-scan index evaluation and `DynamicMatching.roundMatchOpt` correspondence at round
`roundIdx` for active ball `a ∈ A`. -/
theorem scanCircle_at_round {roundIdx : ℕ} {env : MinimapBaseSubEnv}
    {scheme : DynamicMatching.Scheme env.mm.uLeaf env.mm.nLeaf} {s : Memory.State}
    (hrnd : roundIdx < env.mm.uLeaf)
    (hsch : ∀ i : Fin env.mm.uLeaf, IsPermSlice env.mm.streamBase
      (env.schemeOff + i.val * ((env.mm.uLeaf + env.mm.nLeaf) * (env.idBits + 1)))
      (env.idBits + 1) env.mm.w (env.mm.uLeaf + env.mm.nLeaf) (scheme i) s.mem)
    {A : Finset (Fin env.mm.uLeaf)} {B : Finset (Fin env.mm.nLeaf)}
    (hA : ∀ u : Fin env.mm.uLeaf,
      readBitsAt env.mm.streamBase (env.actOff + u.val) 1 env.mm.w s.mem = if u ∈ A then 1 else 0)
    (hB : ∀ b : Fin env.mm.nLeaf,
      readBitsAt env.mm.streamBase (env.actOff + env.mm.uLeaf + b.val) 1 env.mm.w s.mem =
        if b ∈ B then 1 else 0)
    {a : Fin env.mm.uLeaf} (haA : a ∈ A) :
    let perm := fun z => readBitsAt env.mm.streamBase (env.schemeOff +
      (roundIdx * (env.mm.uLeaf + env.mm.nLeaf) + z) * (env.idBits + 1)) (env.idBits + 1)
      env.mm.w s.mem
    let act := fun z => readBitsAt env.mm.streamBase (env.actOff + z) 1 env.mm.w s.mem
    let pa := (scheme ⟨roundIdx, hrnd⟩ (Fin.castAdd env.mm.nLeaf a)).val
    let nextZ := scanCircleNextIdx ((scanCircleStepPure act perm pa)^[env.mm.uLeaf + env.mm.nLeaf]
      ⟨0, 0, env.mm.uLeaf + env.mm.nLeaf, 0, env.mm.uLeaf + env.mm.nLeaf, 0⟩)
    perm (Fin.castAdd env.mm.nLeaf a).val = pa ∧ pa < env.mm.uLeaf + env.mm.nLeaf ∧
    nextZ < env.mm.uLeaf + env.mm.nLeaf ∧ (if h : env.mm.uLeaf ≤ nextZ ∧
        nextZ < env.mm.uLeaf + env.mm.nLeaf then
      some (⟨nextZ - env.mm.uLeaf, by omega⟩ : Fin env.mm.nLeaf) else none) =
      DynamicMatching.roundMatchOpt (scheme ⟨roundIdx, hrnd⟩) A B a := by
  intro perm act pa nextZ
  have hperm : ∀ z : Fin (env.mm.uLeaf + env.mm.nLeaf),
      perm z.val = (scheme ⟨roundIdx, hrnd⟩ z).val := fun z => by
    simpa only [perm, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc] using hsch ⟨roundIdx, hrnd⟩ z
  have hact := round_act_mem_iff A B hA hB
  have hnz := (scanCircleStepPure_nextZ_spec (scheme ⟨roundIdx, hrnd⟩) A B a haA act perm
    hact hperm).1
  have hsp := scanCircleStepPure_spec (scheme ⟨roundIdx, hrnd⟩) A B a haA act perm hact hperm
  refine ⟨hperm (Fin.castAdd _ a), (scheme ⟨roundIdx, hrnd⟩ (Fin.castAdd _ a)).isLt, hnz, ?_⟩
  change (if h : env.mm.uLeaf ≤ nextZ then _ else _) = _ at hsp
  by_cases hge : env.mm.uLeaf ≤ nextZ
  · rw [dite_eq_left hge] at hsp
    rwa [dite_eq_left ⟨hge, hnz⟩]
  · rw [dite_eq_right hge] at hsp
    rwa [dite_eq_right fun h => hge h.1]

/-- Preserve `ElemTabRep` across memory updates disjoint from `[elemOff, elemEndBit)`. -/
theorem preserve_elem_of_disj {X fr : ℕ} {env : MinimapBaseSubEnv} {s t : Memory.State}
    (hv : env.Valid X fr) (helem : ElemTabRep env.scan.elem s.mem)
    (hdisj : ∀ off width, env.elemOff ≤ off → off + width ≤ env.scan.elem.elemEndBit →
      readBitsAt env.mm.streamBase off width env.mm.w t.mem =
        readBitsAt env.mm.streamBase off width env.mm.w s.mem) :
    ElemTabRep env.scan.elem t.mem := fun si r => by
  obtain ⟨_, hhi, hend⟩ := env.scan.elem.elemEntry_bounds
    (Nat.lt_of_lt_of_eq si.isLt hv.chooseUn_eq.symm) r.isLt
  exact (hdisj _ _ (Nat.le_add_right _ _) (hhi.trans hend)).trans (helem si r)

/-- Preserve round permutation slices across updates disjoint from `[schemeOff, schemeEndBit)`. -/
theorem MinimapBaseSubEnv.preserve_scheme_of_disj (env : MinimapBaseSubEnv)
    {scheme : DynamicMatching.Scheme env.mm.uLeaf env.mm.nLeaf} {s t : Memory.State}
    (hsch : ∀ i : Fin env.mm.uLeaf, IsPermSlice env.mm.streamBase
      (env.schemeOff + i.val * ((env.mm.uLeaf + env.mm.nLeaf) * (env.idBits + 1)))
      (env.idBits + 1) env.mm.w (env.mm.uLeaf + env.mm.nLeaf) (scheme i) s.mem)
    (hdisj : ∀ off width, env.schemeOff ≤ off → off + width ≤ env.scan.schemeEndBit →
      readBitsAt env.mm.streamBase off width env.mm.w t.mem =
        readBitsAt env.mm.streamBase off width env.mm.w s.mem) :
    ∀ i : Fin env.mm.uLeaf, IsPermSlice env.mm.streamBase
      (env.schemeOff + i.val * ((env.mm.uLeaf + env.mm.nLeaf) * (env.idBits + 1)))
      (env.idBits + 1) env.mm.w (env.mm.uLeaf + env.mm.nLeaf) (scheme i) t.mem := fun i z => by
  have hrew : env.schemeOff + i.val * ((env.mm.uLeaf + env.mm.nLeaf) * (env.idBits + 1)) +
      z.val * (env.idBits + 1) = env.schemeOff +
      (i.val * (env.mm.uLeaf + env.mm.nLeaf) + z.val) * (env.idBits + 1) := by
    simp only [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
  rw [hrew]
  refine (hdisj _ _ (Nat.le_add_right _ _) ?_).trans (hrew ▸ hsch i z)
  have hi := i.isLt
  have hz := z.isLt
  dsimp only [MinimapBaseSubEnv.mm, MinimapScanEnv.schemeEndBit] at *
  stride_omega

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy

end
