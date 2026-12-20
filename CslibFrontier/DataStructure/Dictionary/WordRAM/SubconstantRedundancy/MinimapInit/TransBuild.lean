/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.MinimapInit.BaseSubtablesBuild
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.MinimapInit.TransEmit
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Tactic.StrideOmega
import CslibFrontier.Tactic.ValidProg

/-!
# Shared `Minimap` Transition Table Build Loops on the Word RAM

Final Word-RAM initialization stage toward `#5349` ([LiLiangYuZhou2024];
[arXiv:2310.20536v1, §3.4, Lemma 3.7](https://arxiv.org/html/2310.20536v1#S3.SS4)), compiling and
verifying the nested loops over `(subIdx, rOld, xNew)` atop `MinimapInit.TransEmit` and composing
them with `initBaseSubtablesGenProg` into `initMinimapTablesGenProg` to produce `MinimapTablesRep`,
`MinimapTransRep`, and `ChooseTabRep` from a sampled `DynamicMatching.Scheme`.

The full dynamic dictionary tree, leaf-split/merge orchestration, and top-level lookup/update
queries remain open under `#5349`. The Word-RAM programs and proofs here are original formalization
infrastructure.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.initMinimapTablesCost`: worst-case
  deterministic memory cost bound for `initMinimapTablesGenProg`.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.initMinimapTablesGenProg`:
  end-to-end Word-RAM program initializing all shared `Minimap` lookup and transition tables.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.InitMinimapTablesPre`: safety
  precondition for `initMinimapTablesGenProg` at machine word width `w`.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.realizes_initMinimapTablesGen`:
  uniform `Realizes .exact` certificate for `initMinimapTablesGenProg`.
* `initMinimapTablesGenProg_framedTriple`: `Memory.FramedTriple` specification proving
  `MinimapTablesRep`, `MinimapTransRep`, and `ChooseTabRep` within `env.writeRegion`.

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
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SchemeSampler
open Cslib.Tactic
open Finset

attribute [local wram_arith] MinimapBaseSubEnv.bufEndBit MinimapBaseSubEnv.writeEndBit
  MinimapBaseSubEnv.endBit MinimapScanEnv.schemeEndBit MinimapScanEnv.actEndBit
  MinimapScanEnv.writeEndBit MinimapScanEnv.endBit MinimapElemEnv.writeEndBit
  MinimapElemEnv.elemEndBit MinimapInitEnv.chooseEndBit MinimapInitEnv.writeEndBit
  mmTablesEndOff mmRelocOff mmTransMetaOff mmLookupEndOff mmSubTabOff DisjointIntervals
  MinimapBaseSubEnv.chooseUn MinimapBaseSubEnv.idBits
  MinimapBaseSubEnv.elemOff MinimapBaseSubEnv.actOff MinimapBaseSubEnv.schemeOff
  MinimapBaseSubEnv.bufOff transRow

/-! ### 1. Layout bounds, range disjointness, and context preservation -/

private theorem chooseUn_mul_lt_pow {env : MinimapBaseSubEnv} {X fr : ℕ} (hv : env.Valid X fr) :
    env.chooseUn * env.mm.nLeaf * env.mm.uLeaf < 2 ^ env.mm.w := by
  have hm := (Nat.le_mul_of_pos_right (env.chooseUn * env.mm.nLeaf * env.mm.uLeaf)
    (Nat.mul_pos two_pos hv.nLeaf_pos)).trans
    (Nat.le_mul_of_pos_right _ (show 0 < 2 + 2 * env.rep.slotBits by omega))
  have ⟨hch, h1, h2, h3⟩ : _ ∧ _ ∧ _ ∧ _ :=
    ⟨hv.chooseUn_eq, base_tablesEnd_le_writeEnd env, hv.baseEndBit_fits, env.writeEndBit_le_endBit⟩
  dsimp only [MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep, MinimapBaseSubEnv.chooseUn] at *
  rw [hch] at hm ⊢
  wram_omega [hm, h1, h2, h3]

private def TransRangeDisj (env : MinimapBaseSubEnv) (r₀ r₁ : ℕ) (mem₁ mem₂ : ℕ → ℕ) : Prop :=
  ∀ off width,
    (off + width ≤ env.rep.transSubOff + r₀ * env.rep.subBits ∨
      env.rep.transSubOff + r₁ * env.rep.subBits ≤ off) →
    (off + width ≤ env.rep.transMetaOff + r₀ * (3 * env.rep.slotBits) ∨
      env.rep.transMetaOff + r₁ * (3 * env.rep.slotBits) ≤ off) →
    (off + width ≤ env.rep.relocOff + r₀ * (2 * env.mm.nLeaf) * (2 + 2 * env.rep.slotBits) ∨
      env.rep.relocOff + r₁ * (2 * env.mm.nLeaf) * (2 + 2 * env.rep.slotBits) ≤ off) →
    (off + width ≤ env.actOff ∨ env.scan.actEndBit ≤ off) →
    (off + width ≤ env.bufOff ∨ env.bufEndBit ≤ off) →
    readBitsAt env.mm.streamBase off width env.mm.w mem₂ =
      readBitsAt env.mm.streamBase off width env.mm.w mem₁

private theorem TransRangeDisj.rfl {env : MinimapBaseSubEnv} {r₀ r₁ : ℕ} {mem : ℕ → ℕ} :
    TransRangeDisj env r₀ r₁ mem mem := fun _ _ _ _ _ _ _ => _root_.rfl

private theorem TransRangeDisj.trans {env : MinimapBaseSubEnv} {r₀ r₁ r₂ : ℕ}
    {m₀ m₁ m₂ : ℕ → ℕ} (h01 : r₀ ≤ r₁) (h12 : r₁ ≤ r₂)
    (d01 : TransRangeDisj env r₀ r₁ m₀ m₁) (d12 : TransRangeDisj env r₁ r₂ m₁ m₂) :
    TransRangeDisj env r₀ r₂ m₀ m₂ := fun o w hs hm hr ha hb =>
  have := Nat.mul_le_mul_right (2 + 2 * env.rep.slotBits)
    (Nat.mul_le_mul_right (2 * env.mm.nLeaf) h01)
  have := Nat.mul_le_mul_right (2 + 2 * env.rep.slotBits)
    (Nat.mul_le_mul_right (2 * env.mm.nLeaf) h12)
  (d12 o w (by stride_omega) (by stride_omega) (by omega) ha hb).trans
    (d01 o w (by stride_omega) (by stride_omega) (by omega) ha hb)

private theorem trans_range_bounds {env : MinimapBaseSubEnv} {X fr r₁ : ℕ}
    (hv : env.Valid X fr) (hr₁ : r₁ ≤ env.chooseUn * env.mm.nLeaf * env.mm.uLeaf) :
    env.rep.transSubOff + r₁ * env.rep.subBits ≤ env.rep.transMetaOff ∧
    env.rep.transMetaOff + r₁ * (3 * env.rep.slotBits) ≤ env.rep.relocOff ∧
    env.rep.relocOff + r₁ * (2 * env.mm.nLeaf) * (2 + 2 * env.rep.slotBits) ≤
      mmTablesEndOff env.mm env.rep ∧
    env.rep.transSubOff + r₁ * env.rep.subBits ≤ mmTablesEndOff env.mm env.rep ∧
    env.rep.transMetaOff + r₁ * (3 * env.rep.slotBits) ≤ mmTablesEndOff env.mm env.rep ∧
    mmLookupEndOff env.mm ≤ env.rep.transSubOff ∧
    mmLookupEndOff env.mm ≤ env.rep.transMetaOff ∧
    mmLookupEndOff env.mm ≤ env.rep.relocOff ∧
    mmLookupEndOff env.mm ≤ mmTablesEndOff env.mm env.rep := by
  have h1 := Nat.mul_le_mul_right env.rep.subBits hr₁
  have h2 := Nat.mul_le_mul_right (3 * env.rep.slotBits) hr₁
  have h3 := Nat.mul_le_mul_right (2 + 2 * env.rep.slotBits)
    (Nat.mul_le_mul_right (2 * env.mm.nLeaf) hr₁)
  have ⟨hch, hts, htm, htr⟩ : _ ∧ _ ∧ _ ∧ _ :=
    ⟨hv.chooseUn_eq, hv.transSubOff_eq, hv.transMetaOff_eq, hv.relocOff_eq⟩
  dsimp only [MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep, MinimapBaseSubEnv.chooseUn] at *
  rw [hch] at h1 h2 h3
  exact ⟨by wram_omega [hts, htm, h1], by wram_omega [htm, htr, h2], by wram_omega [htr, h3],
    by wram_omega [hts, h1], by wram_omega [htm, h2], hts.ge, by wram_omega [htm],
    by wram_omega [htr], by wram_omega⟩

private theorem TransRangeDisj.preserve_row {env : MinimapBaseSubEnv} {X fr r₀ r₁ : ℕ}
    {scheme : DynamicMatching.Scheme env.mm.uLeaf env.mm.nLeaf} {m₀ m₁ : ℕ → ℕ}
    (hv : env.Valid X fr) (hr₁ : r₁ ≤ env.chooseUn * env.mm.nLeaf * env.mm.uLeaf)
    (hd : TransRangeDisj env r₀ r₁ m₀ m₁)
    {si : Fin (env.mm.uLeaf.choose env.mm.nLeaf)} {rO : Fin env.mm.nLeaf} {xN : Fin env.mm.uLeaf}
    {hxN : let S := (Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm si
      xN ∉ S.val.erase (S.val.orderEmbOfFin S.property rO)}
    (hrow_lt : transRow env si.val rO.val xN.val < r₀)
    (hrep : RowTransRep env scheme si rO xN hxN m₀) :
    RowTransRep env scheme si rO xN hxN m₁ := by
  have ⟨hm_ts, hm_tm, hrow_bd⟩ : _ ∧ _ ∧ _ :=
    ⟨StrideOmega.mul_add_le_of_lt (s := env.rep.subBits) hrow_lt,
      StrideOmega.mul_add_le_of_lt (s := 3 * env.rep.slotBits) hrow_lt,
      transRow_lt (Nat.lt_of_lt_of_eq si.isLt hv.chooseUn_eq.symm) rO.isLt xN.isLt⟩
  have ⟨hts_tm, htm_tr, htr_hi⟩ : _ ∧ _ ∧ _ :=
    ⟨transSub_entry_lt hv hrow_bd, transMeta_entry_lt hv hrow_bd, reloc_row_lt hv hrow_bd⟩
  obtain ⟨hts_end, htm_end, _, _, _, _, _, _, _⟩ := trans_range_bounds hv hr₁
  have ⟨htb, hts, htm, htr⟩ : _ ∧ _ ∧ _ ∧ _ :=
    ⟨hv.tables_buf_disjoint, hv.transSubOff_eq, hv.transMetaOff_eq, hv.relocOff_eq⟩
  refine hrep.congr ⟨?_, ?_, fun t ht => ?_⟩
  all_goals dsimp only [TransRangeDisj, MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep] at *
  · exact hd _ _ (Or.inl (by wram_omega [hm_ts]))
      (Or.inl (by wram_omega [hts_tm])) (Or.inl (by wram_omega [hts_tm, htm, htr]))
      (by wram_omega [hv.toScanValid.tables_act_disjoint, hts, hts_tm, htm])
      (by wram_omega [htb, hts, hts_tm, htm])
  · exact hd _ _ (Or.inr (by wram_omega [hts_end]))
      (Or.inl (by wram_omega [hm_tm])) (Or.inl (by wram_omega [htm_tr]))
      (by wram_omega [hv.toScanValid.tables_act_disjoint, htm, htm_tr, htr])
      (by wram_omega [htb, htm, htm_tr, htr])
  · have hcw :=
      StrideOmega.mul_add_le_of_lt (s := 2 + 2 * env.scan.elem.base.ctx.layout.slotBits) ht
    have hm_tr := Nat.mul_le_mul_right (2 + 2 * env.scan.elem.base.ctx.layout.slotBits)
      (StrideOmega.mul_add_le_of_lt (s := 2 * env.scan.elem.base.ctx.env.nLeaf) hrow_lt)
    rw [Nat.add_mul] at hm_tr
    rw [Nat.add_mul _ t]
    exact hd _ _ (Or.inr (by wram_omega [hts_end, htm_end, hcw]))
      (Or.inr (by wram_omega [htm_end, hcw])) (Or.inl (by wram_omega [hcw, hm_tr]))
      (by wram_omega [hv.toScanValid.tables_act_disjoint, htr, htr_hi, hcw])
      (by wram_omega [htb, htr, htr_hi, hcw])

private theorem TransRangeDisj.preserve_ctx {env : MinimapBaseSubEnv} {X fr r₀ r₁ : ℕ}
    {scheme : DynamicMatching.Scheme env.mm.uLeaf env.mm.nLeaf} {m₀ m₁ : ℕ → ℕ}
    (hv : env.Valid X fr) (hr₁ : r₁ ≤ env.chooseUn * env.mm.nLeaf * env.mm.uLeaf)
    (hd : TransRangeDisj env r₀ r₁ m₀ m₁)
    (helem : ElemTabRep env.scan.elem m₀)
    (hch : ChooseTabRep env.mm env.rep env.scan.elem.base.chooseOff m₀)
    (htab : MinimapTablesRep env.mm X scheme m₀)
    (hsch : ∀ i : Fin env.mm.uLeaf, IsPermSlice env.mm.streamBase
      (env.schemeOff + i.val * ((env.mm.uLeaf + env.mm.nLeaf) * (env.idBits + 1)))
      (env.idBits + 1) env.mm.w (env.mm.uLeaf + env.mm.nLeaf) (scheme i) m₀) :
    ElemTabRep env.scan.elem m₁ ∧
    ChooseTabRep env.mm env.rep env.scan.elem.base.chooseOff m₁ ∧
    MinimapTablesRep env.mm X scheme m₁ ∧
    (∀ i : Fin env.mm.uLeaf, IsPermSlice env.mm.streamBase
      (env.schemeOff + i.val * ((env.mm.uLeaf + env.mm.nLeaf) * (env.idBits + 1)))
      (env.idBits + 1) env.mm.w (env.mm.uLeaf + env.mm.nLeaf) (scheme i) m₁) := by
  obtain ⟨_, _, htr_end, hts_end, htm_end, hts_lo, htm_lo, htr_lo, hlook⟩ :=
    trans_range_bounds hv hr₁
  have htb := hv.tables_buf_disjoint
  dsimp only [TransRangeDisj, MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep] at *
  have hpr : ∀ o w lo hi,
      DisjointIntervals lo hi env.scan.elem.base.ctx.env.mmTabBitOff
        (mmTablesEndOff env.scan.elem.base.ctx.env env.scan.elem.base.ctx.layout) →
      DisjointIntervals lo hi env.actOff env.scan.actEndBit →
      DisjointIntervals lo hi env.bufOff env.bufEndBit →
      lo ≤ o → o + w ≤ hi → readBitsAt env.mm.streamBase o w env.mm.w m₁ =
        readBitsAt env.mm.streamBase o w env.mm.w m₀ := fun o w lo hi d1 d2 d3 hl hh =>
    hd o w (by wram_omega [d1, hts_lo, hts_end]) (by wram_omega [d1, htm_lo, htm_end])
      (by wram_omega [d1, htr_lo, htr_end]) (by wram_omega [d2]) (by wram_omega [d3])
  refine ⟨preserve_elem_of_disj (s := ⟨m₀, fr⟩) (t := ⟨m₁, fr⟩) hv helem fun o w hl hh =>
      hpr o w _ _ hv.tables_elem_disjoint.symm hv.toScanValid.elem_act_disjoint hv.elem_buf_disjoint
        hl hh,
    ⟨fun m hm j hj => ?_⟩,
    htab.congr fun o w hl hh => hd o w (Or.inl (by wram_omega [hts_lo]))
      (Or.inl (by wram_omega [htm_lo])) (Or.inl (by wram_omega [htr_lo]))
      (by wram_omega [hv.toScanValid.tables_act_disjoint, hlook])
      (by wram_omega [htb, hlook]),
    env.preserve_scheme_of_disj (s := ⟨m₀, fr⟩) (t := ⟨m₁, fr⟩) hsch fun o w hl hh =>
      hpr o w _ _ hv.scheme_tables_disjoint hv.scheme_act_disjoint hv.scheme_buf_disjoint hl hh⟩
  have hmul3 := StrideOmega.mul_add_le_of_lt (s := env.scan.elem.base.ctx.layout.subBits)
    (show m * (env.scan.elem.base.ctx.env.nLeaf + 1) + j <
      (env.scan.elem.base.ctx.env.uLeaf + 1) * (env.scan.elem.base.ctx.env.nLeaf + 1) by
      stride_omega)
  exact (hpr _ _ _ _ hv.toInitValid.tables_choose_disjoint.symm hv.choose_act_disjoint
    hv.choose_buf_disjoint (Nat.le_add_right _ _) (by wram_omega [hmul3])).trans
    (hch.choose_eq m hm j hj)

/-! ### 2. Inner transition loops (`transNewLoopProg`, `transOldLoopProg`, `transSubLoopProg`) -/

private def transNewStepProg : ((MinimapBaseSubEnv × ℕ) × ℕ) × ℕ → Memory.Prog ℕ
  | (((env, subIdx), rOld), xNew) => do
    let xOld ← readBitsAtGenProg ⟨env.mm.streamBase,
      env.elemOff + (subIdx * env.mm.nLeaf + rOld) * env.idBits, env.idBits, env.mm.w⟩
    let oldEntry ← readBitsAtGenProg ⟨env.mm.streamBase,
      env.mm.subTabOff + (subIdx * env.mm.uLeaf + xNew) * env.mm.subEntryBits,
      env.mm.subEntryBits, env.mm.w⟩
    if xNew ≠ xOld ∧ oldEntry ≠ 0 then pure (xNew + 1)
    else do
      let row := transRow env subIdx rOld xNew
      let sr ← setupSPrimeActProg ((env, subIdx), (xOld, xNew))
      let _ ← transRunRoundLoopProg (((env, ⟨⟨subIdx, rOld, xNew⟩, row⟩), 0), env.mm.uLeaf)
      let _ ← transEmitRowProg (env, ⟨subIdx, rOld, row, sr.1, sr.2⟩)
      pure (xNew + 1)

private def TransNewStepPre (w : ℕ) : ((MinimapBaseSubEnv × ℕ) × ℕ) × ℕ → Memory.State → Prop
  | (((env, subIdx), rOld), xNew), s =>
    ∃ (X : ℕ) (scheme : DynamicMatching.Scheme env.mm.uLeaf env.mm.nLeaf),
      env.mm.w = w ∧ env.Valid X s.frontier ∧ Memory.WellFormed w s ∧
      subIdx < env.chooseUn ∧ rOld < env.mm.nLeaf ∧ xNew < env.mm.uLeaf ∧
      ElemTabRep env.scan.elem s.mem ∧
      ChooseTabRep env.mm env.rep env.scan.elem.base.chooseOff s.mem ∧
      MinimapTablesRep env.mm X scheme s.mem ∧
      (∀ i : Fin env.mm.uLeaf, IsPermSlice env.mm.streamBase
        (env.schemeOff + i.val * ((env.mm.uLeaf + env.mm.nLeaf) * (env.idBits + 1)))
        (env.idBits + 1) env.mm.w (env.mm.uLeaf + env.mm.nLeaf) (scheme i) s.mem)

private theorem reloc_round_disj {env : MinimapBaseSubEnv} {row : ℕ} {m₁ m₂ : ℕ → ℕ}
    (hd : ∀ off width, (off + width ≤ env.actOff ∨ env.scan.actEndBit ≤ off) →
      (off + width ≤ env.bufOff ∨ env.bufEndBit ≤ off) →
      (off + width ≤ env.rep.relocOff + row * (2 * env.mm.nLeaf) * (2 + 2 * env.rep.slotBits) ∨
        env.rep.relocOff + row * (2 * env.mm.nLeaf) * (2 + 2 * env.rep.slotBits) +
          env.mm.nLeaf * (2 + 2 * env.rep.slotBits) ≤ off) →
      readBitsAt env.mm.streamBase off width env.mm.w m₂ =
        readBitsAt env.mm.streamBase off width env.mm.w m₁) :
    TransRangeDisj env row (row + 1) m₁ m₂ := fun o w _ _ hr ha hb =>
  hd o w ha hb (by
    have := Nat.mul_le_mul_right (2 + 2 * env.rep.slotBits)
      (Nat.le_mul_of_pos_left env.mm.nLeaf two_pos)
    have : (row + 1) * (2 * env.mm.nLeaf) * (2 + 2 * env.rep.slotBits) =
        row * (2 * env.mm.nLeaf) * (2 + 2 * env.rep.slotBits) +
          2 * env.mm.nLeaf * (2 + 2 * env.rep.slotBits) := by
      simp only [Nat.add_mul, Nat.one_mul]
    omega)

private theorem transNewStep_active_prefix {X subIdx rOld xNew : ℕ} {env : MinimapBaseSubEnv}
    {scheme : DynamicMatching.Scheme env.mm.uLeaf env.mm.nLeaf} {s : Memory.State}
    (hv : env.Valid X s.frontier) (hwf : Memory.WellFormed env.mm.w s)
    (hsub : subIdx < env.chooseUn) (hro : rOld < env.mm.nLeaf) (hx : xNew < env.mm.uLeaf)
    (helem : ElemTabRep env.scan.elem s.mem)
    (hch : ChooseTabRep env.mm env.rep env.scan.elem.base.chooseOff s.mem)
    (htab : MinimapTablesRep env.mm X scheme s.mem)
    (hsch : ∀ i : Fin env.mm.uLeaf, IsPermSlice env.mm.streamBase
      (env.schemeOff + i.val * ((env.mm.uLeaf + env.mm.nLeaf) * (env.idBits + 1)))
      (env.idBits + 1) env.mm.w (env.mm.uLeaf + env.mm.nLeaf) (scheme i) s.mem)
    (hxNew :
      let si : Fin (env.mm.uLeaf.choose env.mm.nLeaf) := ⟨subIdx, hv.chooseUn_eq ▸ hsub⟩
      let S := (Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm si
      (⟨xNew, hx⟩ : Fin env.mm.uLeaf) ∉ S.val.erase (S.val.orderEmbOfFin S.property ⟨rOld, hro⟩)) :
    let si : Fin (env.mm.uLeaf.choose env.mm.nLeaf) := ⟨subIdx, hv.chooseUn_eq ▸ hsub⟩
    let S := (Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm si
    let xOld := S.val.orderEmbOfFin S.property ⟨rOld, hro⟩
    let hS' := sPrime_card_eq S.property ⟨rOld, hro⟩ hxNew
    let S' : { T : Finset (Fin env.mm.uLeaf) // T.card = env.mm.nLeaf } :=
      ⟨insert ⟨xNew, hx⟩ (S.val.erase xOld), hS'⟩
    let row := transRow env subIdx rOld xNew
    let args : TransRowArgs := ⟨⟨subIdx, rOld, xNew⟩, row⟩
    let p1 := setupSPrimeActProg ((env, subIdx), (xOld.val, xNew))
    let sr := (Memory.spec 0).clientResult s p1
    let t1 := (Memory.spec 0).clientState s p1
    let p2 := transRunRoundLoopProg (((env, args), 0), env.mm.uLeaf)
    let t2 := (Memory.spec 0).clientState t1 p2
    Memory.FramedTriple env.mm.w s p1 (8 * env.mm.uLeaf + 10 * env.mm.nLeaf + 8)
      env.writeRegion (fun r' t' => r' = sr ∧ t' = t1) ∧
    iterationSafe transRunRoundStepProg TransRunRoundStepPre env.mm.w (env, args)
      env.mm.uLeaf 0 t1 ∧
    Memory.FramedTriple env.mm.w t1 p2
      (((4 * (env.mm.uLeaf + env.mm.nLeaf) + 16) * env.mm.nLeaf + 16 * env.mm.nLeaf) *
        env.mm.uLeaf) env.writeRegion (fun r' t' => r' = (Memory.spec 0).clientResult t1 p2 ∧
          t' = t2) ∧
    Memory.WellFormed env.mm.w t2 ∧ t2.frontier = s.frontier ∧
    sr.1 = (Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf S').val ∧
    sr.2 = ((S'.val.orderIsoOfFin hS').symm ⟨⟨xNew, hx⟩, mem_insert_self _ _⟩).val ∧
    ElemTabRep env.scan.elem t2.mem ∧ MinimapTablesRep env.mm X scheme t2.mem ∧
    (∀ r : Fin env.mm.nLeaf,
      readBitsAt env.mm.streamBase
        (env.rep.relocOff + (row * (2 * env.mm.nLeaf) + r.val) * (2 + 2 * env.rep.slotBits))
        env.rep.slotBits env.mm.w t2.mem =
        (DynamicMatching.matching scheme S'.val hS'.le
          (sPrimeElemEquiv S ⟨rOld, hro⟩ hxNew r)).val) ∧
    TransRangeDisj env row (row + 1) s.mem t2.mem := by
  intro si S xOld hS' S' row args p1 sr t1 p2 t2
  obtain ⟨_, _, hsr, ht1, hsa_ft, _, hwf1, hfr1, hns, hnrx, ha1, hb1, hd1⟩ :=
    (setupSPrimeActProg_ft hv hwf hsub helem hch hxNew).exists_eq
  subst hsr ht1
  have ⟨hv1, hrow⟩ : _ ∧ _ := ⟨hfr1.symm ▸ hv, transRow_lt hsub hro hx⟩
  have hd1' : TransRangeDisj env row (row + 1) s.mem t1.mem := fun o w _ _ _ ha _ => hd1 o w ha
  obtain ⟨he1, hc1, ht1, hs1⟩ := hd1'.preserve_ctx hv (by omega) helem hch htab hsch
  obtain ⟨hrl_safe, hrl_ft_full⟩ := transRunRoundLoopProg_ft (rOld := ⟨rOld, hro⟩)
    (xNew := ⟨xNew, hx⟩) hv1 hwf1 hsub hrow he1 hs1 hxNew ha1 hb1
  obtain ⟨_, _, hr2, ht2, hrl_ft, _, hwf2, hfr2, hrel2, hd2⟩ := hrl_ft_full.exists_eq
  subst hr2 ht2
  have hd2' : TransRangeDisj env row (row + 1) t1.mem t2.mem := reloc_round_disj hd2
  obtain ⟨he2, _, ht2, _⟩ := hd2'.preserve_ctx hv (by omega) he1 hc1 ht1 hs1
  exact ⟨hsa_ft, hrl_safe, hrl_ft, hwf2, hfr2.trans hfr1, hns, hnrx, he2, ht2, hrel2,
    fun o w hsm hme hr ha hb => (hd2' o w hsm hme hr ha hb).trans (hd1' o w hsm hme hr ha hb)⟩

private theorem transNewStep_realizes_aux {X subIdx rOld xNew : ℕ} {env : MinimapBaseSubEnv}
    {scheme : DynamicMatching.Scheme env.mm.uLeaf env.mm.nLeaf} {s : Memory.State}
    (hv : env.Valid X s.frontier) (hwf : Memory.WellFormed env.mm.w s)
    (hsub : subIdx < env.chooseUn) (hro : rOld < env.mm.nLeaf) (hx : xNew < env.mm.uLeaf)
    (helem : ElemTabRep env.scan.elem s.mem)
    (hch : ChooseTabRep env.mm env.rep env.scan.elem.base.chooseOff s.mem)
    (htab : MinimapTablesRep env.mm X scheme s.mem)
    (hsch : ∀ i : Fin env.mm.uLeaf, IsPermSlice env.mm.streamBase
      (env.schemeOff + i.val * ((env.mm.uLeaf + env.mm.nLeaf) * (env.idBits + 1)))
      (env.idBits + 1) env.mm.w (env.mm.uLeaf + env.mm.nLeaf) (scheme i) s.mem)
    (hnot : ¬(xNew ≠ readBitsAt env.mm.streamBase (env.elemOff + (subIdx * env.mm.nLeaf + rOld) *
        env.idBits) env.idBits env.mm.w s.mem ∧
      readBitsAt env.mm.streamBase (env.mm.subTabOff + (subIdx * env.mm.uLeaf + xNew) *
        env.mm.subEntryBits) env.mm.subEntryBits env.mm.w s.mem ≠ 0)) :
    let si : Fin (env.mm.uLeaf.choose env.mm.nLeaf) := ⟨subIdx, hv.chooseUn_eq ▸ hsub⟩
    let S := (Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm si
    let xOld := S.val.orderEmbOfFin S.property ⟨rOld, hro⟩
    let p1 := setupSPrimeActProg ((env, subIdx), (xOld.val, xNew))
    let t1 := (Memory.spec 0).clientState s p1
    let out := (Memory.spec 0).clientResult s p1
    let row := transRow env subIdx rOld xNew
    SetupSPrimeActPre env.mm.w ((env, subIdx), (xOld.val, xNew)) s ∧
    iterationSafe transRunRoundStepProg TransRunRoundStepPre env.mm.w
      (env, ⟨⟨subIdx, rOld, xNew⟩, row⟩) env.mm.uLeaf 0 t1 ∧
    TransEmitRowPre env.mm.w (env, ⟨subIdx, rOld, row, out.1, out.2⟩)
      ((Memory.spec 0).clientState t1 (transRunRoundLoopProg
        (((env, ⟨⟨subIdx, rOld, xNew⟩, row⟩), 0), env.mm.uLeaf))) := by
  intro si S xOld p1 t1 out row
  have hxNew : (⟨xNew, hx⟩ : Fin env.mm.uLeaf) ∉ S.val.erase xOld := fun hmem => by
    obtain ⟨hne, hm⟩ := mem_erase.mp hmem
    refine hnot ⟨helem si ⟨rOld, hro⟩ ▸ Fin.val_ne_of_ne hne, ?_⟩
    rw [htab.subTab_eq si ⟨xNew, hx⟩, dite_eq_left hm]
    omega
  obtain ⟨_, hrl_safe, _, _, hfr2, _, hr2, he2, ht2, hrel2, _⟩ :=
    transNewStep_active_prefix hv hwf hsub hro hx helem hch htab hsch hxNew
  exact ⟨⟨X, rOld, hsub, hro, hx, hv, rfl, hwf, helem, hch, rfl, hxNew⟩, hrl_safe,
    ⟨X, scheme, hsub, hro, ⟨xNew, hx⟩, hfr2.symm ▸ hv, rfl, transRow_lt hsub hro hx,
      hr2.trans_lt (Fin.isLt _), he2, ht2, hxNew, hrel2⟩⟩

private theorem realizes_transNewStep :
    Realizes .exact transNewStepProg WordEncoding.encode WordEncoding.encode
      TransNewStepPre (fun _ _ => 0) := by
  realize [realizes_readBitsAtGen, realizes_setupSPrimeAct, realizes_transRunRoundLoop,
    realizes_transEmitRow]
  all_goals
    clear hwords
    rcases d with ⟨⟨⟨env, subIdx⟩, rOld⟩, xNew⟩
    obtain ⟨X, scheme, hew, hv, hwf, hsub, hro, hx, helem, hch, htab, hsch⟩ := h
    subst hew
    have ⟨hu_lt, hfit, he_lt, hs_lt, hrow_lt⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ :=
      ⟨Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hv.uLeaf_add_nLeaf_lt_pow, hv.baseEndBit_fits,
        hv.elem_entry_lt hsub hro, (hv.subTab_entry_lt hsub hx).trans_le env.writeEndBit_le_endBit,
        (transRow_lt hsub hro hx).trans (chooseUn_mul_lt_pow hv)⟩
    have ⟨hid_le, hse_le⟩ : _ ∧ _ :=
      ⟨Nat.le_mul_of_pos_right (subIdx * env.mm.nLeaf + rOld) hv.toElemValid.idBits_pos,
        Nat.le_mul_of_pos_right (subIdx * env.mm.uLeaf + xNew) hv.toScanValid.subEntryBits_pos⟩
    repeat rw [clientState_readBitsAtGenProg] at *
    simp only [clientResult_readBitsAtGenProg] at *
    first
    | exact ⟨env.endBit, rfl, hv.w_pos, Nat.le_of_succ_le hv.toScanValid.idBits_succ_le_w, he_lt,
        hv.baseFrontier_le⟩
    | exact ⟨env.endBit, rfl, hv.w_pos, hv.subEntryBits_le_w, hs_lt, hv.baseFrontier_le⟩
    | (dsimp only [MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep, MinimapBaseSubEnv.chooseUn,
         MinimapBaseSubEnv.idBits, MinimapBaseSubEnv.elemOff, MinimapBaseSubEnv.actOff,
         MinimapBaseSubEnv.schemeOff, transRow, Fits] at *
       omega)
    | (obtain ⟨h1, h3, h4⟩ := transNewStep_realizes_aux hv hwf hsub hro hx helem hch htab hsch
         (by
           dsimp only [MinimapBaseSubEnv.mm, MinimapBaseSubEnv.idBits, MinimapBaseSubEnv.elemOff]
             at *
           exact fun ⟨hneq, _⟩ => hneq (by omega))
       rw [helem ⟨subIdx, hv.chooseUn_eq ▸ hsub⟩ ⟨rOld, hro⟩] at *
       first | exact h1 | exact h3 | exact h4)

private def transNewLoopProg : (((MinimapBaseSubEnv × ℕ) × ℕ) × ℕ) × ℕ → Memory.Prog ℕ
  | ((d, x₀), fuel) => iterate transNewStepProg d fuel x₀

private theorem realizes_transNewLoop :
    Realizes .exact transNewLoopProg WordEncoding.encode WordEncoding.encode
      (fun w ((d, x₀), fuel) s =>
        iterationSafe transNewStepProg TransNewStepPre w d fuel x₀ s)
      (fun _ _ => 0) :=
  Realizes.iterate₀ WordEncoding.encode WordEncoding.encode realizes_transNewStep fun _ _ => by
    prog_cost [transNewStepProg, memoryCost_readBitsAtGenProg]

private abbrev transStepCost (uLeaf nLeaf : ℕ) : ℕ :=
  8 * uLeaf + 24 * nLeaf + 22 +
    uLeaf * ((4 * (uLeaf + nLeaf) + 16) * nLeaf + 16 * nLeaf) + emitRelocCost nLeaf

private theorem transNewStepProg_ft {X subIdx rOld xNew : ℕ} {env : MinimapBaseSubEnv}
    {scheme : DynamicMatching.Scheme env.mm.uLeaf env.mm.nLeaf} {s : Memory.State}
    (hv : env.Valid X s.frontier) (hwf : Memory.WellFormed env.mm.w s)
    (hsub : subIdx < env.chooseUn) (hro : rOld < env.mm.nLeaf) (hx : xNew < env.mm.uLeaf)
    (helem : ElemTabRep env.scan.elem s.mem)
    (hch : ChooseTabRep env.mm env.rep env.scan.elem.base.chooseOff s.mem)
    (htab : MinimapTablesRep env.mm X scheme s.mem)
    (hsch : ∀ i : Fin env.mm.uLeaf, IsPermSlice env.mm.streamBase
      (env.schemeOff + i.val * ((env.mm.uLeaf + env.mm.nLeaf) * (env.idBits + 1)))
      (env.idBits + 1) env.mm.w (env.mm.uLeaf + env.mm.nLeaf) (scheme i) s.mem) :
    let si : Fin (env.mm.uLeaf.choose env.mm.nLeaf) := ⟨subIdx, hv.chooseUn_eq ▸ hsub⟩
    let S := (Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm si
    Memory.FramedTriple env.mm.w s (transNewStepProg (((env, subIdx), rOld), xNew))
      (transStepCost env.mm.uLeaf env.mm.nLeaf) env.writeRegion fun res s' =>
      res = xNew + 1 ∧ Memory.WellFormed env.mm.w s' ∧ s'.frontier = s.frontier ∧
      (∀ hxNew : (⟨xNew, hx⟩ : Fin env.mm.uLeaf) ∉
          S.val.erase (S.val.orderEmbOfFin S.property ⟨rOld, hro⟩),
        RowTransRep env scheme si ⟨rOld, hro⟩ ⟨xNew, hx⟩ hxNew s'.mem) ∧
      TransRangeDisj env (transRow env subIdx rOld xNew) (transRow env subIdx rOld xNew + 1)
        s.mem s'.mem := by
  intro si S
  let xOld := S.val.orderEmbOfFin S.property ⟨rOld, hro⟩
  let row := transRow env subIdx rOld xNew
  have hr1 := (readBitsAt_base_ft hv (hv.elem_entry_lt hsub hro) (width := env.idBits)).mono
    le_rfl fun _ _ h => And.intro (h.1.trans (helem si ⟨rOld, hro⟩)) h.2
  have hr2 := (readBitsAt_base_ft hv ((hv.subTab_entry_lt hsub hx).trans_le
      env.writeEndBit_le_endBit) (width := env.mm.subEntryBits)).mono
    le_rfl fun _ _ h => And.intro (h.1.trans (htab.subTab_eq si ⟨xNew, hx⟩)) h.2
  unfold transNewStepProg
  by_cases hm : (⟨xNew, hx⟩ : Fin env.mm.uLeaf) ∈ S.val.erase xOld
  · obtain ⟨hne, hmS⟩ := mem_erase.mp hm
    refine Memory.FramedTriple.mono (c := 2 + (2 + 0))
      (Memory.FramedTriple.call_eq hr1 (Set.empty_subset _)
        (Memory.FramedTriple.call_eq hr2 (Set.empty_subset _) ?_))
      (by
        dsimp only [transStepCost]
        omega) fun _ _ => id
    rw [dite_eq_left hmS, ite_eq_left ⟨Fin.val_ne_of_ne hne, by omega⟩]
    exact Memory.FramedTriple.pure ⟨rfl, hwf, rfl, fun hxNew => absurd hm hxNew, TransRangeDisj.rfl⟩
  · obtain ⟨hsa_ft, _, hrl_ft, hwf2, hfr2, hns, hnrx, he2, ht2, hrel2, hd12⟩ :=
      transNewStep_active_prefix hv hwf hsub hro hx helem hch htab hsch hm
    obtain ⟨_, _, _, _, hemit_ft, _, hwf3, hfr3, hts, htm, hcd, hd3⟩ :=
      (transEmitRowProg_ft (args := ⟨subIdx, rOld, row, _, _⟩) (hfr2.symm ▸ hv) hwf2 hsub rfl
        (transRow_lt hsub hro hx) he2 ht2 hm
        (hns.trans_lt (Nat.lt_of_lt_of_eq (Fin.isLt _) hv.chooseUn_eq.symm))
        (hnrx.trans_lt (Fin.isLt _)) hrel2).exists_eq
    rw [show transStepCost env.mm.uLeaf env.mm.nLeaf = 2 + (2 + ((8 * env.mm.uLeaf +
        10 * env.mm.nLeaf + 8) + ((((4 * (env.mm.uLeaf + env.mm.nLeaf) + 16) * env.mm.nLeaf +
        16 * env.mm.nLeaf) * env.mm.uLeaf) + ((10 + 14 * env.mm.nLeaf + emitRelocCost env.mm.nLeaf)
        + 0)))) by
      dsimp only [transStepCost]
      rw [Nat.mul_comm env.mm.uLeaf]
      omega]
    refine Memory.FramedTriple.call_eq hr1 (Set.empty_subset _)
      (Memory.FramedTriple.call_eq hr2 (Set.empty_subset _) ?_)
    rw [ite_eq_right (fun ⟨hne, hnz⟩ => by
      by_cases hmS : (⟨xNew, hx⟩ : Fin env.mm.uLeaf) ∈ S.val
      · exact hm (mem_erase.mpr ⟨Fin.ne_of_val_ne hne, hmS⟩)
      · exact hnz (dite_eq_right hmS))]
    refine Memory.FramedTriple.call_eq hsa_ft subset_rfl (Memory.FramedTriple.call_eq hrl_ft
      subset_rfl (Memory.FramedTriple.call_eq hemit_ft subset_rfl (Memory.FramedTriple.pure ?_)))
    exact ⟨rfl, hwf3, hfr3.trans hfr2, fun _ =>
      rowTransRep_of_emit hm (hts.trans hns) (htm.trans (congrArg (· + _) hnrx)) hcd,
      fun o w hsm hme hr ha hb => (hd3 o w hb hsm hme hr).trans (hd12 o w hsm hme hr ha hb)⟩

private theorem transNewLoopProg_ft {X subIdx rOld : ℕ} {env : MinimapBaseSubEnv}
    {scheme : DynamicMatching.Scheme env.mm.uLeaf env.mm.nLeaf} {s : Memory.State}
    (hv : env.Valid X s.frontier) (hwf : Memory.WellFormed env.mm.w s)
    (hsub : subIdx < env.chooseUn) (hro : rOld < env.mm.nLeaf)
    (helem : ElemTabRep env.scan.elem s.mem)
    (hch : ChooseTabRep env.mm env.rep env.scan.elem.base.chooseOff s.mem)
    (htab : MinimapTablesRep env.mm X scheme s.mem)
    (hsch : ∀ i : Fin env.mm.uLeaf, IsPermSlice env.mm.streamBase
      (env.schemeOff + i.val * ((env.mm.uLeaf + env.mm.nLeaf) * (env.idBits + 1)))
      (env.idBits + 1) env.mm.w (env.mm.uLeaf + env.mm.nLeaf) (scheme i) s.mem) :
    let si : Fin (env.mm.uLeaf.choose env.mm.nLeaf) := ⟨subIdx, hv.chooseUn_eq ▸ hsub⟩
    let S := (Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm si
    let r₀ := transRow env subIdx rOld 0
    iterationSafe transNewStepProg TransNewStepPre env.mm.w ((env, subIdx), rOld)
      env.mm.uLeaf 0 s ∧
    Memory.FramedTriple env.mm.w s (transNewLoopProg ((((env, subIdx), rOld), 0), env.mm.uLeaf))
      (env.mm.uLeaf * transStepCost env.mm.uLeaf env.mm.nLeaf) env.writeRegion fun _ s' =>
      Memory.WellFormed env.mm.w s' ∧ s'.frontier = s.frontier ∧
      (∀ (xNew : Fin env.mm.uLeaf)
        (hxNew : xNew ∉ S.val.erase (S.val.orderEmbOfFin S.property ⟨rOld, hro⟩)),
        RowTransRep env scheme si ⟨rOld, hro⟩ xNew hxNew s'.mem) ∧
      TransRangeDisj env r₀ (r₀ + env.mm.uLeaf) s.mem s'.mem := by
  intro si S r₀
  dsimp only [transNewLoopProg]
  rw [Nat.mul_comm env.mm.uLeaf]
  refine Memory.FramedTriple.iterate
    (fun k r t => r = k ∧ Memory.WellFormed env.mm.w t ∧ t.frontier = s.frontier ∧
      (∀ (xNew : Fin env.mm.uLeaf), xNew.val < k →
        ∀ hxNew : xNew ∉ S.val.erase (S.val.orderEmbOfFin S.property ⟨rOld, hro⟩),
          RowTransRep env scheme si ⟨rOld, hro⟩ xNew hxNew t.mem) ∧
      TransRangeDisj env r₀ (r₀ + k) s.mem t.mem)
    ⟨rfl, hwf, rfl, fun _ h => absurd h (Nat.not_lt_zero _), TransRangeDisj.rfl⟩
    (fun k hk r t ⟨hr, hwft, hfrt, hrep, hdt⟩ _ => by
      subst r
      have hvt : env.Valid X t.frontier := hfrt.symm ▸ hv
      have hrk_bd : r₀ + k < env.chooseUn * env.mm.nLeaf * env.mm.uLeaf := by
        simpa only [r₀, transRow, Nat.add_zero] using transRow_lt hsub hro hk
      obtain ⟨he, hc, ht, hs⟩ := hdt.preserve_ctx hv (by omega) helem hch htab hsch
      refine ⟨⟨X, scheme, rfl, hvt, hwft, hsub, hro, hk, he, hc, ht, hs⟩, ?_⟩
      refine (transNewStepProg_ft hvt hwft hsub hro hk he hc ht hs).mono le_rfl
        fun _ t' ⟨hr', hwft', hfrt', hrep', hdt'⟩ =>
          have hdt'' : TransRangeDisj env (r₀ + k) (r₀ + (k + 1)) t.mem t'.mem := by
            simpa only [r₀, transRow, Nat.add_zero, Nat.add_assoc] using hdt'
          ⟨hr', hwft', hfrt'.trans hfrt, fun x hxk hx => by
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hxk) with heq | hlt
      · obtain rfl : x = ⟨k, hk⟩ := Fin.ext heq
        exact hrep' hx
      · exact hdt''.preserve_row hv (by omega)
          (by
            dsimp only [si, r₀, transRow]
            omega)
          (hrep x hlt hx),
          hdt.trans (by omega) (by omega) hdt''⟩)
    (fun _ t ⟨_, hwft, hfrt, hrep, hdt⟩ _ => ⟨hwft, hfrt, fun x hx => hrep x x.isLt hx, hdt⟩)

private def transOldStepProg : (MinimapBaseSubEnv × ℕ) × ℕ → Memory.Prog ℕ
  | ((env, subIdx), rOld) =>
    if env.mm.uLeaf = 0 then do
      let _ ← readBitsAtGenProg ⟨env.mm.streamBase, env.actOff, 1, env.mm.w⟩
      pure (rOld + 1)
    else do
      let _ ← transNewLoopProg ((((env, subIdx), rOld), 0), env.mm.uLeaf)
      pure (rOld + 1)

private def TransOldStepPre (w : ℕ) : (MinimapBaseSubEnv × ℕ) × ℕ → Memory.State → Prop
  | ((env, subIdx), rOld), s =>
    ∃ (X : ℕ) (scheme : DynamicMatching.Scheme env.mm.uLeaf env.mm.nLeaf),
      env.mm.w = w ∧ env.Valid X s.frontier ∧ Memory.WellFormed w s ∧
      subIdx < env.chooseUn ∧ rOld < env.mm.nLeaf ∧
      ElemTabRep env.scan.elem s.mem ∧
      ChooseTabRep env.mm env.rep env.scan.elem.base.chooseOff s.mem ∧
      MinimapTablesRep env.mm X scheme s.mem ∧
      (∀ i : Fin env.mm.uLeaf, IsPermSlice env.mm.streamBase
        (env.schemeOff + i.val * ((env.mm.uLeaf + env.mm.nLeaf) * (env.idBits + 1)))
        (env.idBits + 1) env.mm.w (env.mm.uLeaf + env.mm.nLeaf) (scheme i) s.mem)

private theorem realizes_transOldStep :
    Realizes .exact transOldStepProg WordEncoding.encode WordEncoding.encode
      TransOldStepPre (fun _ _ => 0) := by
  realize [realizes_readBitsAtGen, realizes_transNewLoop] cases ⟨⟨env, subIdx⟩, rOld⟩
  all_goals
    clear hwords
    obtain ⟨X, scheme, hew, hv, hwf, hsub, hro, helem, hch, htab, hsch⟩ := h
    subst hew
    have hu0 : env.mm.uLeaf ≠ 0 := hv.toScanValid.uLeaf_eq ▸ Nat.ne_of_gt (Nat.two_pow_pos _)
    first
    | exact (transNewLoopProg_ft hv hwf hsub hro helem hch htab hsch).1
    | exact ⟨env.endBit, rfl, hv.w_pos, hv.w_pos,
        env.act_entry_lt (Nat.add_pos_right _ hv.nLeaf_pos), hv.baseFrontier_le⟩
    | (have ⟨h1, h2, h3, h4, h5⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ :=
         ⟨hv.uLeaf_add_nLeaf_lt_pow, hv.toInitValid.chooseUn_lt_pow_w, hv.baseEndBit_fits,
           env.act_entry_lt (Nat.add_pos_right _ hv.nLeaf_pos), hv.nLeaf_pos⟩
       dsimp only [MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep, MinimapBaseSubEnv.chooseUn,
         MinimapBaseSubEnv.actOff, Fits] at *
       omega)

private def transOldLoopProg : ((MinimapBaseSubEnv × ℕ) × ℕ) × ℕ → Memory.Prog ℕ
  | ((d, r₀), fuel) => iterate transOldStepProg d fuel r₀

private theorem realizes_transOldLoop :
    Realizes .exact transOldLoopProg WordEncoding.encode WordEncoding.encode
      (fun w ((d, r₀), fuel) s =>
        iterationSafe transOldStepProg TransOldStepPre w d fuel r₀ s)
      (fun _ _ => 0) :=
  Realizes.iterate₀ WordEncoding.encode WordEncoding.encode realizes_transOldStep fun _ _ => by
    dsimp only [transOldStepProg]
    split_ifs with h0
    · prog_cost [memoryCost_readBitsAtGenProg]
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h0
      prog_cost [transNewLoopProg, hk, iterate, transNewStepProg, memoryCost_readBitsAtGenProg]

private theorem transOldLoopProg_ft {X subIdx : ℕ} {env : MinimapBaseSubEnv}
    {scheme : DynamicMatching.Scheme env.mm.uLeaf env.mm.nLeaf} {s : Memory.State}
    (hv : env.Valid X s.frontier) (hwf : Memory.WellFormed env.mm.w s)
    (hsub : subIdx < env.chooseUn) (helem : ElemTabRep env.scan.elem s.mem)
    (hch : ChooseTabRep env.mm env.rep env.scan.elem.base.chooseOff s.mem)
    (htab : MinimapTablesRep env.mm X scheme s.mem)
    (hsch : ∀ i : Fin env.mm.uLeaf, IsPermSlice env.mm.streamBase
      (env.schemeOff + i.val * ((env.mm.uLeaf + env.mm.nLeaf) * (env.idBits + 1)))
      (env.idBits + 1) env.mm.w (env.mm.uLeaf + env.mm.nLeaf) (scheme i) s.mem) :
    let si : Fin (env.mm.uLeaf.choose env.mm.nLeaf) := ⟨subIdx, hv.chooseUn_eq ▸ hsub⟩
    let S := (Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm si
    let r₀ := transRow env subIdx 0 0
    iterationSafe transOldStepProg TransOldStepPre env.mm.w (env, subIdx) env.mm.nLeaf 0 s ∧
    Memory.FramedTriple env.mm.w s (transOldLoopProg (((env, subIdx), 0), env.mm.nLeaf))
      (env.mm.nLeaf * (env.mm.uLeaf * transStepCost env.mm.uLeaf env.mm.nLeaf))
      env.writeRegion fun _ s' =>
      Memory.WellFormed env.mm.w s' ∧ s'.frontier = s.frontier ∧
      (∀ (rOld : Fin env.mm.nLeaf) (xNew : Fin env.mm.uLeaf)
        (hxNew : xNew ∉ S.val.erase (S.val.orderEmbOfFin S.property rOld)),
        RowTransRep env scheme si rOld xNew hxNew s'.mem) ∧
      TransRangeDisj env r₀ (r₀ + env.mm.nLeaf * env.mm.uLeaf) s.mem s'.mem := by
  intro si S r₀
  dsimp only [transOldLoopProg]
  have hu0 : env.mm.uLeaf ≠ 0 := hv.toScanValid.uLeaf_eq ▸ Nat.ne_of_gt (Nat.two_pow_pos _)
  rw [Nat.mul_comm env.mm.nLeaf]
  refine Memory.FramedTriple.iterate
    (fun k r t => r = k ∧ Memory.WellFormed env.mm.w t ∧ t.frontier = s.frontier ∧
      (∀ (rOld : Fin env.mm.nLeaf), rOld.val < k → ∀ (xNew : Fin env.mm.uLeaf)
        (hxNew : xNew ∉ S.val.erase (S.val.orderEmbOfFin S.property rOld)),
          RowTransRep env scheme si rOld xNew hxNew t.mem) ∧
      TransRangeDisj env r₀ (r₀ + k * env.mm.uLeaf) s.mem t.mem)
    ⟨rfl, hwf, rfl, fun _ h => absurd h (Nat.not_lt_zero _), TransRangeDisj.rfl⟩
    (fun k hk r t ⟨hr, hwft, hfrt, hrep, hdt⟩ _ => by
      subst r
      have hvt : env.Valid X t.frontier := hfrt.symm ▸ hv
      have h2 : r₀ + (k + 1) * env.mm.uLeaf ≤ env.chooseUn * env.mm.nLeaf * env.mm.uLeaf := by
        simpa only [r₀, transRow, Nat.add_zero, Nat.add_mul] using
          Nat.mul_le_mul_right env.mm.uLeaf
            (show subIdx * env.mm.nLeaf + (k + 1) ≤ env.chooseUn * env.mm.nLeaf by stride_omega)
      have hku := Nat.add_le_add_left (Nat.mul_le_mul_right env.mm.uLeaf (Nat.le_add_right k 1)) r₀
      obtain ⟨he, hc, ht, hs⟩ := hdt.preserve_ctx hv (hku.trans h2) helem hch htab hsch
      refine ⟨⟨X, scheme, rfl, hvt, hwft, hsub, hk, he, hc, ht, hs⟩, ?_⟩
      obtain ⟨_, t', _, _, hnl_ft, _, hwft', hfrt', hrep', hdt'⟩ :=
        (transNewLoopProg_ft hvt hwft hsub hk he hc ht hs).2.exists_eq
      unfold transOldStepProg
      simp only [hu0, ↓reduceIte]
      framed_walk
      have hdt'' : TransRangeDisj env (r₀ + k * env.mm.uLeaf) (r₀ + (k + 1) * env.mm.uLeaf)
          t.mem t'.mem := by
        simpa only [r₀, transRow, Nat.add_zero, Nat.add_mul, Nat.one_mul, Nat.add_assoc] using hdt'
      refine ⟨rfl, hwft', hfrt'.trans hfrt, fun rO hrok xN hx => ?_,
        hdt.trans (Nat.le_add_right _ _) hku hdt''⟩
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hrok) with heq | hlt
      · obtain rfl : rO = ⟨k, hk⟩ := Fin.ext heq
        exact hrep' xN hx
      · exact hdt''.preserve_row hv h2
          (by have := StrideOmega.mul_add_le_of_lt (s := env.mm.uLeaf) hlt
              have := xN.isLt
              simp only [si, r₀, transRow, Nat.add_mul, Nat.add_zero] at *
              omega)
          (hrep rO hlt xN hx))
    (fun _ t ⟨_, hwft, hfrt, hrep, hdt⟩ _ => ⟨hwft, hfrt, fun rO => hrep rO rO.isLt, hdt⟩)

private def transSubStepProg : MinimapBaseSubEnv × ℕ → Memory.Prog ℕ
  | (env, subIdx) =>
    if env.mm.nLeaf = 0 then do
      let _ ← readBitsAtGenProg ⟨env.mm.streamBase, env.actOff, 1, env.mm.w⟩
      pure (subIdx + 1)
    else do
      let _ ← transOldLoopProg (((env, subIdx), 0), env.mm.nLeaf)
      pure (subIdx + 1)

private def TransSubStepPre (w : ℕ) : MinimapBaseSubEnv × ℕ → Memory.State → Prop
  | (env, subIdx), s =>
    ∃ (X : ℕ) (scheme : DynamicMatching.Scheme env.mm.uLeaf env.mm.nLeaf),
      env.mm.w = w ∧ env.Valid X s.frontier ∧ Memory.WellFormed w s ∧ subIdx < env.chooseUn ∧
      ElemTabRep env.scan.elem s.mem ∧
      ChooseTabRep env.mm env.rep env.scan.elem.base.chooseOff s.mem ∧
      MinimapTablesRep env.mm X scheme s.mem ∧
      (∀ i : Fin env.mm.uLeaf, IsPermSlice env.mm.streamBase
        (env.schemeOff + i.val * ((env.mm.uLeaf + env.mm.nLeaf) * (env.idBits + 1)))
        (env.idBits + 1) env.mm.w (env.mm.uLeaf + env.mm.nLeaf) (scheme i) s.mem)

private theorem realizes_transSubStep :
    Realizes .exact transSubStepProg WordEncoding.encode WordEncoding.encode
      TransSubStepPre (fun _ _ => 0) := by
  realize [realizes_readBitsAtGen, realizes_transOldLoop] cases ⟨env, subIdx⟩
  all_goals
    clear hwords
    obtain ⟨X, scheme, hew, hv, hwf, hsub, helem, hch, htab, hsch⟩ := h
    subst hew
    have hn0 : env.mm.nLeaf ≠ 0 := Nat.ne_of_gt hv.nLeaf_pos
    first
    | exact (transOldLoopProg_ft hv hwf hsub helem hch htab hsch).1
    | exact ⟨env.endBit, rfl, hv.w_pos, hv.w_pos,
        env.act_entry_lt (Nat.add_pos_right _ hv.nLeaf_pos), hv.baseFrontier_le⟩
    | (have ⟨h1, h2, h3, h4, h5⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ :=
         ⟨hv.uLeaf_add_nLeaf_lt_pow, hv.toInitValid.chooseUn_lt_pow_w, hv.baseEndBit_fits,
           env.act_entry_lt (Nat.add_pos_right _ hv.nLeaf_pos), hv.nLeaf_pos⟩
       dsimp only [MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep, MinimapBaseSubEnv.chooseUn,
         MinimapBaseSubEnv.actOff, Fits] at *
       omega)

private def transSubLoopProg : (MinimapBaseSubEnv × ℕ) × ℕ → Memory.Prog ℕ
  | ((env, s₀), fuel) => iterate transSubStepProg env fuel s₀

private theorem realizes_transSubLoop :
    Realizes .exact transSubLoopProg WordEncoding.encode WordEncoding.encode
      (fun w ((env, s₀), fuel) s =>
        iterationSafe transSubStepProg TransSubStepPre w env fuel s₀ s)
      (fun _ _ => 0) :=
  Realizes.iterate₀ WordEncoding.encode WordEncoding.encode realizes_transSubStep fun _ _ => by
    dsimp only [transSubStepProg]
    split_ifs with h0
    · prog_cost [memoryCost_readBitsAtGenProg]
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h0
      dsimp only [transOldLoopProg]
      rw [hk, iterate]
      dsimp only [transOldStepProg]
      rw [memoryCost_bind']
      split_ifs with hu0
      · prog_cost [memoryCost_readBitsAtGenProg]
      · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hu0
        prog_cost [transNewLoopProg, hm, iterate, transNewStepProg, memoryCost_readBitsAtGenProg]

private theorem transSubLoopProg_ft {X : ℕ} {env : MinimapBaseSubEnv}
    {scheme : DynamicMatching.Scheme env.mm.uLeaf env.mm.nLeaf} {s : Memory.State}
    (hv : env.Valid X s.frontier) (hwf : Memory.WellFormed env.mm.w s)
    (helem : ElemTabRep env.scan.elem s.mem)
    (hch : ChooseTabRep env.mm env.rep env.scan.elem.base.chooseOff s.mem)
    (htab : MinimapTablesRep env.mm X scheme s.mem)
    (hsch : ∀ i : Fin env.mm.uLeaf, IsPermSlice env.mm.streamBase
      (env.schemeOff + i.val * ((env.mm.uLeaf + env.mm.nLeaf) * (env.idBits + 1)))
      (env.idBits + 1) env.mm.w (env.mm.uLeaf + env.mm.nLeaf) (scheme i) s.mem) :
    iterationSafe transSubStepProg TransSubStepPre env.mm.w env env.chooseUn 0 s ∧
    Memory.FramedTriple env.mm.w s (transSubLoopProg ((env, 0), env.chooseUn))
      (env.chooseUn * (env.mm.nLeaf * (env.mm.uLeaf * transStepCost env.mm.uLeaf env.mm.nLeaf)))
      env.writeRegion fun _ s' =>
      Memory.WellFormed env.mm.w s' ∧ s'.frontier = s.frontier ∧
      (∀ (si : Fin (env.mm.uLeaf.choose env.mm.nLeaf)) (rOld : Fin env.mm.nLeaf)
        (xNew : Fin env.mm.uLeaf)
        (hxNew : let S := (Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm si
          xNew ∉ S.val.erase (S.val.orderEmbOfFin S.property rOld)),
        RowTransRep env scheme si rOld xNew hxNew s'.mem) ∧
      TransRangeDisj env 0 (env.chooseUn * env.mm.nLeaf * env.mm.uLeaf) s.mem s'.mem := by
  dsimp only [transSubLoopProg]
  have hn0 : env.mm.nLeaf ≠ 0 := Nat.ne_of_gt hv.nLeaf_pos
  rw [Nat.mul_comm env.chooseUn]
  refine Memory.FramedTriple.iterate
    (fun k r t => r = k ∧ Memory.WellFormed env.mm.w t ∧ t.frontier = s.frontier ∧
      (∀ (si : Fin (env.mm.uLeaf.choose env.mm.nLeaf)), si.val < k → ∀ (rOld : Fin env.mm.nLeaf)
        (xNew : Fin env.mm.uLeaf)
        (hxNew : let S := (Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm si
          xNew ∉ S.val.erase (S.val.orderEmbOfFin S.property rOld)),
          RowTransRep env scheme si rOld xNew hxNew t.mem) ∧
      TransRangeDisj env 0 (k * env.mm.nLeaf * env.mm.uLeaf) s.mem t.mem)
    ⟨rfl, hwf, rfl, fun _ h => absurd h (Nat.not_lt_zero _), TransRangeDisj.rfl⟩
    (fun k hk r t ⟨hr, hwft, hfrt, hrep, hdt⟩ _ => by
      subst r
      have hvt : env.Valid X t.frontier := hfrt.symm ▸ hv
      have hk1 := Nat.mul_le_mul_right env.mm.uLeaf (Nat.mul_le_mul_right env.mm.nLeaf hk.le)
      have hk2 := Nat.mul_le_mul_right env.mm.uLeaf (Nat.mul_le_mul_right env.mm.nLeaf hk)
      obtain ⟨he, hc, ht, hs⟩ := hdt.preserve_ctx hv hk1 helem hch htab hsch
      refine ⟨⟨X, scheme, rfl, hvt, hwft, hk, he, hc, ht, hs⟩, ?_⟩
      obtain ⟨_, t', _, _, hol_ft, _, hwft', hfrt', hrep', hdt'⟩ :=
        (transOldLoopProg_ft hvt hwft hk he hc ht hs).2.exists_eq
      unfold transSubStepProg
      simp only [hn0, ↓reduceIte]
      framed_walk
      have hdt'' : TransRangeDisj env (k * env.mm.nLeaf * env.mm.uLeaf)
          ((k + 1) * env.mm.nLeaf * env.mm.uLeaf) t.mem t'.mem := by
        simpa only [transRow, Nat.zero_mul, Nat.add_zero, Nat.add_mul, Nat.one_mul] using hdt'
      refine ⟨rfl, hwft', hfrt'.trans hfrt, fun si hsi rO xN hx => ?_,
        hdt.trans (Nat.zero_le _)
          (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_succ k))) hdt''⟩
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hsi) with heq | hlt
      · obtain rfl : si = ⟨k, hv.chooseUn_eq ▸ hk⟩ := Fin.ext heq
        exact hrep' rO xN hx
      · exact hdt''.preserve_row hv hk2
          (by have hmul := Nat.mul_le_mul_right env.mm.uLeaf
                (show si.val * env.mm.nLeaf + rO.val + 1 ≤ k * env.mm.nLeaf by
                  stride_omega [rO.isLt])
              have := xN.isLt
              simp only [transRow, Nat.add_mul, Nat.one_mul] at hmul ⊢
              omega)
          (hrep si hlt rO xN hx))
    (fun _ t ⟨_, hwft, hfrt, hrep, hdt⟩ _ =>
      ⟨hwft, hfrt, fun si => hrep si (Nat.lt_of_lt_of_eq si.isLt hv.chooseUn_eq.symm), hdt⟩)

/-! ### 3. Top-level initialization (`initTransTablesGenProg`, `initMinimapTablesGenProg`) -/

/-- Worst-case deterministic memory cost bound for `initMinimapTablesGenProg`. -/
@[expose] def initMinimapTablesCost (uLeaf nLeaf chooseUn : ℕ) : ℕ :=
  initBaseSubtablesCost uLeaf nLeaf chooseUn +
    (8 * uLeaf + 24 * nLeaf + 22 +
      uLeaf * ((4 * (uLeaf + nLeaf) + 16) * nLeaf + 16 * nLeaf) + emitRelocCost nLeaf) *
      (chooseUn * nLeaf * uLeaf)

private def initTransTablesGenProg (env : MinimapBaseSubEnv) : Memory.Prog Unit := do
  let _ ← transSubLoopProg ((env, 0), env.chooseUn)
  pure ()

/-- Word-RAM program initializing all shared `Minimap` lookup and transition tables (`powK`,
`chooseTab`, `subTab`, `transSub`, `transMeta`, `relocTab`) from an already-sampled
`DynamicMatching.Scheme`. -/
def initMinimapTablesGenProg (env : MinimapBaseSubEnv) : Memory.Prog Unit := do
  initBaseSubtablesGenProg env
  initTransTablesGenProg env

/-- Precondition for parameter-free Word-RAM realization of `initMinimapTablesGenProg`. -/
@[expose] def InitMinimapTablesPre (w : ℕ) (env : MinimapBaseSubEnv) (s : Memory.State) : Prop :=
  ∃ (X : ℕ) (scheme : DynamicMatching.Scheme env.mm.uLeaf env.mm.nLeaf),
    env.mm.w = w ∧ env.Valid X s.frontier ∧ Memory.WellFormed w s ∧
    (∀ i : Fin env.mm.uLeaf, IsPermSlice env.mm.streamBase
      (env.schemeOff + i.val * ((env.mm.uLeaf + env.mm.nLeaf) * (env.idBits + 1)))
      (env.idBits + 1) env.mm.w (env.mm.uLeaf + env.mm.nLeaf) (scheme i) s.mem)

private theorem initTransTablesGenProg_ft {X : ℕ} {env : MinimapBaseSubEnv}
    {scheme : DynamicMatching.Scheme env.mm.uLeaf env.mm.nLeaf} {s : Memory.State}
    (hv : env.Valid X s.frontier) (hwf : Memory.WellFormed env.mm.w s)
    (helem : ElemTabRep env.scan.elem s.mem)
    (hch : ChooseTabRep env.mm env.rep env.scan.elem.base.chooseOff s.mem)
    (htab : MinimapTablesRep env.mm X scheme s.mem)
    (hsch : ∀ i : Fin env.mm.uLeaf, IsPermSlice env.mm.streamBase
      (env.schemeOff + i.val * ((env.mm.uLeaf + env.mm.nLeaf) * (env.idBits + 1)))
      (env.idBits + 1) env.mm.w (env.mm.uLeaf + env.mm.nLeaf) (scheme i) s.mem) :
    Memory.FramedTriple env.mm.w s (initTransTablesGenProg env)
      (transStepCost env.mm.uLeaf env.mm.nLeaf * (env.chooseUn * env.mm.nLeaf * env.mm.uLeaf))
      env.writeRegion fun _ s' =>
      Memory.WellFormed env.mm.w s' ∧ s'.frontier = s.frontier ∧
      MinimapTablesRep env.mm X scheme s'.mem ∧
      MinimapTransRep env.mm env.rep scheme s'.mem ∧
      ChooseTabRep env.mm env.rep env.scan.elem.base.chooseOff s'.mem := by
  obtain ⟨_, t, _, _, hsub_ft, _, hwft, hfrt, hrep, hdt⟩ :=
    (transSubLoopProg_ft hv hwf helem hch htab hsch).2.exists_eq
  rw [show transStepCost env.mm.uLeaf env.mm.nLeaf *
      (env.chooseUn * env.mm.nLeaf * env.mm.uLeaf) = env.chooseUn * (env.mm.nLeaf *
      (env.mm.uLeaf * transStepCost env.mm.uLeaf env.mm.nLeaf)) + 0 by
    simp only [Nat.add_zero, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]]
  unfold initTransTablesGenProg
  framed_walk
  obtain ⟨_, hc, ht, _⟩ := hdt.preserve_ctx hv le_rfl helem hch htab hsch
  exact ⟨hwft, hfrt, ht, ⟨⟨hv.two_nLeaf_lt_slotBits, hv.subBits_le_w, hv.three_slotBits_le_w,
    hv.transSubOff_eq, hv.transMetaOff_eq, hv.relocOff_eq⟩, hv.toInitValid.subBits_pos, hrep⟩, hc⟩

/-- Uniform `Realizes .exact` certificate for `initMinimapTablesGenProg`. -/
theorem realizes_initMinimapTablesGen :
    Realizes .exact initMinimapTablesGenProg WordEncoding.encode WordEncoding.encode
      InitMinimapTablesPre (fun _ _ => 0) := by
  realize [realizes_initBaseSubtablesGen, realizes_transSubLoop]
  all_goals
    clear hwords
    obtain ⟨X, scheme, hew, hv, hwf, hsch⟩ := h
    subst hew
    obtain ⟨_, _, _, hwf1, hfr1, htab1, hch1, helem1, hsch1⟩ :=
      framedTriple_iff_realization.mp (initBaseSubtablesGenProg_ft hv hwf hsch)
    first
    | exact ⟨X, rfl, hv, hwf⟩
    | exact (transSubLoopProg_ft (hfr1.symm ▸ hv) hwf1 helem1 hch1 htab1 hsch1).1

/-- `Memory.FramedTriple` specification of `initMinimapTablesGenProg`, proving
`MinimapTablesRep`, `MinimapTransRep`, and `ChooseTabRep` while leaving disjoint regions
untouched. -/
theorem initMinimapTablesGenProg_framedTriple (env : MinimapBaseSubEnv) (X : ℕ)
    (scheme : DynamicMatching.Scheme env.mm.uLeaf env.mm.nLeaf) (s : Memory.State)
    (hv : env.Valid X s.frontier) (hwf : Memory.WellFormed env.mm.w s)
    (hsch : ∀ (i : Fin env.mm.uLeaf), IsPermSlice env.mm.streamBase
      (env.schemeOff + i.val * ((env.mm.uLeaf + env.mm.nLeaf) * (env.idBits + 1)))
      (env.idBits + 1) env.mm.w (env.mm.uLeaf + env.mm.nLeaf) (scheme i) s.mem) :
    Memory.FramedTriple env.mm.w s (initMinimapTablesGenProg env)
      (initMinimapTablesCost env.mm.uLeaf env.mm.nLeaf env.chooseUn)
      env.writeRegion fun _ s' =>
      Memory.WellFormed env.mm.w s' ∧ s'.frontier = s.frontier ∧
      MinimapTablesRep env.mm X scheme s'.mem ∧
      MinimapTransRep env.mm env.rep scheme s'.mem ∧
      ChooseTabRep env.mm env.rep env.scan.elem.base.chooseOff s'.mem := by
  obtain ⟨_, t, _, _, hb_ft, _, hwf1, hfr1, htab1, hch1, helem1, hsch1⟩ :=
    (initBaseSubtablesGenProg_ft hv hwf hsch).exists_eq
  obtain ⟨_, t2, _, _, ht_ft, _, hwf2, hfr2, htab2, htr2, hch2⟩ :=
    (initTransTablesGenProg_ft (hfr1.symm ▸ hv) hwf1 helem1 hch1 htab1 hsch1).exists_eq
  dsimp only [transStepCost] at ht_ft
  unfold initMinimapTablesGenProg initMinimapTablesCost
  framed_walk
  exact ⟨hwf2, hfr2.trans hfr1, htab2, htr2, hch2⟩

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy

end
