/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.MinimapInit.TransSetupMatch
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RelocCompile
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Tactic.StrideOmega
import CslibFrontier.Tactic.ValidProg

/-!
# Shared `Minimap` Transition Commit and Multi-Round Matching on the Word RAM

Intermediate Word-RAM realization step toward `#5349` ([LiLiangYuZhou2024];
[arXiv:2310.20536v1, §3.4, Lemma 3.7](https://arxiv.org/html/2310.20536v1#S3.SS4)), compiling and
verifying Word-RAM transition-row indexing and round matching/commit over `MinimapBaseSubEnv`:
transition-row indexing (`transRow`, `rowRelocEnv`) with slice bounds and disjointness
(`transSub_entry_lt`, `transMeta_entry_lt`, `reloc_row_lt`, `rowRelocEnv_valid`,
`transSub_disj_reloc`, `transMeta_disj_reloc`) and the multi-round transition matching loop
(`transRunRoundStepProg`, `transRunRoundLoopProg`) consumed by the downstream transition-table
emitter (`MinimapInit.TransEmit` / `TransBuild`) under `#5349`, staging `slotBits`-wide
`DynamicMatching.matching` target slot indices in the low `slotBits` bits of the first `nLeaf`
entries of `relocTab[row]` before downstream `emitRelocGenProg (rowRelocEnv env row)` overwrites row
`row` with `(2 + 2 * slotBits)`-bit relocation instructions. Target-array construction and
relocation/transition-table initialization remain open under `#5349`. The `TransRowArgs` wrapper,
`MinimapBaseSubEnv` / `RelocEmitEnv` bridges, and Word-RAM realizations here are original
intermediate formalization infrastructure.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.TransRowArgs`: 4-word
  register-encoded replacement and relocation target row descriptor (`replace`, `row`).
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.transRow`: linearized row index
  `(subIdx * nLeaf + rOld) * uLeaf + xNew` for transition tables.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.rowRelocEnv`: `RelocEmitEnv`
  descriptor targeting row `row` of `relocTab`.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.transRunRoundStepProg`,
  `TransRunRoundStepPre`, `transRunRoundLoopProg`: multi-round post-replacement matching/commit
  step, precondition, and bounded loop staging `slotBits`-wide target slot indices in `relocTab`.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.transRow_lt`,
  `base_tablesEnd_le_writeEnd`, `transSub_entry_lt`, `transMeta_entry_lt`, `reloc_row_lt`,
  `reloc_entry_bd`, `writeBitsAt_base_step`, `rowRelocEnv_valid`,
  `transSub_disj_reloc`, `transMeta_disj_reloc`: layout bounds, `RelocEmitEnv.Valid` witness, and
  pairwise slice disjointness for transition-row slices.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.memoryCost_transRunRoundStep_pos`,
  `frontier_transRunRoundStep`, `clientResult_transRunRoundStep`: step cost positivity, frontier
  preservation, and step return-index lemmas for `transRunRoundStepProg`.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.realizes_transRunRoundLoop`,
  `transRunRoundLoopProg_ft`: uniform `Realizes .exact` and `Memory.FramedTriple` correctness
  staging `DynamicMatching.matching` target slot indices in row `row` of `relocTab`.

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

attribute [local wram_arith] MinimapBaseSubEnv.bufEndBit
  MinimapScanEnv.schemeEndBit MinimapScanEnv.actEndBit MinimapElemEnv.elemEndBit
  mmTablesEndOff mmRelocOff mmTransMetaOff mmLookupEndOff mmSubTabOff DisjointIntervals
  MinimapBaseSubEnv.chooseUn MinimapBaseSubEnv.idBits MinimapBaseSubEnv.elemOff
  MinimapBaseSubEnv.actOff MinimapBaseSubEnv.schemeOff MinimapBaseSubEnv.bufOff
  RelocEmitEnv.bufOff RelocEmitEnv.outOff

/-! ### 1. Transition row indexing, `RelocEmitEnv` slices, and layout disjointness -/

/-- Row-commit and multi-round matching arguments bundling replacement parameters `replace` and
target relocation row `row`. -/
structure TransRowArgs where
  /-- Post-replacement parameters `(subIdx, rOld, xNew)`. -/
  replace : TransReplaceArgs
  /-- Target row index `row < chooseUn * nLeaf * uLeaf` in `relocTab`. -/
  row : ℕ
  deriving DecidableEq

/-- Faithful 4-word encoding of `TransRowArgs`. -/
word_enc_structure encTransRowArgs : TransRowArgs where
  replace : encTransReplaceArgs, row : wordWords

instance : WordEncoding TransRowArgs := ⟨4, encTransRowArgs⟩

/-- Linearized transition row index `(subIdx * nLeaf + rOld) * uLeaf + xNew`. -/
abbrev transRow (env : MinimapBaseSubEnv) (subIdx rOld xNew : ℕ) : ℕ :=
  (subIdx * env.mm.nLeaf + rOld) * env.mm.uLeaf + xNew

/-- A transition row index lies strictly below `chooseUn * nLeaf * uLeaf`. -/
theorem transRow_lt {subIdx rOld xNew : ℕ} {env : MinimapBaseSubEnv}
    (hsub : subIdx < env.chooseUn) (hr : rOld < env.mm.nLeaf) (hx : xNew < env.mm.uLeaf) :
    transRow env subIdx rOld xNew < env.chooseUn * env.mm.nLeaf * env.mm.uLeaf := by
  dsimp only [transRow]
  stride_omega

/-- Specialization of `RelocEmitEnv` targeting row `row` of `relocTab`. -/
abbrev rowRelocEnv (env : MinimapBaseSubEnv) (row : ℕ) : RelocEmitEnv where
  w := env.mm.w
  streamBase := env.mm.streamBase
  nLeaf := env.mm.nLeaf
  slotBits := env.rep.slotBits
  bufOff := env.bufOff
  outOff := env.rep.relocOff + row * (2 * env.mm.nLeaf) * (2 + 2 * env.rep.slotBits)

/-- Shared lookup and transition tables end within `env.writeEndBit`. -/
theorem base_tablesEnd_le_writeEnd (env : MinimapBaseSubEnv) :
    mmTablesEndOff env.mm env.rep ≤ env.writeEndBit :=
  ((le_max_left _ _).trans (le_max_left _ _)).trans ((le_max_left _ _).trans (le_max_left _ _))

/-- Entry `row` of `transSub` fits strictly within `[transSubOff, mmTransMetaOff)`. -/
theorem transSub_entry_lt {X fr row : ℕ} {env : MinimapBaseSubEnv} (hv : env.Valid X fr)
    (hrow : row < env.chooseUn * env.mm.nLeaf * env.mm.uLeaf) :
    env.rep.transSubOff + row * env.rep.subBits + env.rep.subBits ≤
      mmTransMetaOff env.mm env.rep := by
  dsimp only [MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep] at *
  stride_omega [hv.chooseUn_eq, hv.transSubOff_eq]

/-- Entry `row` of `transMeta` fits strictly within `[transMetaOff, mmRelocOff)`. -/
theorem transMeta_entry_lt {X fr row : ℕ} {env : MinimapBaseSubEnv} (hv : env.Valid X fr)
    (hrow : row < env.chooseUn * env.mm.nLeaf * env.mm.uLeaf) :
    env.rep.transMetaOff + row * (3 * env.rep.slotBits) + 3 * env.rep.slotBits ≤
      mmRelocOff env.mm env.rep := by
  dsimp only [MinimapBaseSubEnv.chooseUn, MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep] at *
  rw [hv.chooseUn_eq] at hrow
  stride_omega [hv.transMetaOff_eq]

/-- Row `row` of `relocTab` fits strictly within `[relocOff, mmTablesEndOff)`. -/
theorem reloc_row_lt {X fr row : ℕ} {env : MinimapBaseSubEnv} (hv : env.Valid X fr)
    (hrow : row < env.chooseUn * env.mm.nLeaf * env.mm.uLeaf) :
    env.rep.relocOff + row * (2 * env.mm.nLeaf) * (2 + 2 * env.rep.slotBits) +
      2 * env.mm.nLeaf * (2 + 2 * env.rep.slotBits) ≤ mmTablesEndOff env.mm env.rep := by
  dsimp only [MinimapBaseSubEnv.chooseUn, MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep] at *
  have h1 := Nat.add_mul _ _ _ ▸ Nat.mul_le_mul_right
    (2 + 2 * env.scan.elem.base.ctx.layout.slotBits)
    (StrideOmega.mul_add_le_of_lt (s := 2 * env.scan.elem.base.ctx.env.nLeaf)
      (hv.chooseUn_eq ▸ hrow))
  wram_omega [hv.relocOff_eq]

/-- `rowRelocEnv env row` satisfies `RelocEmitEnv.Valid env.writeEndBit fr` when `row` is in
range. -/
theorem rowRelocEnv_valid {X fr row : ℕ} {env : MinimapBaseSubEnv} (hv : env.Valid X fr)
    (hrow : row < env.chooseUn * env.mm.nLeaf * env.mm.uLeaf) :
    (rowRelocEnv env row).Valid env.writeEndBit fr := by
  have hrl := reloc_row_lt hv hrow
  have hdisj := hv.tables_buf_disjoint
  refine ⟨hv.nLeaf_pos, ?_, ?_, le_max_right _ _, hrl.trans (base_tablesEnd_le_writeEnd env),
    ?_, env.writeEndBit_le_endBit.trans_lt hv.baseEndBit_fits, hv.frontier_writeEnd⟩
  all_goals
    dsimp only [MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep] at *
    wram_omega [hv.relocOff_eq, hv.transMetaOff_eq, hv.transSubOff_eq,
      hv.two_le_slotBits hv.nLeaf_pos, hv.three_slotBits_le_w, hv.two_nLeaf_lt_slotBits]

/-- Slice `transSub` is disjoint from every relocation micro-instruction `t` in row `row`. -/
theorem transSub_disj_reloc {X fr row t : ℕ} {env : MinimapBaseSubEnv} (hv : env.Valid X fr) :
    DisjointIntervals env.rep.transSubOff (mmTransMetaOff env.mm env.rep)
      (env.rep.relocOff + (row * (2 * env.mm.nLeaf) + t) * (2 + 2 * env.rep.slotBits))
      (env.rep.relocOff + (row * (2 * env.mm.nLeaf) + t) * (2 + 2 * env.rep.slotBits) +
        (2 + 2 * env.rep.slotBits)) := by
  dsimp only [MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep] at *
  exact Or.inl (by wram_omega [hv.transMetaOff_eq, hv.relocOff_eq])

/-- Slice `transMeta` is disjoint from every relocation micro-instruction `t` in row `row`. -/
theorem transMeta_disj_reloc {X fr row t : ℕ} {env : MinimapBaseSubEnv} (hv : env.Valid X fr) :
    DisjointIntervals env.rep.transMetaOff (mmRelocOff env.mm env.rep)
      (env.rep.relocOff + (row * (2 * env.mm.nLeaf) + t) * (2 + 2 * env.rep.slotBits))
      (env.rep.relocOff + (row * (2 * env.mm.nLeaf) + t) * (2 + 2 * env.rep.slotBits) +
        (2 + 2 * env.rep.slotBits)) := by
  dsimp only [MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep] at *
  exact Or.inl (by wram_omega [hv.relocOff_eq])

/-! ### 2. Round-commit loop (`transCommitStepProg` / `transCommitLoopProg`) -/

/-- Entry `(row, j)` of `relocTab` lies within `[mmTabBitOff, mmTablesEndOff]` and strictly
below `env.endBit`. -/
theorem reloc_entry_bd {X fr row j : ℕ} {env : MinimapBaseSubEnv} (hv : env.Valid X fr)
    (hrow : row < env.chooseUn * env.mm.nLeaf * env.mm.uLeaf) (hj : j < 2 * env.mm.nLeaf) :
    env.mm.mmTabBitOff ≤ env.rep.relocOff +
      (row * (2 * env.mm.nLeaf) + j) * (2 + 2 * env.rep.slotBits) ∧
    env.rep.relocOff + (row * (2 * env.mm.nLeaf) + j) * (2 + 2 * env.rep.slotBits) +
      (2 + 2 * env.rep.slotBits) ≤ mmTablesEndOff env.mm env.rep ∧
    env.rep.relocOff + (row * (2 * env.mm.nLeaf) + j) * (2 + 2 * env.rep.slotBits) <
      env.endBit := by
  have hrl := reloc_row_lt hv hrow
  have hjm := StrideOmega.mul_add_le_of_lt (s := 2 + 2 * env.rep.slotBits) hj
  have htb := (base_tablesEnd_le_writeEnd env).trans env.writeEndBit_le_endBit
  dsimp only [MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep] at *
  rw [Nat.add_mul]
  exact ⟨by wram_omega [hv.relocOff_eq, hv.transMetaOff_eq, hv.transSubOff_eq], by omega, by omega⟩

private theorem reloc_entry_disj_act {X fr row j : ℕ} {env : MinimapBaseSubEnv}
    (hv : env.Valid X fr) (hrow : row < env.chooseUn * env.mm.nLeaf * env.mm.uLeaf)
    (hj : j < 2 * env.mm.nLeaf) :
    env.rep.relocOff + (row * (2 * env.mm.nLeaf) + j) * (2 + 2 * env.rep.slotBits) +
      env.rep.slotBits ≤ env.actOff ∨
    env.scan.actEndBit ≤
      env.rep.relocOff + (row * (2 * env.mm.nLeaf) + j) * (2 + 2 * env.rep.slotBits) := by
  obtain ⟨hlo, hhi, _⟩ := reloc_entry_bd hv hrow hj
  dsimp only [MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep] at *
  wram_omega [hv.tables_act_disjoint]

private theorem trans_reloc_pos_lt {env : MinimapBaseSubEnv} {X fr row r : ℕ}
    (hv : env.Valid X fr) (hrow : row < env.chooseUn * env.mm.nLeaf * env.mm.uLeaf)
    (hr : r < env.mm.nLeaf) :
    env.rep.relocOff + (row * (2 * env.mm.nLeaf) + r) * (2 + 2 * env.rep.slotBits) <
      env.writeEndBit :=
  (Nat.lt_add_of_pos_right (Nat.add_pos_left two_pos (2 * env.rep.slotBits))).trans_le
    ((reloc_entry_bd hv hrow (by omega : r < 2 * env.mm.nLeaf)).2.1.trans
      (base_tablesEnd_le_writeEnd env))

private def transCommitStepProg : (MinimapBaseSubEnv × TransRowArgs) × ℕ → Memory.Prog ℕ := fun x =>
  match x with
  | ((env, args), r) => do
    let a ← readTransElemProg ((env, args.replace), r)
    let v ← readBitsAtGenProg ⟨env.mm.streamBase,
      env.bufOff + r * env.rep.slotBits, env.rep.slotBits, env.mm.w⟩
    if 0 < v ∧ v ≤ env.mm.nLeaf then do
      writeBitsAtGenProg (⟨env.mm.streamBase, env.actOff + a, 1, env.mm.w⟩, 0)
      writeBitsAtGenProg
        (⟨env.mm.streamBase, env.actOff + env.mm.uLeaf + (v - 1), 1, env.mm.w⟩, 0)
      writeBitsAtGenProg (⟨env.mm.streamBase,
        env.rep.relocOff + (args.row * (2 * env.mm.nLeaf) + r) * (2 + 2 * env.rep.slotBits),
        env.rep.slotBits, env.mm.w⟩, v - 1)
      pure (r + 1)
    else pure (r + 1)

private def TransCommitStepPre (w : ℕ) :
    (MinimapBaseSubEnv × TransRowArgs) × ℕ → Memory.State → Prop
  | ((env, args), r), s =>
    ∃ X, env.mm.w = w ∧ env.Valid X s.frontier ∧ args.replace.subIdx < env.chooseUn ∧
      args.replace.xNew < env.mm.uLeaf ∧ args.row < env.chooseUn * env.mm.nLeaf * env.mm.uLeaf ∧
      r < env.mm.nLeaf

private theorem realizes_transCommitStep :
    Realizes .exact transCommitStepProg WordEncoding.encode WordEncoding.encode
      TransCommitStepPre (fun _ _ => 0) := by
  realize [realizes_readTransElem, realizes_readBitsAtGen, realizes_writeBitsAtGen]
  all_goals
    clear hwords
    rcases d with ⟨⟨env, ⟨⟨subIdx, rOld, xNew⟩, row⟩⟩, r⟩
    obtain ⟨X, rfl, hv, hsub, hx, hrow, hr⟩ := h
    have := clientResult_readTransElem_lt (args := ⟨subIdx, rOld, xNew⟩) (r := r) hv hx
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hv.roundFacts
    have := trans_reloc_pos_lt hv hrow hr
    have := Nat.le_mul_of_pos_right (row * (2 * env.mm.nLeaf) + r)
      (Nat.add_pos_left two_pos (2 * env.rep.slotBits))
    have := hv.buf_entry_lt hr
    have := env.writeEndBit_le_endBit
    have := env.actEndBit_le_writeEnd
    have := hv.three_slotBits_le_w
    have := hv.two_nLeaf_lt_slotBits
    simp only [clientState_readTransElem, clientState_readBitsAtGenProg,
      clientState_writeBitsAtGenProg] at *
    dsimp only [BitAccessPre, Fits, MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep,
      MinimapScanEnv.actEndBit, MinimapBaseSubEnv.actOff] at *
    first
      | exact ⟨X, rfl, hv, hsub, hr, hx⟩
      | exact ⟨env.endBit, rfl, hv.w_pos, by omega, by omega, hv.baseFrontier_le⟩
      | stride_omega

private def transCommitLoopProg :
    ((MinimapBaseSubEnv × TransRowArgs) × ℕ) × ℕ → Memory.Prog ℕ
  | ((d, r₀), fuel) => iterate transCommitStepProg d fuel r₀

private theorem realizes_transCommitLoop :
    Realizes .exact transCommitLoopProg WordEncoding.encode WordEncoding.encode
      (fun w ((d, r₀), fuel) s =>
        iterationSafe transCommitStepProg TransCommitStepPre w d fuel r₀ s)
      (fun _ _ => 0) :=
  Realizes.iterate₀ WordEncoding.encode WordEncoding.encode realizes_transCommitStep fun _ _ => by
    prog_cost [transCommitStepProg, clientState_readTransElem, memoryCost_readBitsAtGenProg]

private theorem frontier_transCommitStep {d a t} :
    ((Memory.spec 0).clientState t (transCommitStepProg (d, a))).frontier = t.frontier := by
  rcases d with ⟨env, args⟩
  simp [transCommitStepProg, client_simps, clientState_readTransElem,
    clientState_readBitsAtGenProg, clientState_writeBitsAtGenProg]

private abbrev CommitStepPost (env : MinimapBaseSubEnv) (row r : ℕ) (a : Fin env.mm.uLeaf)
    (rm : Option (Fin env.mm.nLeaf)) (s : Memory.State) (res : ℕ) (s' : Memory.State) : Prop :=
  res = r + 1 ∧ Memory.WellFormed env.mm.w s' ∧ s'.frontier = s.frontier ∧
  (∀ u : Fin env.mm.uLeaf, readBitsAt env.mm.streamBase (env.actOff + u.val) 1 env.mm.w s'.mem =
    if u = a ∧ rm.isSome then 0
    else readBitsAt env.mm.streamBase (env.actOff + u.val) 1 env.mm.w s.mem) ∧
  (∀ b' : Fin env.mm.nLeaf, readBitsAt env.mm.streamBase (env.actOff + env.mm.uLeaf + b'.val) 1
      env.mm.w s'.mem =
    if rm = some b' then 0
    else readBitsAt env.mm.streamBase (env.actOff + env.mm.uLeaf + b'.val) 1 env.mm.w s.mem) ∧
  (readBitsAt env.mm.streamBase
      (env.rep.relocOff + (row * (2 * env.mm.nLeaf) + r) * (2 + 2 * env.rep.slotBits))
      env.rep.slotBits env.mm.w s'.mem =
    match rm with
    | some b => b.val
    | none => readBitsAt env.mm.streamBase
      (env.rep.relocOff + (row * (2 * env.mm.nLeaf) + r) * (2 + 2 * env.rep.slotBits))
      env.rep.slotBits env.mm.w s.mem) ∧
  (∀ off width, (off + width ≤ env.actOff ∨ env.scan.actEndBit ≤ off) →
    (off + width ≤ env.rep.relocOff + (row * (2 * env.mm.nLeaf) + r) *
        (2 + 2 * env.rep.slotBits) ∨
      env.rep.relocOff + (row * (2 * env.mm.nLeaf) + r) * (2 + 2 * env.rep.slotBits) +
        env.rep.slotBits ≤ off) →
    readBitsAt env.mm.streamBase off width env.mm.w s'.mem =
      readBitsAt env.mm.streamBase off width env.mm.w s.mem)

private theorem reloc_row_disj_tables {X row m off width : ℕ} {env : MinimapBaseSubEnv}
    {fr : ℕ} (hv : env.Valid X fr)
    (hrow : row < env.chooseUn * env.mm.nLeaf * env.mm.uLeaf) (hm_le : m ≤ 2 * env.mm.nLeaf)
    (hm : off + width ≤ env.mm.mmTabBitOff ∨ mmTablesEndOff env.mm env.rep ≤ off) :
    off + width ≤ env.rep.relocOff + row * (2 * env.mm.nLeaf) * (2 + 2 * env.rep.slotBits) ∨
      env.rep.relocOff + row * (2 * env.mm.nLeaf) * (2 + 2 * env.rep.slotBits) +
        m * (2 + 2 * env.rep.slotBits) ≤ off := by
  have hrb := reloc_row_lt hv hrow
  have hml := Nat.mul_le_mul_right (2 + 2 * env.rep.slotBits) hm_le
  dsimp only [MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep] at *
  wram_omega [hv.relocOff_eq, hv.transMetaOff_eq, hv.transSubOff_eq]

private theorem elemTab_preserve_of_reloc {X row m : ℕ} {env : MinimapBaseSubEnv}
    {s t : Memory.State} (hv : env.Valid X s.frontier)
    (hrow : row < env.chooseUn * env.mm.nLeaf * env.mm.uLeaf) (hm_le : m ≤ 2 * env.mm.nLeaf)
    (helem : ElemTabRep env.scan.elem s.mem)
    (hdisj : ∀ off width, (off + width ≤ env.actOff ∨ env.scan.actEndBit ≤ off) →
      (off + width ≤ env.bufOff ∨ env.bufEndBit ≤ off) →
      (off + width ≤ env.rep.relocOff + row * (2 * env.mm.nLeaf) * (2 + 2 * env.rep.slotBits) ∨
        env.rep.relocOff + row * (2 * env.mm.nLeaf) * (2 + 2 * env.rep.slotBits) +
          m * (2 + 2 * env.rep.slotBits) ≤ off) →
      readBitsAt env.mm.streamBase off width env.mm.w t.mem =
        readBitsAt env.mm.streamBase off width env.mm.w s.mem) :
    ElemTabRep env.scan.elem t.mem :=
  preserve_elem_of_disj hv helem fun o w _ _ =>
    hdisj o w (by wram_omega [hv.elem_act_disjoint]) (by wram_omega [hv.elem_buf_disjoint])
      (reloc_row_disj_tables hv hrow hm_le (off := o) (width := w)
        (by wram_omega [hv.tables_elem_disjoint]))

/-- Single-write memory step and `Memory.FramedTriple` at `pos < env.writeEndBit`. -/
theorem writeBitsAt_base_step {X pos width val : ℕ} {env : MinimapBaseSubEnv}
    {s : Memory.State} (hwf : Memory.WellFormed env.mm.w s) (hv : env.Valid X s.frontier)
    (hwid : width ≤ env.mm.w) (hlt : pos < env.writeEndBit) :
    let s' : Memory.State :=
      ⟨writeBitsAt env.mm.streamBase pos width env.mm.w s.mem val, s.frontier⟩
    Memory.WellFormed env.mm.w s' ∧
    (val < 2 ^ width → readBitsAt env.mm.streamBase pos width env.mm.w s'.mem = val) ∧
    (∀ off w', (off + w' ≤ pos ∨ pos + width ≤ off) →
      readBitsAt env.mm.streamBase off w' env.mm.w s'.mem =
        readBitsAt env.mm.streamBase off w' env.mm.w s.mem) ∧
    Memory.FramedTriple env.mm.w s (writeBitsAtGenProg (⟨env.mm.streamBase, pos, width, env.mm.w⟩,
      val)) 4 env.writeRegion fun res t => res = () ∧ t = s' :=
  let hr := writeBitsAt_region_step env.mm.streamBase env.mm.w hv.w_pos hwf hwid
    (lo := pos) (hi := pos + width) le_rfl le_rfl (val := val)
  ⟨hr.1, hr.2.2.1, hr.2.2.2.1, writeBitsAt_base_ft hv hwf hwid hlt⟩

private theorem commitStep_ft {X subIdx r row : ℕ} {env : MinimapBaseSubEnv}
    {rOld : Fin env.mm.nLeaf} {xNew : Fin env.mm.uLeaf} {s : Memory.State}
    (hv : env.Valid X s.frontier) (hwf : Memory.WellFormed env.mm.w s)
    (hsub : subIdx < env.chooseUn) (hr : r < env.mm.nLeaf)
    (hrow : row < env.chooseUn * env.mm.nLeaf * env.mm.uLeaf)
    (helem : ElemTabRep env.scan.elem s.mem)
    (hxNew : let S := ((Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm
        ⟨subIdx, hv.chooseUn_eq ▸ hsub⟩)
      xNew ∉ S.val.erase (S.val.orderEmbOfFin S.property rOld))
    (rm : Option (Fin env.mm.nLeaf))
    (hbuf : readBitsAt env.mm.streamBase (env.bufOff + r * env.rep.slotBits) env.rep.slotBits
      env.mm.w s.mem = match rm with | none => 0 | some b => 1 + b.val) :
    let si : Fin (env.mm.uLeaf.choose env.mm.nLeaf) := ⟨subIdx, hv.chooseUn_eq ▸ hsub⟩
    let S := (Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm si
    let a := (sPrimeElemEquiv S rOld hxNew ⟨r, hr⟩).val
    Memory.FramedTriple env.mm.w s
      (transCommitStepProg ((env, ⟨⟨subIdx, rOld.val, xNew.val⟩, row⟩), r))
      16 env.writeRegion (CommitStepPost env row r a rm s) := by
  intro si S a
  have hr_el := (readTransElemProg_ft (args := (⟨subIdx, rOld.val, xNew.val⟩ : TransReplaceArgs))
    hv hsub hr helem).mono le_rfl fun v s' h => (⟨h.1.trans (by simp [a, S, si,
      sPrimeElemEquiv_apply_val, apply_ite Fin.val, Fin.ext_iff]), h.2⟩ : v = a.val ∧ s' = s)
  have hr_buf := readBitsAt_base_ft_val hv
    ((hv.buf_entry_lt hr).trans_le env.writeEndBit_le_endBit) hbuf
  unfold transCommitStepProg
  rcases rm with _ | b <;> dsimp only at hr_buf
  · framed_triple [hr_el, hr_buf, (by omega : ¬(0 < (0 : ℕ) ∧ 0 ≤ env.mm.nLeaf))]
    · exact ⟨rfl, hwf, rfl, fun _ => by simp, fun _ => by simp, rfl, fun _ _ _ _ => rfl⟩
    · exact (by decide : 2 + (2 + max 0 0) ≤ 16)
  · have hdisj := reloc_entry_disj_act hv hrow (by omega : r < 2 * env.mm.nLeaf)
    have : env.actOff + (env.mm.uLeaf + env.mm.nLeaf) ≤ env.writeEndBit := env.actEndBit_le_writeEnd
    obtain ⟨hwf1, hv1, hp1, hf1⟩ := writeBitsAt_base_step (pos := env.actOff + a.val) (val := 0)
      hwf hv hv.w_pos (by omega)
    obtain ⟨hwf2, hv2, hp2, hf2⟩ := writeBitsAt_base_step (val := 0)
      (pos := env.actOff + env.mm.uLeaf + b.val) hwf1 hv hv.w_pos (by omega)
    obtain ⟨hwf3, hv3, hp3, hf3⟩ := writeBitsAt_base_step (val := b.val) hwf2 hv
      hv.slotBits_le_w (trans_reloc_pos_lt hv hrow hr)
    framed_triple [hr_el, hr_buf, (by omega : 0 < 1 + b.val ∧ 1 + b.val ≤ env.mm.nLeaf),
      Nat.add_sub_cancel_left, hf1, hf2, hf3]
    dsimp only [CommitStepPost, MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep,
      MinimapScanEnv.actEndBit, MinimapBaseSubEnv.actOff] at *
    exact ⟨rfl, hwf3, rfl,
      fun u => (hp3 _ _ (by omega)).trans ((hp2 _ _ (Or.inl (by omega))).trans
        (if hu : u = a then by simpa [hu] using hv1 (by positivity)
        else by simpa [hu] using hp1 _ 1 (by grind))),
      fun b' => (hp3 _ _ (by omega)).trans
        (if hbb : b' = b then by simpa [hbb] using hv2 (by positivity)
        else by simpa [Ne.symm hbb] using (hp2 _ 1 (by grind)).trans (hp1 _ 1 (by grind))),
      hv3 (Nat.lt_trans (b.isLt.trans_le (Nat.le_add_right_of_le
        (Nat.le_mul_of_pos_left _ two_pos))) hv.two_nLeaf_lt_slotBits),
      fun o w ha hrw => (hp3 o w hrw).trans ((hp2 o w (by omega)).trans (hp1 o w (by omega)))⟩

private theorem act_mask_step {n k : ℕ} {A P : Prop} {Q : Fin n → Prop}
    [Decidable A] [Decidable P] [Decidable (∀ j : Fin n, j.val < k → Q j)]
    [Decidable (∀ j : Fin n, j.val < k + 1 → Q j)] (hk : k < n) (hP : ¬P ↔ Q ⟨k, hk⟩) :
    (if P then 0 else if A ∧ ∀ j : Fin n, j.val < k → Q j then 1 else 0) =
      if A ∧ ∀ j : Fin n, j.val < k + 1 → Q j then 1 else 0 := by
  split_ifs <;> grind [Fin.ext_iff]

private abbrev TransCommitLoopInv (env : MinimapBaseSubEnv) (row : ℕ) (s₀ : Memory.State)
    (π : DynamicMatching.RoundPerm env.mm.uLeaf env.mm.nLeaf)
    (A : Finset (Fin env.mm.uLeaf)) (B : Finset (Fin env.mm.nLeaf))
    (f : Fin env.mm.nLeaf → Fin env.mm.uLeaf) (k r : ℕ) (t : Memory.State) : Prop :=
  r = k ∧ Memory.WellFormed env.mm.w t ∧ t.frontier = s₀.frontier ∧
  (∀ u : Fin env.mm.uLeaf, readBitsAt env.mm.streamBase (env.actOff + u.val) 1 env.mm.w t.mem =
    if u ∈ A ∧ ∀ j : Fin env.mm.nLeaf, j.val < k → f j = u →
      (DynamicMatching.roundMatchOpt π A B (f j)).isNone then 1 else 0) ∧
  (∀ b : Fin env.mm.nLeaf, readBitsAt env.mm.streamBase (env.actOff + env.mm.uLeaf + b.val) 1
      env.mm.w t.mem =
    if b ∈ B ∧ ∀ j : Fin env.mm.nLeaf, j.val < k →
      DynamicMatching.roundMatchOpt π A B (f j) ≠ some b then 1 else 0) ∧
  (∀ (j : Fin env.mm.nLeaf), j.val < k →
    readBitsAt env.mm.streamBase
      (env.rep.relocOff + (row * (2 * env.mm.nLeaf) + j.val) * (2 + 2 * env.rep.slotBits))
      env.rep.slotBits env.mm.w t.mem =
    match DynamicMatching.roundMatchOpt π A B (f j) with
    | some b => b.val
    | none => readBitsAt env.mm.streamBase
      (env.rep.relocOff + (row * (2 * env.mm.nLeaf) + j.val) * (2 + 2 * env.rep.slotBits))
      env.rep.slotBits env.mm.w s₀.mem) ∧
  (∀ off width, (off + width ≤ env.actOff ∨ env.scan.actEndBit ≤ off) →
    (off + width ≤ env.rep.relocOff + row * (2 * env.mm.nLeaf) * (2 + 2 * env.rep.slotBits) ∨
      env.rep.relocOff + row * (2 * env.mm.nLeaf) * (2 + 2 * env.rep.slotBits) +
        k * (2 + 2 * env.rep.slotBits) ≤ off) →
    readBitsAt env.mm.streamBase off width env.mm.w t.mem =
      readBitsAt env.mm.streamBase off width env.mm.w s₀.mem)

private theorem transCommitLoopProg_ft {X subIdx row : ℕ} {env : MinimapBaseSubEnv}
    {rOld : Fin env.mm.nLeaf} {xNew : Fin env.mm.uLeaf}
    {π : DynamicMatching.RoundPerm env.mm.uLeaf env.mm.nLeaf}
    {A : Finset (Fin env.mm.uLeaf)} {B : Finset (Fin env.mm.nLeaf)} {s : Memory.State}
    (hv : env.Valid X s.frontier) (hwf : Memory.WellFormed env.mm.w s)
    (hsub : subIdx < env.chooseUn) (hrow : row < env.chooseUn * env.mm.nLeaf * env.mm.uLeaf)
    (helem : ElemTabRep env.scan.elem s.mem)
    (hxNew : let S := ((Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm
        ⟨subIdx, hv.chooseUn_eq ▸ hsub⟩)
      xNew ∉ S.val.erase (S.val.orderEmbOfFin S.property rOld))
    (hA_sub : let S := ((Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm
        ⟨subIdx, hv.chooseUn_eq ▸ hsub⟩)
      A ⊆ insert xNew (S.val.erase (S.val.orderEmbOfFin S.property rOld)))
    (hA : ∀ u : Fin env.mm.uLeaf,
      readBitsAt env.mm.streamBase (env.actOff + u.val) 1 env.mm.w s.mem = if u ∈ A then 1 else 0)
    (hB : ∀ b : Fin env.mm.nLeaf,
      readBitsAt env.mm.streamBase (env.actOff + env.mm.uLeaf + b.val) 1 env.mm.w s.mem =
        if b ∈ B then 1 else 0)
    (hbuf : ∀ r : Fin env.mm.nLeaf,
      readBitsAt env.mm.streamBase (env.bufOff + r.val * env.rep.slotBits) env.rep.slotBits
        env.mm.w s.mem =
        let S := ((Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm
          ⟨subIdx, hv.chooseUn_eq ▸ hsub⟩)
        match DynamicMatching.roundMatchOpt π A B (sPrimeElemEquiv S rOld hxNew r).val with
        | none => 0 | some b => 1 + b.val) :
    let si : Fin (env.mm.uLeaf.choose env.mm.nLeaf) := ⟨subIdx, hv.chooseUn_eq ▸ hsub⟩
    let S := (Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm si
    let f := sPrimeElemEquiv S rOld hxNew
    let st' := DynamicMatching.roundStep π (A, B)
    let args : TransRowArgs := ⟨⟨subIdx, rOld.val, xNew.val⟩, row⟩
    iterationSafe transCommitStepProg TransCommitStepPre env.mm.w (env, args) env.mm.nLeaf 0 s ∧
    Memory.FramedTriple env.mm.w s (transCommitLoopProg (((env, args), 0), env.mm.nLeaf))
      (16 * env.mm.nLeaf) env.writeRegion fun _ s' =>
      Memory.WellFormed env.mm.w s' ∧ s'.frontier = s.frontier ∧
      (∀ u : Fin env.mm.uLeaf,
        readBitsAt env.mm.streamBase (env.actOff + u.val) 1 env.mm.w s'.mem =
          if u ∈ st'.1 then 1 else 0) ∧
      (∀ b : Fin env.mm.nLeaf,
        readBitsAt env.mm.streamBase (env.actOff + env.mm.uLeaf + b.val) 1 env.mm.w s'.mem =
          if b ∈ st'.2 then 1 else 0) ∧
      (∀ (r : Fin env.mm.nLeaf),
        readBitsAt env.mm.streamBase
          (env.rep.relocOff + (row * (2 * env.mm.nLeaf) + r.val) * (2 + 2 * env.rep.slotBits))
          env.rep.slotBits env.mm.w s'.mem =
          match DynamicMatching.roundMatchOpt π A B (f r).val with
          | some b => b.val
          | none => readBitsAt env.mm.streamBase
            (env.rep.relocOff + (row * (2 * env.mm.nLeaf) + r.val) * (2 + 2 * env.rep.slotBits))
            env.rep.slotBits env.mm.w s.mem) ∧
      (∀ off width, (off + width ≤ env.actOff ∨ env.scan.actEndBit ≤ off) →
        (off + width ≤ env.rep.relocOff + row * (2 * env.mm.nLeaf) * (2 + 2 * env.rep.slotBits) ∨
          env.rep.relocOff + row * (2 * env.mm.nLeaf) * (2 + 2 * env.rep.slotBits) +
            env.mm.nLeaf * (2 + 2 * env.rep.slotBits) ≤ off) →
        readBitsAt env.mm.streamBase off width env.mm.w s'.mem =
          readBitsAt env.mm.streamBase off width env.mm.w s.mem) := by
  intro si S f st' args
  refine Memory.FramedTriple.iterate (d := (env, args)) (n := env.mm.nLeaf) (a₀ := 0) (c := 16)
    (TransCommitLoopInv env row s π A B fun j => (f j).val)
    ⟨rfl, hwf, rfl, by simp [hA], by simp [hB], fun _ _ => by omega, fun _ _ _ _ => rfl⟩
    (fun _ hk k t ⟨rfl, hwft, hfrt, hAt, hBt, hrel, hdisj⟩ _ => by
      let sb := env.scan.elem.base.ctx.layout.slotBits
      have hmk := StrideOmega.mul_add_le_of_lt (b := env.scan.elem.base.ctx.env.nLeaf) (s := sb) hk
      have hbuf_k := (hdisj (env.bufOff + k * sb) sb (by wram_omega [hv.act_buf_disjoint, hmk])
        (reloc_row_disj_tables hv hrow (m := k) (by omega) (off := env.bufOff + k * sb)
          (width := sb) (by wram_omega [hv.tables_buf_disjoint, hmk]))).trans (hbuf ⟨k, hk⟩)
      refine ⟨⟨X, rfl, hfrt.symm ▸ hv, hsub, xNew.isLt, hrow, hk⟩,
        (commitStep_ft (hfrt.symm ▸ hv) hwft hsub hk hrow (elemTab_preserve_of_reloc hv hrow
          (by omega) helem fun o w ha _ hr => hdisj o w ha hr) hxNew _ hbuf_k).mono le_rfl
        fun _ t' ⟨hr', hwft', hfrt', hA', hB', hrel', hdt'⟩ => ⟨hr', hwft', hfrt'.trans hfrt,
          fun u => (hA' u).trans (hAt u ▸ act_mask_step hk
            ⟨fun hn e => by simpa [f, S, si, Option.not_isSome_iff_eq_none, e.symm] using hn,
             fun hq ⟨e, hs⟩ => by simp [f, S, si, Option.isNone_iff_eq_none.mp (hq e.symm)] at hs⟩),
          fun b => (hB' b).trans (hBt b ▸ act_mask_step hk Iff.rfl),
          fun j hjk => ?_, fun off wid ha hrw => ?_⟩⟩
      · have hda := reloc_entry_disj_act hv hrow (by omega : j.val < 2 * env.mm.nLeaf)
        rcases Nat.lt_succ_iff_lt_or_eq.mp hjk with hlt | heq
        · exact (hdt' _ _ hda (Or.inl (by stride_omega))).trans (hrel j hlt)
        · obtain rfl : j = ⟨k, hk⟩ := Fin.ext heq
          exact hrel'.trans (match DynamicMatching.roundMatchOpt π A B (f ⟨k, hk⟩).val with
            | some _ => rfl
            | none => hdisj _ _ hda (Or.inr (by simp [Nat.add_mul, Nat.add_assoc])))
      · simp only [Nat.add_mul, Nat.one_mul, ← Nat.add_assoc] at hrw
        refine (hdt' off wid ha ?_).trans (hdisj off wid ha (hrw.imp id (by omega)))
        rw [Nat.add_mul, ← Nat.add_assoc]
        exact hrw.imp (by omega) (by omega))
    fun _ t ⟨_, hwft, hfrt, hAt, hBt, hrel, hdt⟩ _ => by
      have g : ∀ a ∈ A, ∃ j : Fin env.mm.nLeaf, (f j).val = a := fun a ha =>
        ⟨f.symm ⟨a, hA_sub ha⟩, congrArg Subtype.val (f.apply_symm_apply ⟨a, hA_sub ha⟩)⟩
      simp only [st', DynamicMatching.roundStep_fst, DynamicMatching.roundStep_snd, mem_filter]
      exact ⟨hwft, hfrt,
        fun u => (hAt u).trans (if_congr
          ⟨fun p => ⟨p.1, (g u p.1).elim fun j e => e ▸ p.2 j j.isLt e⟩,
           fun ⟨hu, h⟩ => ⟨hu, fun j _ e => e.symm ▸ h⟩⟩ rfl rfl),
        fun b => (hBt b).trans (if_congr
          ⟨fun p => ⟨p.1, fun a ha => (g a ha).elim fun j e => e ▸ p.2 j j.isLt⟩,
           fun ⟨hb, h⟩ => ⟨hb, fun j _ => if ha : (f j).val ∈ A then h _ ha else by
             simp [DynamicMatching.roundMatchOpt_eq_none_of_not_mem _ A B ha]⟩⟩ rfl rfl),
        fun r => hrel r r.isLt, hdt⟩

/-! ### 3. Multi-round transition matching loop (`transRunRoundLoopProg`) -/

/-- Single matching/commit round for post-replacement subset `args.replace` into row `args.row`
of `relocTab`. -/
def transRunRoundStepProg : (MinimapBaseSubEnv × TransRowArgs) × ℕ → Memory.Prog ℕ
  | ((env, args), roundIdx) =>
    if env.mm.nLeaf = 0 then do
      let _ ← readBitsAtGenProg ⟨env.mm.streamBase, env.actOff, 1, env.mm.w⟩
      pure (roundIdx + 1)
    else do
      let _ ← transMatchLoopProg (((env, ⟨args.replace, roundIdx⟩), 0), env.mm.nLeaf)
      let _ ← transCommitLoopProg (((env, args), 0), env.mm.nLeaf)
      pure (roundIdx + 1)

/-- Safety precondition for `transRunRoundStepProg` at machine word width `w`. -/
@[expose] def TransRunRoundStepPre (w : ℕ) :
    (MinimapBaseSubEnv × TransRowArgs) × ℕ → Memory.State → Prop
  | ((env, args), roundIdx), s =>
    ∃ X, env.mm.w = w ∧ env.Valid X s.frontier ∧ args.replace.subIdx < env.chooseUn ∧
      args.replace.xNew < env.mm.uLeaf ∧ args.row < env.chooseUn * env.mm.nLeaf * env.mm.uLeaf ∧
      roundIdx < env.mm.uLeaf

private theorem realizes_transRunRoundStep :
    Realizes .exact transRunRoundStepProg WordEncoding.encode WordEncoding.encode
      TransRunRoundStepPre (fun _ _ => 0) := by
  realize [realizes_readBitsAtGen, realizes_transMatchLoop, realizes_transCommitLoop]
  all_goals
    clear hwords
    rcases d with ⟨⟨env, ⟨⟨subIdx, rOld, xNew⟩, row⟩⟩, roundIdx⟩
    obtain ⟨X, rfl, hv, hsub, hx, hrow, hrnd⟩ := h
    obtain ⟨_, _, hul_w, hnl_w, _, hcu_w, _, _, _, _, _, _, _, hnp, _, _⟩ := hv.roundFacts
    dsimp only [MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep] at *
    first
      | exact iterationSafe_of_invariant (fun k a t => a = k ∧ env.Valid X t.frontier) ⟨rfl, hv⟩
          fun k hk _ _ ⟨rfl, hvt⟩ => ⟨⟨X, rfl, hvt, hsub, hx, hrnd, hk⟩,
            clientResult_transMatchStep _ _ _, frontier_transMatchStep.symm ▸ hvt⟩
      | exact iterationSafe_of_invariant (fun k a t => a = k ∧ env.Valid X t.frontier)
          ⟨rfl, (iterate_invariant_of transMatchStepProg _ (fun _ _ t => t.frontier = s.frontier)
            (fun _ _ _ ht => frontier_transMatchStep.trans ht) rfl).symm ▸ hv⟩
          fun k hk _ _ ⟨rfl, hvt⟩ => ⟨⟨X, rfl, hvt, hsub, hx, hrow, hk⟩,
            by simp [transCommitStepProg, client_simps],
            frontier_transCommitStep.symm ▸ hvt⟩
      | wram_omega

/-- Bounded multi-round matching/commit loop staging `slotBits`-wide target slot indices in the
low `slotBits` bits of the first `nLeaf` entries of `relocTab[row]` across `fuel` scheme rounds. -/
@[expose] def transRunRoundLoopProg :
    ((MinimapBaseSubEnv × TransRowArgs) × ℕ) × ℕ → Memory.Prog ℕ
  | ((d, r₀), fuel) => iterate transRunRoundStepProg d fuel r₀

/-- `transRunRoundStepProg` executes at least one memory step. -/
theorem memoryCost_transRunRoundStep_pos (d : MinimapBaseSubEnv × TransRowArgs)
    (r : ℕ) (s : Memory.State) : 1 ≤ memoryCost (transRunRoundStepProg (d, r)) s := by
  rcases d with ⟨env, ⟨replace, _⟩⟩
  have := memoryCost_transMatchStep_pos (env, ⟨replace, r⟩) 0 s
  cases h0 : env.mm.nLeaf <;>
    prog_cost [transRunRoundStepProg, transMatchLoopProg, h0, iterate, memoryCost_readBitsAtGenProg]

/-- Uniform `Realizes .exact` certificate for `transRunRoundLoopProg`. -/
theorem realizes_transRunRoundLoop :
    Realizes .exact transRunRoundLoopProg WordEncoding.encode WordEncoding.encode
      (fun w ((d, r₀), fuel) s =>
        iterationSafe transRunRoundStepProg TransRunRoundStepPre w d fuel r₀ s)
      (fun _ _ => 0) :=
  Realizes.iterate₀ WordEncoding.encode WordEncoding.encode realizes_transRunRoundStep
    fun _ _ => memoryCost_transRunRoundStep_pos _ _ _

/-- `transRunRoundStepProg` preserves the memory frontier. -/
theorem frontier_transRunRoundStep {d a t} :
    ((Memory.spec 0).clientState t (transRunRoundStepProg (d, a))).frontier = t.frontier := by
  rcases d with ⟨env, args⟩
  simp only [transRunRoundStepProg, transMatchLoopProg, transCommitLoopProg,
    client_simps, clientState_readBitsAtGenProg]
  split_ifs
  · rfl
  · exact (iterate_invariant_of transCommitStepProg _ (fun _ _ u => u.frontier = _)
      (fun _ _ _ hu => frontier_transCommitStep.trans hu) rfl).trans
      (iterate_invariant_of transMatchStepProg _ (fun _ _ u => u.frontier = _)
        (fun _ _ _ hu => frontier_transMatchStep.trans hu) rfl)

/-- `transRunRoundStepProg` always returns `k + 1`. -/
theorem clientResult_transRunRoundStep (d : MinimapBaseSubEnv × TransRowArgs)
    (k : ℕ) (t : Memory.State) :
    (Memory.spec 0).clientResult t (transRunRoundStepProg (d, k)) = k + 1 := by
  rcases d with ⟨env, args⟩
  dsimp only [transRunRoundStepProg]
  split_ifs <;>
    simp only [StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_pure]

private theorem transRunRoundStepProg_ft {X subIdx row roundIdx : ℕ} {env : MinimapBaseSubEnv}
    {scheme : DynamicMatching.Scheme env.mm.uLeaf env.mm.nLeaf}
    {rOld : Fin env.mm.nLeaf} {xNew : Fin env.mm.uLeaf} {s : Memory.State}
    (hv : env.Valid X s.frontier) (hwf : Memory.WellFormed env.mm.w s)
    (hsub : subIdx < env.chooseUn) (hrnd : roundIdx < env.mm.uLeaf)
    (hrow : row < env.chooseUn * env.mm.nLeaf * env.mm.uLeaf)
    (helem : ElemTabRep env.scan.elem s.mem)
    (hsch : ∀ (i : Fin env.mm.uLeaf), IsPermSlice env.mm.streamBase
      (env.schemeOff + i.val * ((env.mm.uLeaf + env.mm.nLeaf) * (env.idBits + 1)))
      (env.idBits + 1) env.mm.w (env.mm.uLeaf + env.mm.nLeaf) (scheme i) s.mem)
    (hxNew : let S := ((Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm
        ⟨subIdx, hv.chooseUn_eq ▸ hsub⟩)
      xNew ∉ S.val.erase (S.val.orderEmbOfFin S.property rOld))
    (hA_sub : let S := ((Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm
        ⟨subIdx, hv.chooseUn_eq ▸ hsub⟩)
      (DynamicMatching.stateAt scheme (insert xNew
        (S.val.erase (S.val.orderEmbOfFin S.property rOld))) Finset.univ roundIdx).1 ⊆
      insert xNew (S.val.erase (S.val.orderEmbOfFin S.property rOld)))
    (hA : let S := ((Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm
        ⟨subIdx, hv.chooseUn_eq ▸ hsub⟩)
      ∀ u : Fin env.mm.uLeaf, readBitsAt env.mm.streamBase (env.actOff + u.val) 1 env.mm.w
        s.mem = if u ∈ (DynamicMatching.stateAt scheme (insert xNew
          (S.val.erase (S.val.orderEmbOfFin S.property rOld))) Finset.univ roundIdx).1
        then 1 else 0)
    (hB : let S := ((Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm
        ⟨subIdx, hv.chooseUn_eq ▸ hsub⟩)
      ∀ b : Fin env.mm.nLeaf, readBitsAt env.mm.streamBase
        (env.actOff + env.mm.uLeaf + b.val) 1 env.mm.w s.mem =
        if b ∈ (DynamicMatching.stateAt scheme (insert xNew
          (S.val.erase (S.val.orderEmbOfFin S.property rOld))) Finset.univ roundIdx).2
        then 1 else 0) :
    let si : Fin (env.mm.uLeaf.choose env.mm.nLeaf) := ⟨subIdx, hv.chooseUn_eq ▸ hsub⟩
    let S := (Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm si
    let S' := insert xNew (S.val.erase (S.val.orderEmbOfFin S.property rOld))
    let f := sPrimeElemEquiv S rOld hxNew
    let st := DynamicMatching.stateAt scheme S' Finset.univ roundIdx
    let st' := DynamicMatching.stateAt scheme S' Finset.univ (roundIdx + 1)
    Memory.FramedTriple env.mm.w s
      (transRunRoundStepProg ((env, ⟨⟨subIdx, rOld.val, xNew.val⟩, row⟩), roundIdx))
      ((4 * (env.mm.uLeaf + env.mm.nLeaf) + 16) * env.mm.nLeaf + 16 * env.mm.nLeaf)
      env.writeRegion fun res s' =>
      res = roundIdx + 1 ∧ Memory.WellFormed env.mm.w s' ∧ s'.frontier = s.frontier ∧
      st'.1 ⊆ S' ∧
      (∀ u : Fin env.mm.uLeaf, readBitsAt env.mm.streamBase (env.actOff + u.val) 1 env.mm.w
        s'.mem = if u ∈ st'.1 then 1 else 0) ∧
      (∀ b : Fin env.mm.nLeaf, readBitsAt env.mm.streamBase (env.actOff + env.mm.uLeaf + b.val) 1
        env.mm.w s'.mem = if b ∈ st'.2 then 1 else 0) ∧
      (∀ (r : Fin env.mm.nLeaf),
        readBitsAt env.mm.streamBase
          (env.rep.relocOff + (row * (2 * env.mm.nLeaf) + r.val) * (2 + 2 * env.rep.slotBits))
          env.rep.slotBits env.mm.w s'.mem =
          match DynamicMatching.roundMatchOpt (scheme ⟨roundIdx, hrnd⟩) st.1 st.2 (f r).val with
          | some b => b.val
          | none => readBitsAt env.mm.streamBase
            (env.rep.relocOff + (row * (2 * env.mm.nLeaf) + r.val) * (2 + 2 * env.rep.slotBits))
            env.rep.slotBits env.mm.w s.mem) ∧
      (∀ off width, (off + width ≤ env.actOff ∨ env.scan.actEndBit ≤ off) →
        (off + width ≤ env.bufOff ∨ env.bufEndBit ≤ off) →
        (off + width ≤ env.rep.relocOff + row * (2 * env.mm.nLeaf) * (2 + 2 * env.rep.slotBits) ∨
          env.rep.relocOff + row * (2 * env.mm.nLeaf) * (2 + 2 * env.rep.slotBits) +
            env.mm.nLeaf * (2 + 2 * env.rep.slotBits) ≤ off) →
        readBitsAt env.mm.streamBase off width env.mm.w s'.mem =
          readBitsAt env.mm.streamBase off width env.mm.w s.mem) := by
  intro si S S' f st st'
  obtain ⟨_, t1, _, _, hhm, _, hwf1, hfr1, hbuf1, hd1⟩ :=
    (transMatchLoopProg_ft hv hwf hsub hrnd helem hsch hxNew st.1 st.2 hA hB).2.exists_eq
  have had {o w} (h1 : env.actOff ≤ o) (h2 : o + w ≤ env.actOff + (env.mm.uLeaf + env.mm.nLeaf)) :=
    hv.act_buf_disjoint.imp h2.trans (·.trans h1)
  obtain ⟨_, t2, _, _, hcm, _, hwf2, hfr2, hA2, hB2, hrel2, hd2⟩ :=
    (transCommitLoopProg_ft (hfr1.symm ▸ hv) hwf1 hsub hrow
      (preserve_elem_of_disj hv helem fun o w _ _ => hd1 o w (by wram_omega [hv.elem_buf_disjoint]))
      hxNew hA_sub
      (fun u => (hd1 _ _ (had (Nat.le_add_right _ _) (by omega))).trans (hA u))
      (fun b => (hd1 _ _ (had (by omega) (by omega))).trans (hB b))
      hbuf1).2.exists_eq
  simp only [transRunRoundStepProg, ite_eq_right (Nat.ne_of_gt hv.nLeaf_pos)]
  framed_walk
  have hstep := DynamicMatching.stateAt_succ_of_lt scheme S' Finset.univ hrnd
  exact ⟨rfl, hwf2, hfr2.trans hfr1,
    fun a ha => hA_sub (mem_filter.mp
      (((congrArg Prod.fst hstep).trans (DynamicMatching.roundStep_fst _ _ _)) ▸ ha)).1,
    fun u => by simpa only [st', hstep] using hA2 u,
    fun b => by simpa only [st', hstep] using hB2 b,
    fun r => (hrel2 r).trans (match DynamicMatching.roundMatchOpt _ _ _ _ with
      | some _ => rfl
      | none =>
        let hb := reloc_entry_bd hv hrow (by omega : r.val < 2 * env.mm.nLeaf)
        hd1 _ _ (by wram_omega [hb.1, hb.2.1, hv.tables_buf_disjoint])),
    fun o w ha hb hr => (hd2 o w ha hr).trans (hd1 o w hb)⟩

private abbrev TransRunRoundInv (env : MinimapBaseSubEnv) (row : ℕ) (s₀ : Memory.State)
    (scheme : DynamicMatching.Scheme env.mm.uLeaf env.mm.nLeaf)
    (S' : { T : Finset (Fin env.mm.uLeaf) // T.card = env.mm.nLeaf })
    (f : Fin env.mm.nLeaf → ↥S'.val) (k r : ℕ) (t : Memory.State) : Prop :=
  r = k ∧ Memory.WellFormed env.mm.w t ∧ t.frontier = s₀.frontier ∧
  (DynamicMatching.stateAt scheme S'.val Finset.univ k).1 ⊆ S'.val ∧
  (∀ u : Fin env.mm.uLeaf, readBitsAt env.mm.streamBase (env.actOff + u.val) 1 env.mm.w t.mem =
    if u ∈ (DynamicMatching.stateAt scheme S'.val Finset.univ k).1 then 1 else 0) ∧
  (∀ b : Fin env.mm.nLeaf, readBitsAt env.mm.streamBase (env.actOff + env.mm.uLeaf + b.val) 1
      env.mm.w t.mem =
    if b ∈ (DynamicMatching.stateAt scheme S'.val Finset.univ k).2 then 1 else 0) ∧
  (∀ r : Fin env.mm.nLeaf, (f r).val ∉ (DynamicMatching.stateAt scheme S'.val Finset.univ k).1 →
    readBitsAt env.mm.streamBase (env.rep.relocOff + (row * (2 * env.mm.nLeaf) + r.val) *
      (2 + 2 * env.rep.slotBits)) env.rep.slotBits env.mm.w t.mem =
      (DynamicMatching.matching scheme S'.val S'.property.le (f r)).val) ∧
  (∀ off width, (off + width ≤ env.actOff ∨ env.scan.actEndBit ≤ off) →
    (off + width ≤ env.bufOff ∨ env.bufEndBit ≤ off) →
    (off + width ≤ env.rep.relocOff + row * (2 * env.mm.nLeaf) * (2 + 2 * env.rep.slotBits) ∨
      env.rep.relocOff + row * (2 * env.mm.nLeaf) * (2 + 2 * env.rep.slotBits) +
        env.mm.nLeaf * (2 + 2 * env.rep.slotBits) ≤ off) →
    readBitsAt env.mm.streamBase off width env.mm.w t.mem =
      readBitsAt env.mm.streamBase off width env.mm.w s₀.mem)

/-- `Memory.FramedTriple` specification for `transRunRoundLoopProg`, staging the full-scheme
`slotBits`-wide `DynamicMatching.matching` target slot indices of `S' = (S \ {xOld}) ∪ {xNew}` in
the low `slotBits` bits of the first `nLeaf` entries of `relocTab[row]` (before downstream
`emitRelocGenProg (rowRelocEnv env row)` overwrites row `row` with `(2 + 2 * slotBits)`-bit
relocation instructions) in cost `((4 * (uLeaf + nLeaf) + 16) * nLeaf + 16 * nLeaf) * uLeaf`
within `env.writeRegion`. -/
theorem transRunRoundLoopProg_ft {X subIdx row : ℕ} {env : MinimapBaseSubEnv}
    {scheme : DynamicMatching.Scheme env.mm.uLeaf env.mm.nLeaf}
    {rOld : Fin env.mm.nLeaf} {xNew : Fin env.mm.uLeaf} {s : Memory.State}
    (hv : env.Valid X s.frontier) (hwf : Memory.WellFormed env.mm.w s)
    (hsub : subIdx < env.chooseUn) (hrow : row < env.chooseUn * env.mm.nLeaf * env.mm.uLeaf)
    (helem : ElemTabRep env.scan.elem s.mem)
    (hsch : ∀ (i : Fin env.mm.uLeaf), IsPermSlice env.mm.streamBase
      (env.schemeOff + i.val * ((env.mm.uLeaf + env.mm.nLeaf) * (env.idBits + 1)))
      (env.idBits + 1) env.mm.w (env.mm.uLeaf + env.mm.nLeaf) (scheme i) s.mem)
    (hxNew : let S := ((Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm
        ⟨subIdx, hv.chooseUn_eq ▸ hsub⟩)
      xNew ∉ S.val.erase (S.val.orderEmbOfFin S.property rOld))
    (hA0 : let S := ((Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm
        ⟨subIdx, hv.chooseUn_eq ▸ hsub⟩)
      ∀ u : Fin env.mm.uLeaf, readBitsAt env.mm.streamBase (env.actOff + u.val) 1 env.mm.w
        s.mem = if u ∈ insert xNew (S.val.erase (S.val.orderEmbOfFin S.property rOld))
        then 1 else 0)
    (hB0 : ∀ b : Fin env.mm.nLeaf, readBitsAt env.mm.streamBase
      (env.actOff + env.mm.uLeaf + b.val) 1 env.mm.w s.mem = 1) :
    let si : Fin (env.mm.uLeaf.choose env.mm.nLeaf) := ⟨subIdx, hv.chooseUn_eq ▸ hsub⟩
    let S := (Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm si
    let hS' := sPrime_card_eq S.property rOld hxNew
    let S' := insert xNew (S.val.erase (S.val.orderEmbOfFin S.property rOld))
    let f := sPrimeElemEquiv S rOld hxNew
    let args : TransRowArgs := ⟨⟨subIdx, rOld.val, xNew.val⟩, row⟩
    iterationSafe transRunRoundStepProg TransRunRoundStepPre env.mm.w (env, args) env.mm.uLeaf 0 s ∧
    Memory.FramedTriple env.mm.w s (transRunRoundLoopProg (((env, args), 0), env.mm.uLeaf))
      (((4 * (env.mm.uLeaf + env.mm.nLeaf) + 16) * env.mm.nLeaf + 16 * env.mm.nLeaf) *
        env.mm.uLeaf) env.writeRegion fun _ s' =>
      Memory.WellFormed env.mm.w s' ∧ s'.frontier = s.frontier ∧
      (∀ r : Fin env.mm.nLeaf,
        readBitsAt env.mm.streamBase
          (env.rep.relocOff + (row * (2 * env.mm.nLeaf) + r.val) * (2 + 2 * env.rep.slotBits))
          env.rep.slotBits env.mm.w s'.mem =
          (DynamicMatching.matching scheme S' hS'.le (f r)).val) ∧
      (∀ off width, (off + width ≤ env.actOff ∨ env.scan.actEndBit ≤ off) →
        (off + width ≤ env.bufOff ∨ env.bufEndBit ≤ off) →
        (off + width ≤ env.rep.relocOff + row * (2 * env.mm.nLeaf) * (2 + 2 * env.rep.slotBits) ∨
          env.rep.relocOff + row * (2 * env.mm.nLeaf) * (2 + 2 * env.rep.slotBits) +
            env.mm.nLeaf * (2 + 2 * env.rep.slotBits) ≤ off) →
        readBitsAt env.mm.streamBase off width env.mm.w s'.mem =
          readBitsAt env.mm.streamBase off width env.mm.w s.mem) := by
  intro si S hS' S' f args
  refine Memory.FramedTriple.iterate (d := (env, args)) (n := env.mm.uLeaf) (a₀ := 0)
    (c := (4 * (env.mm.uLeaf + env.mm.nLeaf) + 16) * env.mm.nLeaf + 16 * env.mm.nLeaf)
    (TransRunRoundInv env row s scheme ⟨S', hS'⟩ f)
    ⟨rfl, hwf, rfl, by simp [DynamicMatching.stateAt_zero],
      fun u => (DynamicMatching.stateAt_zero scheme S' Finset.univ).symm ▸ hA0 u,
      by simp [DynamicMatching.stateAt_zero, hB0],
      fun r hr => absurd (f r).property (by simpa only [DynamicMatching.stateAt_zero] using hr),
      fun _ _ _ _ _ => rfl⟩
    (fun _ hk k t ⟨rfl, hwft, hfrt, hsubA, hAt, hBt, hrel, hdt⟩ _ => by
      refine ⟨⟨X, rfl, hfrt.symm ▸ hv, hsub, xNew.isLt, hrow, hk⟩,
        (transRunRoundStepProg_ft (hfrt.symm ▸ hv) hwft hsub hk hrow
          (elemTab_preserve_of_reloc hv hrow (by omega) helem hdt)
          (env.preserve_scheme_of_disj hsch fun o w _ _ => hdt o w
            (by wram_omega [hv.scheme_act_disjoint]) (by wram_omega [hv.scheme_buf_disjoint])
            (reloc_row_disj_tables hv hrow (by omega) (by wram_omega [hv.scheme_tables_disjoint])))
          hxNew hsubA hAt hBt).mono le_rfl
          fun _ t' ⟨hr', hwft', hfrt', hsub', hA', hB', hrel', hdt'⟩ =>
            ⟨hr', hwft', hfrt'.trans hfrt, hsub', hA', hB', fun r hrk => ?_, fun o w ha hb hrw =>
              (hdt' o w ha hb hrw).trans (hdt o w ha hb hrw)⟩⟩
      rw [hrel' r]
      cases hb : DynamicMatching.roundMatchOpt (scheme ⟨k, hk⟩) _ _ (f r).val with
      | none => exact hrel r fun hmem => hrk (
          ((congrArg Prod.fst (DynamicMatching.stateAt_succ_of_lt scheme S' Finset.univ hk)).trans
            (DynamicMatching.roundStep_fst _ _ _)).symm ▸
            mem_filter.mpr ⟨hmem, Option.isNone_iff_eq_none.mpr hb⟩)
      | some b => exact congrArg Fin.val (Option.some.inj
          ((DynamicMatching.matchOpt_eq_matchOptOn scheme S' ▸
          DynamicMatching.matchOptOn_eq_some_of_roundMatchOpt scheme S' univ hk hb).symm.trans
          (DynamicMatching.matching_apply scheme S' hS'.le (f r)))))
    fun _ t ⟨_, hwft, hfrt, _, _, _, hrel, hdt⟩ _ => ⟨hwft, hfrt, fun r => hrel r (by
      rw [DynamicMatching.stateAt_balls_eq_empty scheme (by simpa using hS'.le)
        (by simpa using Finset.card_le_univ S')]
      exact notMem_empty _), hdt⟩

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy

end
