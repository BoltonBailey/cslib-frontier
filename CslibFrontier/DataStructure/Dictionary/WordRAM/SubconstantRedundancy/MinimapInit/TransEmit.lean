/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.MinimapInit.TransRound
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Tactic.StrideOmega
import CslibFrontier.Tactic.ValidProg

/-!
# Shared `Minimap` Transition Target Building and Relocation Emission on the Word RAM

Intermediate Word-RAM realization step toward `#5349` ([LiLiangYuZhou2024];
[arXiv:2310.20536v1, §3.4, Lemma 3.7](https://arxiv.org/html/2310.20536v1#S3.SS4)), compiling and
verifying transition-row target construction and emission over `MinimapBaseSubEnv`: building the
per-slot relocation target map from a post-replacement matching (`relocTargetPure`), invoking
`emitRelocGenProg` on row `row` of `relocTab`, and packing `(newSub, newRankX, newSlotX, numOps)`
into `transSub[row]`, `transMeta[row]`, and `relocTab[row]` (`transEmitRowProg`), alongside the
single-row representation invariant `RowTransRep` and its congruence/emission theorems.

The outer transition-table loops over all replacement triples `(subIdx, rOld, xNew)`, top-level
`Minimap` table initialization, and the full dynamic dictionary tree remain open under `#5349`.
The `TransEmitArgs` wrapper, Word-RAM programs, `RowTransRep`, and proofs here are original
formalization infrastructure.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.TransEmitArgs`: 5-word
  register-encoded arguments `(subIdx, rOld, row, newSub, newRankX)` for transition-row emission.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.relocTargetPure`: pure
  per-destination relocation target map for one replacement transition.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.transEmitRowProg`: Word-RAM
  program compiling and emitting one row of `transSub`, `transMeta`, and `relocTab`.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.TransEmitRowPre`: safety
  precondition for `transEmitRowProg` at machine word width `w` (independent of
  `Memory.WellFormed`).
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RowTransRep`: single-row
  transition and relocation representation invariant for `(subIdx, rOld, xNew)`.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.relocTargetPure_eq_slot`,
  `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.relocTarget_props`: pointwise
  relocation target evaluation on surviving slots, upper bound, and movement-count bound via
  `DynamicMatching.relocDist_replace_le`.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.memoryCost_transEmitRow_pos`:
  step cost positivity for `transEmitRowProg`.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.realizes_transEmitRow`: uniform
  `Realizes .exact` certificate for `transEmitRowProg`.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.transEmitRowProg_ft`:
  `Memory.FramedTriple` specification for `transEmitRowProg` within `env.writeRegion`.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RowTransRep.congr`: congruence
  principle showing `RowTransRep` depends only on its row entries in `transSub`, `transMeta`, and
  `relocTab`.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.rowTransRep_of_emit`: derives
  `RowTransRep` from emitted `transSub`, `transMeta`, and `relocTab` bits.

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

/-! ### 1. Argument structure, layout bounds, and preservation helpers -/

/-- Word-RAM arguments for emitting one transition row `(subIdx, rOld, row, newSub, newRankX)`. -/
structure TransEmitArgs where
  /-- Source subset index `subIdx < chooseUn`. -/
  subIdx : ℕ
  /-- Evicted element rank `rOld < nLeaf` in the source subset. -/
  rOld : ℕ
  /-- Target row index `row < chooseUn * nLeaf * uLeaf` in `transSub`, `transMeta`, `relocTab`. -/
  row : ℕ
  /-- Packed `choose`-index `newSub < chooseUn` of replacement subset `S'`. -/
  newSub : ℕ
  /-- Zero-based rank `newRankX < nLeaf` of `xNew` inside `S'`. -/
  newRankX : ℕ
  deriving DecidableEq

/-- Faithful `5`-word encoding of `TransEmitArgs`. -/
word_enc_structure encTransEmitArgs : TransEmitArgs where
  subIdx : wordWords, rOld : wordWords, row : wordWords, newSub : wordWords,
  newRankX : wordWords

instance : WordEncoding TransEmitArgs := ⟨5, encTransEmitArgs⟩

private theorem buf_preserve_elem {X : ℕ} {env : MinimapBaseSubEnv} {s t : Memory.State}
    (hv : env.Valid X s.frontier) (helem : ElemTabRep env.scan.elem s.mem)
    (hd : ∀ off width, (off + width ≤ env.bufOff ∨ env.bufEndBit ≤ off) →
      readBitsAt env.mm.streamBase off width env.mm.w t.mem =
        readBitsAt env.mm.streamBase off width env.mm.w s.mem) :
    ElemTabRep env.scan.elem t.mem :=
  preserve_elem_of_disj hv helem fun _ _ _ _ => hd _ _ (by wram_omega [hv.elem_buf_disjoint])

private theorem buf_preserve_tables {X : ℕ} {env : MinimapBaseSubEnv}
    {scheme : DynamicMatching.Scheme env.mm.uLeaf env.mm.nLeaf} {s t : Memory.State}
    (hv : env.Valid X s.frontier) (htab : MinimapTablesRep env.mm X scheme s.mem)
    (hd : ∀ off width, (off + width ≤ env.bufOff ∨ env.bufEndBit ≤ off) →
      readBitsAt env.mm.streamBase off width env.mm.w t.mem =
        readBitsAt env.mm.streamBase off width env.mm.w s.mem) :
    MinimapTablesRep env.mm X scheme t.mem :=
  htab.congr fun o w h1 h2 => hd o w (hv.tables_buf_disjoint.imp
    (fun h => h2.trans ((by wram_omega : mmLookupEndOff _ ≤ mmTablesEndOff _ _).trans h))
    (·.trans h1))

private theorem buf_preserve_reloc {X subIdx rOld xNew row : ℕ} {env : MinimapBaseSubEnv}
    {scheme : DynamicMatching.Scheme env.mm.uLeaf env.mm.nLeaf} {s t : Memory.State}
    (hv : env.Valid X s.frontier) (hsub : subIdx < env.chooseUn)
    (hro : rOld < env.mm.nLeaf) (hx : xNew < env.mm.uLeaf)
    (hrow : row < env.chooseUn * env.mm.nLeaf * env.mm.uLeaf)
    (hxNew :
      let S := (Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm
        ⟨subIdx, hv.chooseUn_eq ▸ hsub⟩
      ⟨xNew, hx⟩ ∉ S.val.erase (S.val.orderEmbOfFin S.property ⟨rOld, hro⟩))
    (hrel : ∀ r : Fin env.mm.nLeaf,
      let S := (Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm
        ⟨subIdx, hv.chooseUn_eq ▸ hsub⟩
      let S' := insert ⟨xNew, hx⟩ (S.val.erase (S.val.orderEmbOfFin S.property ⟨rOld, hro⟩))
      readBitsAt env.mm.streamBase (env.rep.relocOff + (row * (2 * env.mm.nLeaf) + r.val) *
        (2 + 2 * env.rep.slotBits)) env.rep.slotBits env.mm.w s.mem =
        (DynamicMatching.matching scheme S'
          (sPrime_card_eq S.property ⟨rOld, hro⟩ hxNew).le
          (sPrimeElemEquiv S ⟨rOld, hro⟩ hxNew r)).val)
    (hd : ∀ off width, (off + width ≤ env.bufOff ∨ env.bufEndBit ≤ off) →
      readBitsAt env.mm.streamBase off width env.mm.w t.mem =
        readBitsAt env.mm.streamBase off width env.mm.w s.mem) :
    ∀ r : Fin env.mm.nLeaf,
      let S := (Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm
        ⟨subIdx, hv.chooseUn_eq ▸ hsub⟩
      let S' := insert ⟨xNew, hx⟩ (S.val.erase (S.val.orderEmbOfFin S.property ⟨rOld, hro⟩))
      readBitsAt env.mm.streamBase (env.rep.relocOff + (row * (2 * env.mm.nLeaf) + r.val) *
        (2 + 2 * env.rep.slotBits)) env.rep.slotBits env.mm.w t.mem =
        (DynamicMatching.matching scheme S'
          (sPrime_card_eq S.property ⟨rOld, hro⟩ hxNew).le
          (sPrimeElemEquiv S ⟨rOld, hro⟩ hxNew r)).val := fun r =>
  let h := reloc_entry_bd hv hrow (by omega : r.val < 2 * env.mm.nLeaf)
  (hd _ _ (hv.tables_buf_disjoint.imp (fun h1 => by omega) (·.trans h.1))).trans (hrel r)

private theorem metaVal_lt_pow {n sb rk sl ops : ℕ}
    (hrk : rk < 2 * n + 1) (hsl : sl < 2 * n + 1) (hops : ops ≤ 2 * n)
    (hm : 2 * n + 1 < 2 ^ sb) :
    rk + (2 * n + 1) * (sl + (2 * n + 1) * ops) < 2 ^ (3 * sb) := by
  have h1 : sl + (2 * n + 1) * ops < (2 * n + 1) * (2 * n + 1) := by stride_omega
  have h2 : rk + (2 * n + 1) * (sl + (2 * n + 1) * ops) < (2 * n + 1) ^ 3 := by
    rw [pow_succ', pow_two]
    stride_omega
  exact h2.trans (Nat.mul_comm sb 3 ▸ (Nat.pow_mul 2 sb 3).symm ▸
    Nat.pow_lt_pow_left hm (by decide : 3 ≠ 0))

private theorem transSub_pos_lt_writeEnd {env : MinimapBaseSubEnv} {X fr row : ℕ}
    (hv : env.Valid X fr) (hrow : row < env.chooseUn * env.mm.nLeaf * env.mm.uLeaf) :
    env.rep.transSubOff + row * env.rep.subBits < env.writeEndBit :=
  (Nat.lt_add_of_pos_right hv.toInitValid.subBits_pos).trans_le
    ((transSub_entry_lt hv hrow).trans (by wram_omega [base_tablesEnd_le_writeEnd env]))

private theorem transMeta_pos_lt_writeEnd {env : MinimapBaseSubEnv} {X fr row : ℕ}
    (hv : env.Valid X fr) (hrow : row < env.chooseUn * env.mm.nLeaf * env.mm.uLeaf) :
    env.rep.transMetaOff + row * (3 * env.rep.slotBits) < env.writeEndBit :=
  (Nat.lt_add_of_pos_right (Nat.mul_pos (by decide : 0 < 3) (Nat.lt_of_lt_of_le two_pos
    (hv.toReplaceValid.two_le_slotBits hv.nLeaf_pos)))).trans_le
    ((transMeta_entry_lt hv hrow).trans (by wram_omega [base_tablesEnd_le_writeEnd env]))

/-! ### 2. Relocation target buffer construction (`buildTargetLoopProg`) -/

private def buildTargetStepProg : (MinimapBaseSubEnv × TransEmitArgs) × ℕ → Memory.Prog ℕ
  | ((env, args), r) => do
    -- Read `elemTab` unconditionally before `r = args.rOld` so both branches satisfy
    -- `memoryCost ≥ 1` for `Realizes.iterate₀`.
    let a ← readBitsAtGenProg ⟨env.mm.streamBase,
      env.elemOff + (args.subIdx * env.mm.nLeaf + r) * env.idBits, env.idBits, env.mm.w⟩
    if r = args.rOld then pure (r + 1)
    else do
      let oldEntry ← readBitsAtGenProg ⟨env.mm.streamBase,
        env.mm.subTabOff + (args.subIdx * env.mm.uLeaf + a) * env.mm.subEntryBits,
        env.mm.subEntryBits, env.mm.w⟩
      let newSlot ← readBitsAtGenProg ⟨env.mm.streamBase,
        env.rep.relocOff + (args.row * (2 * env.mm.nLeaf) + r) * (2 + 2 * env.rep.slotBits),
        env.rep.slotBits, env.mm.w⟩
      let oldSlot := (oldEntry - 1) / env.mm.nLeaf
      if newSlot ≠ oldSlot then do
        writeBitsAtGenProg (⟨env.mm.streamBase,
          env.bufOff + newSlot * env.rep.slotBits, env.rep.slotBits, env.mm.w⟩, 1 + oldSlot)
        pure (r + 1)
      else pure (r + 1)

private def BuildTargetStepPre (w : ℕ) :
    (MinimapBaseSubEnv × TransEmitArgs) × ℕ → Memory.State → Prop
  | ((env, args), r), s =>
    ∃ (X : ℕ) (hv : env.Valid X s.frontier) (_ : env.mm.w = w) (hsub : args.subIdx < env.chooseUn),
      args.rOld < env.mm.nLeaf ∧ args.row < env.chooseUn * env.mm.nLeaf * env.mm.uLeaf ∧
      r < env.mm.nLeaf ∧ ElemTabRep env.scan.elem s.mem ∧
      (∀ (a : Fin env.mm.uLeaf),
        let S := (Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm
          ⟨args.subIdx, hv.chooseUn_eq ▸ hsub⟩
        a ∈ S.val →
        1 ≤ readBitsAt env.mm.streamBase (env.mm.subTabOff + (args.subIdx * env.mm.uLeaf + a.val) *
          env.mm.subEntryBits) env.mm.subEntryBits env.mm.w s.mem ∧
        readBitsAt env.mm.streamBase (env.mm.subTabOff + (args.subIdx * env.mm.uLeaf + a.val) *
          env.mm.subEntryBits) env.mm.subEntryBits env.mm.w s.mem ≤ env.mm.nLeaf * env.mm.nLeaf) ∧
      readBitsAt env.mm.streamBase (env.rep.relocOff + (args.row * (2 * env.mm.nLeaf) + r) *
        (2 + 2 * env.rep.slotBits)) env.rep.slotBits env.mm.w s.mem < env.mm.nLeaf

private theorem realizes_buildTargetStep :
    Realizes .exact buildTargetStepProg WordEncoding.encode WordEncoding.encode
      BuildTargetStepPre (fun _ _ => 0) := by
  realize [realizes_readBitsAtGen, realizes_writeBitsAtGen]
  all_goals
    clear hwords
    rcases d with ⟨⟨env, args⟩, r⟩
    obtain ⟨X, hv, rfl, hsub, hro, hrow, hr, helem, hsub_bd, hrel_bd⟩ := h
    let si : Fin (env.mm.uLeaf.choose env.mm.nLeaf) := ⟨args.subIdx, hv.chooseUn_eq ▸ hsub⟩
    let S := (Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm si
    let ak := S.val.orderEmbOfFin S.property ⟨r, hr⟩
    have := hsub_bd ak (S.val.orderEmbOfFin_mem S.property ⟨r, hr⟩)
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hv.roundFacts
    have := hv.subEntryBits_le_w
    have := hv.three_slotBits_le_w
    have := env.writeEndBit_le_endBit
    have := hv.elem_entry_lt hsub hr
    have := hv.subTab_entry_lt hsub ak.isLt
    have := (reloc_entry_bd hv hrow (by omega : r < 2 * env.mm.nLeaf)).2.2
    have := hv.buf_entry_lt hrel_bd
    have := Nat.le_mul_of_pos_right (args.subIdx * env.mm.nLeaf + r) hv.idBits_pos
    have := Nat.le_mul_of_pos_right (args.subIdx * env.mm.uLeaf + ak.val)
      hv.toScanValid.subEntryBits_pos
    simp only [clientState_readBitsAtGenProg, clientResult_readBitsAtGenProg] at *
    try rw [helem si ⟨r, hr⟩] at *
    dsimp only [si, S, ak, BitAccessPre, Fits, MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep] at *
    first
      | exact ⟨env.endBit, rfl, hv.w_pos, by omega, by omega, hv.baseFrontier_le⟩
      | stride_omega

private def buildTargetLoopProg : ((MinimapBaseSubEnv × TransEmitArgs) × ℕ) × ℕ → Memory.Prog ℕ
  | ((d, r₀), fuel) => iterate buildTargetStepProg d fuel r₀

private theorem realizes_buildTargetLoop :
    Realizes .exact buildTargetLoopProg WordEncoding.encode WordEncoding.encode
      (fun w ((d, r₀), fuel) s =>
        iterationSafe buildTargetStepProg BuildTargetStepPre w d fuel r₀ s)
      (fun _ _ => 0) :=
  Realizes.iterate₀ WordEncoding.encode WordEncoding.encode realizes_buildTargetStep fun _ _ => by
    prog_cost [buildTargetStepProg, memoryCost_readBitsAtGenProg, memoryCost_writeBitsAtGenProg]

private noncomputable def matchingEquiv {U' n' : ℕ} (scheme : DynamicMatching.Scheme U' n')
    (A : Finset (Fin U')) (hA : A.card = n') : A ≃ Fin n' :=
  Equiv.ofBijective (DynamicMatching.matching scheme A hA.le)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨(DynamicMatching.matching scheme A hA.le).injective, by simp [hA]⟩)

open Classical in
/-- Pure per-destination relocation target map for replacing position `rOld` of `S` with `xNew`
under `scheme`. Active destination slots needing movement receive `1 + oldSlot` and others receive
`0`. -/
noncomputable def relocTargetPure {U' n' : ℕ}
    (scheme : DynamicMatching.Scheme U' n') (S : { T : Finset (Fin U') // T.card = n' })
    (rOld : Fin n') {xNew : Fin U'}
    (hxNew : xNew ∉ S.val.erase (S.val.orderEmbOfFin S.property rOld)) (b' : ℕ) : ℕ :=
  if hb' : b' < n' then
    let S' := insert xNew (S.val.erase (S.val.orderEmbOfFin S.property rOld))
    let hS' := sPrime_card_eq S.property rOld hxNew
    let a := (matchingEquiv scheme S' hS').symm ⟨b', hb'⟩
    if ha : a.val ∈ S.val.erase (S.val.orderEmbOfFin S.property rOld) then
      let b := (DynamicMatching.matching scheme S.val S.property.le
        ⟨a.val, mem_of_mem_erase ha⟩).val
      if b' = b then 0 else 1 + b
    else 0
  else 0

/-- Pointwise specification of `relocTargetPure` on any surviving element `a` after replacing
position `rOld` of `S` with `xNew`. -/
theorem relocTargetPure_eq_slot {U' n' : ℕ} (scheme : DynamicMatching.Scheme U' n')
    (S : { T : Finset (Fin U') // T.card = n' }) (rOld : Fin n') {xNew : Fin U'}
    (hxNew : xNew ∉ S.val.erase (S.val.orderEmbOfFin S.property rOld))
    {a : Fin U'} (ha_er : a ∈ S.val.erase (S.val.orderEmbOfFin S.property rOld)) :
    let hS' := sPrime_card_eq S.property rOld hxNew
    let S' := insert xNew (S.val.erase (S.val.orderEmbOfFin S.property rOld))
    let b' := (DynamicMatching.matching scheme S' hS'.le ⟨a, mem_insert_of_mem ha_er⟩).val
    let b := (DynamicMatching.matching scheme S.val S.property.le ⟨a, mem_of_mem_erase ha_er⟩).val
    relocTargetPure scheme S rOld hxNew b' = if b' = b then 0 else 1 + b := by
  intro hS' S' b' b
  have ha_eq : ((matchingEquiv scheme S' hS').symm ⟨b', Fin.isLt _⟩ : Fin U') = a :=
    congrArg Subtype.val ((matchingEquiv scheme S' hS').symm_apply_eq.mpr rfl)
  dsimp only [relocTargetPure]
  rw [dite_eq_left (Fin.isLt _), dite_eq_left_of_eq_true (eq_true (ha_eq.symm ▸ ha_er)),
    show (⟨_, mem_of_mem_erase (ha_eq.symm ▸ ha_er)⟩ : ↥S.val) = ⟨a, mem_of_mem_erase ha_er⟩
      from Subtype.ext ha_eq]

private theorem subTab_slot_val {X subIdx : ℕ} {env : MinimapBaseSubEnv}
    {scheme : DynamicMatching.Scheme env.mm.uLeaf env.mm.nLeaf} {s : Memory.State}
    (hv : env.Valid X s.frontier) (htab : MinimapTablesRep env.mm X scheme s.mem)
    (hsub : subIdx < env.chooseUn) (a : Fin env.mm.uLeaf)
    (ha : a ∈ ((Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm
      ⟨subIdx, hv.chooseUn_eq ▸ hsub⟩).val) :
    let si : Fin (env.mm.uLeaf.choose env.mm.nLeaf) := ⟨subIdx, hv.chooseUn_eq ▸ hsub⟩
    let S := (Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm si
    let rk := ((S.val.orderIsoOfFin S.property).symm ⟨a, ha⟩).val
    let b := (DynamicMatching.matching scheme S.val S.property.le ⟨a, ha⟩).val
    readBitsAt env.mm.streamBase (env.mm.subTabOff + (subIdx * env.mm.uLeaf + a.val) *
      env.mm.subEntryBits) env.mm.subEntryBits env.mm.w s.mem = 1 + rk + env.mm.nLeaf * b ∧
      rk < env.mm.nLeaf ∧ b < env.mm.nLeaf :=
  ⟨by simpa only [dite_eq_left ha] using htab.subTab_eq ⟨subIdx, hv.chooseUn_eq ▸ hsub⟩ a,
    Fin.isLt _, Fin.isLt _⟩

private theorem buildTargetStepProg_ft {X r : ℕ} {env : MinimapBaseSubEnv} {args : TransEmitArgs}
    {scheme : DynamicMatching.Scheme env.mm.uLeaf env.mm.nLeaf}
    {rOld : Fin env.mm.nLeaf} {xNew : Fin env.mm.uLeaf} {s : Memory.State}
    (hv : env.Valid X s.frontier) (hwf : Memory.WellFormed env.mm.w s)
    (hsub : args.subIdx < env.chooseUn) (hro_eq : args.rOld = rOld.val)
    (hrow : args.row < env.chooseUn * env.mm.nLeaf * env.mm.uLeaf) (hr : r < env.mm.nLeaf)
    (helem : ElemTabRep env.scan.elem s.mem) (htab : MinimapTablesRep env.mm X scheme s.mem)
    (hxNew :
      let S := (Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm
        ⟨args.subIdx, hv.chooseUn_eq ▸ hsub⟩
      xNew ∉ S.val.erase (S.val.orderEmbOfFin S.property rOld))
    (hrel :
      let S := (Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm
        ⟨args.subIdx, hv.chooseUn_eq ▸ hsub⟩
      let S' := insert xNew (S.val.erase (S.val.orderEmbOfFin S.property rOld))
      let hS' := sPrime_card_eq S.property rOld hxNew
      readBitsAt env.mm.streamBase (env.rep.relocOff + (args.row * (2 * env.mm.nLeaf) + r) *
        (2 + 2 * env.rep.slotBits)) env.rep.slotBits env.mm.w s.mem =
        (DynamicMatching.matching scheme S' hS'.le (sPrimeElemEquiv S rOld hxNew ⟨r, hr⟩)).val) :
    let si : Fin (env.mm.uLeaf.choose env.mm.nLeaf) := ⟨args.subIdx, hv.chooseUn_eq ▸ hsub⟩
    let S := (Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm si
    let S' := insert xNew (S.val.erase (S.val.orderEmbOfFin S.property rOld))
    let hS' := sPrime_card_eq S.property rOld hxNew
    let bNew := (DynamicMatching.matching scheme S' hS'.le
      (sPrimeElemEquiv S rOld hxNew ⟨r, hr⟩)).val
    let bOld := (DynamicMatching.matching scheme S.val S.property.le
      ⟨S.val.orderEmbOfFin S.property ⟨r, hr⟩, S.val.orderEmbOfFin_mem S.property ⟨r, hr⟩⟩).val
    Memory.FramedTriple env.mm.w s (buildTargetStepProg ((env, args), r))
      10 env.writeRegion fun res s' =>
      res = r + 1 ∧ Memory.WellFormed env.mm.w s' ∧ s'.frontier = s.frontier ∧
      (∀ dst < env.mm.nLeaf, readBitsAt env.mm.streamBase (env.bufOff + dst * env.rep.slotBits)
        env.rep.slotBits env.mm.w s'.mem =
        if r ≠ rOld.val ∧ bNew ≠ bOld ∧ dst = bNew then 1 + bOld
        else readBitsAt env.mm.streamBase (env.bufOff + dst * env.rep.slotBits)
          env.rep.slotBits env.mm.w s.mem) ∧
      (∀ off width, (off + width ≤ env.bufOff ∨ env.bufEndBit ≤ off) →
        readBitsAt env.mm.streamBase off width env.mm.w s'.mem =
          readBitsAt env.mm.streamBase off width env.mm.w s.mem) := by
  intro si S S' hS' bNew bOld
  let ak := S.val.orderEmbOfFin S.property ⟨r, hr⟩
  have hr_el := readBitsAt_base_ft_val hv (hv.elem_entry_lt hsub hr) (helem si ⟨r, hr⟩)
  unfold buildTargetStepProg
  by_cases hro : r = rOld.val
  · framed_triple [hr_el, ite_eq_left (hro_eq ▸ hro)]
    exact ⟨rfl, hwf, rfl, fun dst _ => by simp [hro], fun _ _ _ => rfl⟩
  · simp only [ite_eq_right (show r ≠ args.rOld from hro_eq ▸ hro)]
    have hdiv : (1 + r + env.mm.nLeaf * bOld - 1) / env.mm.nLeaf = bOld := by stride_omega
    have hr_sub := readBitsAt_base_ft_val (val := 1 + r + env.mm.nLeaf * bOld) hv
      ((hv.subTab_entry_lt hsub ak.isLt).trans_le env.writeEndBit_le_endBit)
      ((congrArg (fun x => _ = 1 + x + env.mm.nLeaf * bOld) (congrArg Fin.val
        ((S.val.orderIsoOfFin S.property).symm_apply_apply ⟨r, hr⟩))).mp
        (subTab_slot_val hv htab hsub ak (S.val.orderEmbOfFin_mem S.property ⟨r, hr⟩)).1)
    have hr_new := readBitsAt_base_ft_val (val := bNew) hv
      (reloc_entry_bd hv hrow (by omega : r < 2 * env.mm.nLeaf)).2.2 hrel
    by_cases hne : bNew ≠ bOld
    · obtain ⟨hwf_ws, hwr_ws, hdp_ws, _⟩ := writeBitsAt_base_step hwf hv hv.slotBits_le_w
        (hv.buf_entry_lt (Fin.isLt _))
        (pos := env.bufOff + bNew * env.rep.slotBits) (val := 1 + bOld)
      framed_triple [hdiv, ite_eq_left hne]
      exact ⟨rfl, hwf_ws, rfl, fun dst _ => by
          split_ifs with hcond
          · exact hcond.2.2 ▸ hwr_ws (((Nat.add_lt_add_left (Fin.isLt _) 1).trans_le
              (Nat.add_comm 1 (2 * env.mm.nLeaf) ▸
                Nat.add_le_add_left (Nat.le_mul_of_pos_left _ two_pos) 1)).trans
              hv.two_nLeaf_lt_slotBits)
          · exact hdp_ws _ _ ((Nat.lt_or_gt_of_ne fun e => hcond ⟨hro, hne, e⟩).imp
              (fun _ => by stride_omega) (fun _ => by stride_omega)),
        fun _ _ h => hdp_ws _ _ (h.imp (le_trans · (Nat.le_add_right _ _))
          (le_trans ((Nat.add_assoc _ _ _).symm ▸
            Nat.add_le_add_left (StrideOmega.mul_add_le_of_lt (Fin.isLt _)) _) ·))⟩
    · framed_triple [hdiv, ite_eq_right hne]
      exact ⟨rfl, hwf, rfl, fun _ _ => by simp [hne], fun _ _ _ => rfl⟩

private theorem relocTarget_buf_step {uLeaf nLeaf : ℕ}
    (scheme : DynamicMatching.Scheme uLeaf nLeaf)
    (S : {A : Finset (Fin uLeaf) // A.card = nLeaf})
    (rOld : Fin nLeaf) {xNew : Fin uLeaf}
    (hxNew : xNew ∉ S.val.erase (S.val.orderEmbOfFin S.property rOld))
    {k : ℕ} (hk : k < nLeaf) {dst : ℕ} (hdst : dst < nLeaf) :
    let S' := insert xNew (S.val.erase (S.val.orderEmbOfFin S.property rOld))
    let hS' := sPrime_card_eq S.property rOld hxNew
    let bNew := (DynamicMatching.matching scheme S' hS'.le
      (sPrimeElemEquiv S rOld hxNew ⟨k, hk⟩)).val
    let bOld := (DynamicMatching.matching scheme S.val S.property.le
      ⟨S.val.orderEmbOfFin S.property ⟨k, hk⟩,
        S.val.orderEmbOfFin_mem S.property ⟨k, hk⟩⟩).val
    let r_idx := (sPrimeElemEquiv S rOld hxNew).symm
      ((matchingEquiv scheme S' hS').symm ⟨dst, hdst⟩)
    let prev := if r_idx.val < k then relocTargetPure scheme S rOld hxNew dst else 0
    (if k ≠ rOld.val ∧ bNew ≠ bOld ∧ dst = bNew then 1 + bOld else prev) =
      if r_idx.val < k + 1 then relocTargetPure scheme S rOld hxNew dst else 0 := by
  intro S' hS' bNew bOld r_idx prev
  have hr_eq : r_idx = ⟨k, hk⟩ ↔ dst = bNew :=
    (Equiv.symm_apply_eq _).trans ((Equiv.symm_apply_eq _).trans Fin.ext_iff)
  by_cases hdeq : dst = bNew
  · simp only [prev, hr_eq.mpr hdeq, lt_self_iff_false, Nat.lt_succ_self, ↓reduceIte]
    by_cases hro : k = rOld.val
    · rw [ite_eq_right (fun h => h.1 hro), relocTargetPure, dite_eq_left hdst,
        dite_eq_right_of_eq_false (eq_false fun hm => hxNew (by
          rw [congrArg Subtype.val ((Equiv.symm_apply_eq _).mp (hr_eq.mpr hdeq))] at hm
          simpa [sPrimeElemEquiv_apply_val, hro] using hm))]
    · have hk_er := mem_erase.mpr
        ⟨fun h => hro (congrArg Fin.val ((S.val.orderEmbOfFin S.property).injective h)),
         S.val.orderEmbOfFin_mem S.property ⟨k, hk⟩⟩
      have hdx : bNew =
          (DynamicMatching.matching scheme S' hS'.le ⟨_, mem_insert_of_mem hk_er⟩).val :=
        congrArg Fin.val (congrArg _
          (Subtype.ext (by simp [sPrimeElemEquiv_apply_val, Fin.ext_iff, hro])))
      rw [hdeq, hdx, show _ = _ from relocTargetPure_eq_slot scheme S rOld hxNew hk_er, ← hdx]
      split_ifs <;> simp_all [bOld]
  · simp only [prev, hdeq, and_false, ↓reduceIte, Nat.lt_succ_iff_lt_or_eq,
      show r_idx.val ≠ k from fun h => hdeq (hr_eq.mp (Fin.ext h)), or_false]

private theorem buildTargetLoopProg_ft {X : ℕ} {env : MinimapBaseSubEnv} {args : TransEmitArgs}
    {scheme : DynamicMatching.Scheme env.mm.uLeaf env.mm.nLeaf}
    {rOld : Fin env.mm.nLeaf} {xNew : Fin env.mm.uLeaf} {s : Memory.State}
    (hv : env.Valid X s.frontier) (hwf : Memory.WellFormed env.mm.w s)
    (hsub : args.subIdx < env.chooseUn) (hro_eq : args.rOld = rOld.val)
    (hrow : args.row < env.chooseUn * env.mm.nLeaf * env.mm.uLeaf)
    (helem : ElemTabRep env.scan.elem s.mem) (htab : MinimapTablesRep env.mm X scheme s.mem)
    (hxNew :
      let S := (Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm
        ⟨args.subIdx, hv.chooseUn_eq ▸ hsub⟩
      xNew ∉ S.val.erase (S.val.orderEmbOfFin S.property rOld))
    (hbuf0 : ∀ dst < env.mm.nLeaf,
      readBitsAt env.mm.streamBase (env.bufOff + dst * env.rep.slotBits) env.rep.slotBits env.mm.w
        s.mem = 0)
    (hrel₀ : ∀ r : Fin env.mm.nLeaf,
      let S := (Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm
        ⟨args.subIdx, hv.chooseUn_eq ▸ hsub⟩
      let S' := insert xNew (S.val.erase (S.val.orderEmbOfFin S.property rOld))
      let hS' := sPrime_card_eq S.property rOld hxNew
      readBitsAt env.mm.streamBase (env.rep.relocOff + (args.row * (2 * env.mm.nLeaf) + r.val) *
        (2 + 2 * env.rep.slotBits)) env.rep.slotBits env.mm.w s.mem =
        (DynamicMatching.matching scheme S' hS'.le (sPrimeElemEquiv S rOld hxNew r)).val) :
    let si : Fin (env.mm.uLeaf.choose env.mm.nLeaf) := ⟨args.subIdx, hv.chooseUn_eq ▸ hsub⟩
    let S := (Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm si
    iterationSafe buildTargetStepProg BuildTargetStepPre env.mm.w
      (env, args) env.mm.nLeaf 0 s ∧
    Memory.FramedTriple env.mm.w s
      (buildTargetLoopProg (((env, args), 0), env.mm.nLeaf))
      (10 * env.mm.nLeaf) env.writeRegion fun _ s' =>
      Memory.WellFormed env.mm.w s' ∧ s'.frontier = s.frontier ∧
      (∀ dst < env.mm.nLeaf,
        readBitsAt env.mm.streamBase (env.bufOff + dst * env.rep.slotBits)
          env.rep.slotBits env.mm.w s'.mem = relocTargetPure scheme S rOld hxNew dst) ∧
      (∀ off width, (off + width ≤ env.bufOff ∨ env.bufEndBit ≤ off) →
        readBitsAt env.mm.streamBase off width env.mm.w s'.mem =
          readBitsAt env.mm.streamBase off width env.mm.w s.mem) := by
  intro si S
  refine Memory.FramedTriple.iterate (d := (env, args)) (n := env.mm.nLeaf) (a₀ := 0) (c := 10)
    (fun k r t => r = k ∧ Memory.WellFormed env.mm.w t ∧ t.frontier = s.frontier ∧
      (∀ (dst : ℕ) (hdst : dst < env.mm.nLeaf), readBitsAt env.mm.streamBase (env.bufOff + dst *
        env.rep.slotBits) env.rep.slotBits env.mm.w t.mem = if ((sPrimeElemEquiv S rOld hxNew).symm
          ((matchingEquiv scheme _ (sPrime_card_eq _ rOld hxNew)).symm ⟨dst, hdst⟩)).val < k
          then relocTargetPure scheme S rOld hxNew dst else 0) ∧ ∀ off w', (off + w' ≤ env.bufOff ∨
        env.bufEndBit ≤ off) → readBitsAt env.mm.streamBase off w' env.mm.w t.mem =
        readBitsAt env.mm.streamBase off w' env.mm.w s.mem)
    ⟨rfl, hwf, rfl, fun dst hdst => by simp [hbuf0 dst hdst], fun _ _ _ => rfl⟩
    (fun _ hk k t ⟨rfl, hwft, hfrt, hbt, hdt⟩ _ => by
      have hel := buf_preserve_elem hv helem hdt
      have htb := buf_preserve_tables hv htab hdt
      have hrl := buf_preserve_reloc hv hsub rOld.isLt xNew.isLt hrow hxNew hrel₀ hdt ⟨k, hk⟩
      refine ⟨⟨X, hfrt.symm ▸ hv, rfl, hsub, hro_eq ▸ rOld.isLt, hrow, hk, hel, fun a ha => by
            obtain ⟨h1, _, _⟩ := subTab_slot_val (hfrt.symm ▸ hv) htb hsub a ha
            exact ⟨by omega, by stride_omega⟩,
          hrl.trans_lt (Fin.isLt _)⟩, (buildTargetStepProg_ft (hfrt.symm ▸ hv) hwft hsub hro_eq
          hrow hk hel htb hxNew hrl).mono le_rfl fun _ t' ⟨hr', hwft', hfrt', hbuf', hdt'⟩ =>
          ⟨hr', hwft', hfrt'.trans hfrt, fun dst hdst => (hbuf' dst hdst).trans (hbt dst hdst ▸
          relocTarget_buf_step scheme S rOld hxNew hk hdst), fun o w h => (hdt' o w h).trans
          (hdt o w h)⟩⟩)
    fun _ t ⟨_, hwft, hfrt, hbt, hdt⟩ _ =>
      ⟨hwft, hfrt, fun dst hdst => by simpa [Fin.isLt] using hbt dst hdst, hdt⟩

/-- Uniform target bound (`≤ n'`) and active-destination cardinality bound
(`≤ 4 * DynamicMatching.rounds scheme S.val + 6`) for `relocTargetPure`. -/
theorem relocTarget_props {U' n' : ℕ} (scheme : DynamicMatching.Scheme U' n')
    (S : { T : Finset (Fin U') // T.card = n' }) (rOld : Fin n') {xNew : Fin U'}
    (hxNew : xNew ∉ S.val.erase (S.val.orderEmbOfFin S.property rOld)) :
    (∀ dst < n', relocTargetPure scheme S rOld hxNew dst ≤ n') ∧
    ((Finset.range n').filter fun b => relocTargetPure scheme S rOld hxNew b ≠ 0).card ≤
      4 * DynamicMatching.rounds scheme S.val + 6 := by
  let S' := insert xNew (S.val.erase (S.val.orderEmbOfFin S.property rOld))
  let hS' := sPrime_card_eq S.property rOld hxNew
  refine ⟨fun dst _ => by
      dsimp only [relocTargetPure]
      split_ifs <;> omega,
    (Finset.card_le_card_of_injOn (fun b => if hb : b < n' then
        (((matchingEquiv scheme S' hS').symm ⟨b, hb⟩) : Fin U') else xNew)
      (fun b hb => ?_) (fun d₁ hd₁ d₂ hd₂ heq => ?_)).trans
      (DynamicMatching.relocDist_replace_le scheme _ xNew S.property.le hS'.le)⟩
  · obtain ⟨hbl, hbn⟩ := (mem_filter.mp hb).imp_left mem_range.mp
    simp only [relocTargetPure, hbl, ↓reduceDIte] at hbn
    split_ifs at hbn with ha hbeq <;> try exact absurd rfl hbn
    refine mem_filter.mpr ⟨mem_univ _, fun hcon => hbeq ?_⟩
    simp only [dite_eq_left hbl] at hcon
    rw [DynamicMatching.matching_apply scheme S' hS'.le ⟨_, mem_insert_of_mem ha⟩,
      DynamicMatching.matching_apply scheme S.val S.property.le ⟨_, mem_of_mem_erase ha⟩] at hcon
    exact congrArg Fin.val (((matchingEquiv scheme S' hS').apply_symm_apply ⟨b, hbl⟩).symm.trans
      (Option.some.inj hcon.symm))
  · exact congrArg Fin.val ((matchingEquiv scheme S' hS').symm.injective (Subtype.ext
      (by simpa only [dite_eq_left (mem_range.mp (mem_filter.mp hd₁).1),
        dite_eq_left (mem_range.mp (mem_filter.mp hd₂).1)] using heq)))

/-! ### 3. Single-row transition emission (`transEmitRowProg` and `RowTransRep`) -/

/-- Word-RAM program compiling relocation micro-instructions into `relocTab[args.row]` and writing
`args.newSub` and packed metadata `args.newRankX + M * (newSlotX + M * numOps)` into
`transSub[args.row]` and `transMeta[args.row]`. -/
def transEmitRowProg : MinimapBaseSubEnv × TransEmitArgs → Memory.Prog Unit
  | (env, args) => do
    let newSlotX ← readBitsAtGenProg ⟨env.mm.streamBase,
      env.rep.relocOff + (args.row * (2 * env.mm.nLeaf) + args.rOld) * (2 + 2 * env.rep.slotBits),
      env.rep.slotBits, env.mm.w⟩
    let _ ← transClearBufProg env
    let _ ← buildTargetLoopProg (((env, args), 0), env.mm.nLeaf)
    let numOps ← emitRelocGenProg (rowRelocEnv env args.row)
    writeBitsAtGenProg (⟨env.mm.streamBase,
      env.rep.transSubOff + args.row * env.rep.subBits, env.rep.subBits, env.mm.w⟩, args.newSub)
    writeBitsAtGenProg (⟨env.mm.streamBase,
      env.rep.transMetaOff + args.row * (3 * env.rep.slotBits), 3 * env.rep.slotBits, env.mm.w⟩,
      args.newRankX + (2 * env.mm.nLeaf + 1) * (newSlotX + (2 * env.mm.nLeaf + 1) * numOps))
    pure ()

/-- `transEmitRowProg` executes at least one memory step. -/
theorem memoryCost_transEmitRow_pos (d : MinimapBaseSubEnv × TransEmitArgs) (s : Memory.State) :
    1 ≤ memoryCost (transEmitRowProg d) s := by
  rcases d with ⟨env, args⟩
  prog_cost [transEmitRowProg, memoryCost_readBitsAtGenProg]

/-- Safety precondition for `transEmitRowProg` at machine word width `w` (independent of
`Memory.WellFormed`). -/
@[expose] def TransEmitRowPre (w : ℕ) : MinimapBaseSubEnv × TransEmitArgs → Memory.State → Prop
  | (env, args), s =>
    ∃ (X : ℕ) (scheme : DynamicMatching.Scheme env.mm.uLeaf env.mm.nLeaf)
      (hsub : args.subIdx < env.chooseUn) (hro : args.rOld < env.mm.nLeaf) (hx : Fin env.mm.uLeaf)
      (hv : env.Valid X s.frontier), env.mm.w = w ∧
      args.row < env.chooseUn * env.mm.nLeaf * env.mm.uLeaf ∧
      args.newRankX < env.mm.nLeaf ∧
      ElemTabRep env.scan.elem s.mem ∧ MinimapTablesRep env.mm X scheme s.mem ∧
      let S := (Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm
        ⟨args.subIdx, hv.chooseUn_eq ▸ hsub⟩
      ∃ hxNew : hx ∉ S.val.erase (S.val.orderEmbOfFin S.property ⟨args.rOld, hro⟩),
        ∀ r : Fin env.mm.nLeaf,
          readBitsAt env.mm.streamBase (env.rep.relocOff + (args.row * (2 * env.mm.nLeaf) + r.val) *
            (2 + 2 * env.rep.slotBits)) env.rep.slotBits env.mm.w s.mem =
            (DynamicMatching.matching scheme (insert hx (S.val.erase _))
              (sPrime_card_eq S.property ⟨args.rOld, hro⟩ hxNew).le
              (sPrimeElemEquiv S ⟨args.rOld, hro⟩ hxNew r)).val

private theorem transEmitRow_stages {X : ℕ} {env : MinimapBaseSubEnv} {args : TransEmitArgs}
    {scheme : DynamicMatching.Scheme env.mm.uLeaf env.mm.nLeaf}
    {rOld : Fin env.mm.nLeaf} {xNew : Fin env.mm.uLeaf} {s : Memory.State}
    (hv : env.Valid X s.frontier) (hwf : Memory.WellFormed env.mm.w s)
    (hsub : args.subIdx < env.chooseUn) (hro_eq : args.rOld = rOld.val)
    (hrow : args.row < env.chooseUn * env.mm.nLeaf * env.mm.uLeaf)
    (helem : ElemTabRep env.scan.elem s.mem) (htab : MinimapTablesRep env.mm X scheme s.mem)
    (hxNew :
      let S := (Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm
        ⟨args.subIdx, hv.chooseUn_eq ▸ hsub⟩
      xNew ∉ S.val.erase (S.val.orderEmbOfFin S.property rOld))
    (hrel :
      let S := (Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm
        ⟨args.subIdx, hv.chooseUn_eq ▸ hsub⟩
      let S' := insert xNew (S.val.erase (S.val.orderEmbOfFin S.property rOld))
      let hS' := sPrime_card_eq S.property rOld hxNew
      ∀ r : Fin env.mm.nLeaf, readBitsAt env.mm.streamBase (env.rep.relocOff +
        (args.row * (2 * env.mm.nLeaf) + r.val) * (2 + 2 * env.rep.slotBits)) env.rep.slotBits
        env.mm.w s.mem =
        (DynamicMatching.matching scheme S' hS'.le (sPrimeElemEquiv S rOld hxNew r)).val) :
    let si : Fin (env.mm.uLeaf.choose env.mm.nLeaf) := ⟨args.subIdx, hv.chooseUn_eq ▸ hsub⟩
    let S := (Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm si
    let target := relocTargetPure scheme S rOld hxNew
    let out := emitRelocPure env.mm.nLeaf target
    let t1 := (Memory.spec 0).clientState s (transClearBufProg env)
    let t2 := (Memory.spec 0).clientState t1 (buildTargetLoopProg (((env, args), 0), env.mm.nLeaf))
    let t3 := (Memory.spec 0).clientState t2 (emitRelocGenProg (rowRelocEnv env args.row))
    t1.frontier = s.frontier ∧ t2.frontier = t1.frontier ∧ t3.frontier = t2.frontier ∧
    Memory.WellFormed env.mm.w t2 ∧ Memory.WellFormed env.mm.w t3 ∧
    iterationSafe buildTargetStepProg BuildTargetStepPre env.mm.w (env, args) env.mm.nLeaf 0 t1 ∧
    (rowRelocEnv env args.row).Valid env.writeEndBit t2.frontier ∧
    (∀ dst < env.mm.nLeaf, readBitsAt env.mm.streamBase (env.bufOff + dst * env.rep.slotBits)
      env.rep.slotBits env.mm.w t2.mem = target dst) ∧
    (∀ dst < env.mm.nLeaf, target dst ≤ env.mm.nLeaf) ∧
    (Memory.spec 0).clientResult t2 (emitRelocGenProg (rowRelocEnv env args.row)) = out.1 ∧
    (∀ t < out.1, readBitsAt env.mm.streamBase (env.rep.relocOff +
      (args.row * (2 * env.mm.nLeaf) + t) * (2 + 2 * env.rep.slotBits))
      (2 + 2 * env.rep.slotBits) env.mm.w t3.mem = out.2 t) ∧
    (∀ off width, (off + width ≤ env.bufOff ∨ env.bufEndBit ≤ off) →
      (off + width ≤ env.rep.relocOff + args.row * (2 * env.mm.nLeaf) *
          (2 + 2 * env.rep.slotBits) ∨
        env.rep.relocOff + (args.row + 1) * (2 * env.mm.nLeaf) *
          (2 + 2 * env.rep.slotBits) ≤ off) →
      readBitsAt env.mm.streamBase off width env.mm.w t3.mem =
        readBitsAt env.mm.streamBase off width env.mm.w s.mem) ∧
    Memory.FramedTriple env.mm.w s (transClearBufProg env) (4 * env.mm.nLeaf)
      env.writeRegion (fun _ t => t = t1) ∧
    Memory.FramedTriple env.mm.w t1 (buildTargetLoopProg (((env, args), 0), env.mm.nLeaf))
      (10 * env.mm.nLeaf) env.writeRegion (fun _ t => t = t2) ∧
    Memory.FramedTriple env.mm.w t2 (emitRelocGenProg (rowRelocEnv env args.row))
      (emitRelocCost env.mm.nLeaf) env.writeRegion (fun res t => res = out.1 ∧ t = t3) := by
  intro si S target out t1 t2 t3
  obtain ⟨_, _, _, rfl, hclr, _, hwf1, hfr1, hbuf1, hd1⟩ := (transClearBufProg_ft hv hwf).exists_eq
  obtain ⟨hbt_pre, hbt_ft⟩ := buildTargetLoopProg_ft (hfr1.symm ▸ hv) hwf1 hsub hro_eq hrow
    (buf_preserve_elem hv helem hd1) (buf_preserve_tables hv htab hd1) hxNew hbuf1
    (buf_preserve_reloc hv hsub rOld.isLt xNew.isLt hrow hxNew hrel hd1)
  obtain ⟨_, _, _, rfl, hbt_eq, _, hwf2, hfr2, hbuf2, hd2⟩ := hbt_ft.exists_eq
  have hprop := relocTarget_props scheme S rOld hxNew
  have hv2 := rowRelocEnv_valid (hfr2.symm ▸ hfr1.symm ▸ hv) hrow
  obtain ⟨_, _, hres3, rfl, hemit_eq, _, hno, _, _, hwf3, hfr3, hout3, hd3⟩ :=
    (emitRelocGenProg_framedTriple hv2 hwf2 hbuf2 hprop.1).exists_eq
  dsimp only [rowRelocEnv] at hno hout3 hd3 hemit_eq
  exact ⟨hfr1, hfr2, hfr3, hwf2, hwf3, hbt_pre, hv2, hbuf2, hprop.1, hres3.trans hno,
    fun t ht => by simpa only [Nat.add_mul, Nat.add_assoc] using hout3 t (hno ▸ ht),
    fun o w hb hr => (hd3 o w hb (hr.imp id fun h => by
      simpa only [Nat.add_mul, Nat.one_mul, Nat.add_assoc] using h)).trans
      ((hd2 o w hb).trans (hd1 o w hb)),
    hclr.mono le_rfl fun _ _ h => h.2, hbt_eq.mono le_rfl fun _ _ h => h.2,
    hemit_eq.mono le_rfl fun _ _ h => ⟨h.1.trans hno, h.2⟩⟩

/-- Uniform `Realizes .exact` certificate for `transEmitRowProg`. -/
theorem realizes_transEmitRow :
    Realizes .exact transEmitRowProg WordEncoding.encode WordEncoding.encode
      TransEmitRowPre (fun _ _ => 0) := by
  refine Realizes.consequence_valid
    (safe := fun w d s => TransEmitRowPre w d s ∧ Memory.WellFormed w s) ?_
    fun _ _ _ _ hwf _ hpre => ⟨hpre, hwf⟩
  realize [realizes_readBitsAtGen, realizes_transClearBuf, realizes_buildTargetLoop,
    realizes_emitRelocGen, realizes_writeBitsAtGen]
  all_goals
    clear hwords
    rcases d with ⟨env, args⟩
    obtain ⟨⟨X, scheme, hsub, hro, hx, hv, rfl, hrow, _, helem, htab, hxNew, hrel⟩, hwf⟩ := h
    obtain ⟨hfr1, hfr2, hfr3, hwf2, _, hbt_pre, hv2, hbuf2, hp1, he_ops, _, _, _, _, _⟩ :=
      transEmitRow_stages hv hwf hsub rfl hrow helem htab hxNew hrel
    have := (reloc_entry_bd hv hrow (by omega : args.rOld < 2 * env.mm.nLeaf)).2.2
    have := transSub_pos_lt_writeEnd hv hrow
    have := transMeta_pos_lt_writeEnd hv hrow
    have := metaVal_lt_pow (by omega : args.newRankX < 2 * env.mm.nLeaf + 1)
      (((hrel ⟨args.rOld, hro⟩).trans_lt (Fin.isLt _)).trans (by omega)) (emitRelocPure_len_le
        (target := relocTargetPure scheme _ ⟨args.rOld, hro⟩ hxNew)) hv.two_nLeaf_lt_slotBits
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hv.roundFacts
    have := env.writeEndBit_le_endBit
    have := hv.three_slotBits_le_w
    have := hv.subBits_le_w
    simp only [clientState_readBitsAtGenProg, clientResult_readBitsAtGenProg,
      clientState_writeBitsAtGenProg, he_ops] at *
    dsimp only [BitAccessPre, Fits, MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep] at *
    repeat first | rw [hfr3] | rw [hfr2] | rw [hfr1]
    first
      | exact ⟨X, rfl, hv⟩
      | exact hbt_pre
      | exact ⟨env.writeEndBit, _, rfl, hv2, hwf2, hbuf2, hp1⟩
      | exact ⟨env.endBit, rfl, hv.w_pos, by omega, by omega, hv.baseFrontier_le⟩
      | stride_omega

private theorem reloc_slot_disj_entry {off₀ off end_ width row t : ℕ} {env : MinimapBaseSubEnv}
    (hd : DisjointIntervals off₀ end_
      (env.rep.relocOff + (row * (2 * env.mm.nLeaf) + t) * (2 + 2 * env.rep.slotBits))
      (env.rep.relocOff + (row * (2 * env.mm.nLeaf) + t) * (2 + 2 * env.rep.slotBits) +
        (2 + 2 * env.rep.slotBits)))
    (hlo : off₀ ≤ off) (hle : off + width ≤ end_) :
    env.rep.relocOff + (row * (2 * env.mm.nLeaf) + t) * (2 + 2 * env.rep.slotBits) +
        (2 + 2 * env.rep.slotBits) ≤ off ∨
      off + width ≤ env.rep.relocOff +
        (row * (2 * env.mm.nLeaf) + t) * (2 + 2 * env.rep.slotBits) :=
  hd.elim (fun h => Or.inr (hle.trans h)) (fun h => Or.inl (h.trans hlo))

/-- `Memory.FramedTriple` specification for `transEmitRowProg`, compiling relocation instructions
into `relocTab[args.row]` and packing `args.newSub` and `args.newRankX` into `transSub[args.row]`
and `transMeta[args.row]` within `env.writeRegion`. -/
theorem transEmitRowProg_ft {X : ℕ} {env : MinimapBaseSubEnv} {args : TransEmitArgs}
    {scheme : DynamicMatching.Scheme env.mm.uLeaf env.mm.nLeaf}
    {rOld : Fin env.mm.nLeaf} {xNew : Fin env.mm.uLeaf} {s : Memory.State}
    (hv : env.Valid X s.frontier) (hwf : Memory.WellFormed env.mm.w s)
    (hsub : args.subIdx < env.chooseUn) (hro_eq : args.rOld = rOld.val)
    (hrow : args.row < env.chooseUn * env.mm.nLeaf * env.mm.uLeaf)
    (helem : ElemTabRep env.scan.elem s.mem) (htab : MinimapTablesRep env.mm X scheme s.mem)
    (hxNew :
      let S := (Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm
        ⟨args.subIdx, hv.chooseUn_eq ▸ hsub⟩
      xNew ∉ S.val.erase (S.val.orderEmbOfFin S.property rOld))
    (hns : args.newSub < env.chooseUn) (hnrx : args.newRankX < env.mm.nLeaf)
    (hrel :
      let S := (Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm
        ⟨args.subIdx, hv.chooseUn_eq ▸ hsub⟩
      let S' := insert xNew (S.val.erase (S.val.orderEmbOfFin S.property rOld))
      let hS' := sPrime_card_eq S.property rOld hxNew
      ∀ r : Fin env.mm.nLeaf, readBitsAt env.mm.streamBase (env.rep.relocOff +
        (args.row * (2 * env.mm.nLeaf) + r.val) * (2 + 2 * env.rep.slotBits)) env.rep.slotBits
        env.mm.w s.mem =
        (DynamicMatching.matching scheme S' hS'.le (sPrimeElemEquiv S rOld hxNew r)).val) :
    let si : Fin (env.mm.uLeaf.choose env.mm.nLeaf) := ⟨args.subIdx, hv.chooseUn_eq ▸ hsub⟩
    let S := (Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm si
    let S' := insert xNew (S.val.erase (S.val.orderEmbOfFin S.property rOld))
    let hS' := sPrime_card_eq S.property rOld hxNew
    let target := relocTargetPure scheme S rOld hxNew
    let out := emitRelocPure env.mm.nLeaf target
    Memory.FramedTriple env.mm.w s (transEmitRowProg (env, args))
      (10 + 14 * env.mm.nLeaf + emitRelocCost env.mm.nLeaf) env.writeRegion fun _ s' =>
      Memory.WellFormed env.mm.w s' ∧ s'.frontier = s.frontier ∧
      readBitsAt env.mm.streamBase (env.rep.transSubOff + args.row * env.rep.subBits)
        env.rep.subBits env.mm.w s'.mem = args.newSub ∧
      readBitsAt env.mm.streamBase (env.rep.transMetaOff + args.row * (3 * env.rep.slotBits))
        (3 * env.rep.slotBits) env.mm.w s'.mem =
        args.newRankX + (2 * env.mm.nLeaf + 1) *
          ((DynamicMatching.matching scheme S' hS'.le ⟨xNew, mem_insert_self _ _⟩).val +
            (2 * env.mm.nLeaf + 1) * out.1) ∧
      (∀ t < out.1, readBitsAt env.mm.streamBase (env.rep.relocOff +
        (args.row * (2 * env.mm.nLeaf) + t) * (2 + 2 * env.rep.slotBits))
        (2 + 2 * env.rep.slotBits) env.mm.w s'.mem = out.2 t) ∧
      (∀ off width,
        (off + width ≤ env.bufOff ∨ env.bufEndBit ≤ off) →
        (off + width ≤ env.rep.transSubOff + args.row * env.rep.subBits ∨
          env.rep.transSubOff + (args.row + 1) * env.rep.subBits ≤ off) →
        (off + width ≤ env.rep.transMetaOff + args.row * (3 * env.rep.slotBits) ∨
          env.rep.transMetaOff + (args.row + 1) * (3 * env.rep.slotBits) ≤ off) →
        (off + width ≤ env.rep.relocOff + args.row * (2 * env.mm.nLeaf) *
            (2 + 2 * env.rep.slotBits) ∨
          env.rep.relocOff + (args.row + 1) * (2 * env.mm.nLeaf) *
            (2 + 2 * env.rep.slotBits) ≤ off) →
        readBitsAt env.mm.streamBase off width env.mm.w s'.mem =
          readBitsAt env.mm.streamBase off width env.mm.w s.mem) := by
  intro si S S' hS' target out
  let sx := DynamicMatching.matching scheme S' hS'.le ⟨xNew, mem_insert_self _ _⟩
  have hr0_ft := readBitsAt_base_ft_val (val := sx.val) hv
    (reloc_entry_bd hv hrow (by omega : args.rOld < 2 * env.mm.nLeaf)).2.2 (hro_eq ▸
      (hrel rOld).trans (congrArg Fin.val (congrArg _
        (Subtype.ext (by simp [sPrimeElemEquiv_apply_val])))))
  obtain ⟨hfr1, hfr2, hfr3, _, hwf3, _, _, _, _, _, hout3, hd3, hclr, hbt_eq, hemit_eq⟩ :=
    transEmitRow_stages hv hwf hsub hro_eq hrow helem htab hxNew hrel
  have hv3 : env.Valid X _ := hfr3.symm ▸ hfr2.symm ▸ hfr1.symm ▸ hv
  obtain ⟨hwf4, hts_v, hts_p, hwr1⟩ := writeBitsAt_base_step hwf3 hv3 hv.subBits_le_w
    (transSub_pos_lt_writeEnd hv3 hrow) (val := args.newSub)
  obtain ⟨hwf5, htm_v, htm_p, hwr2⟩ := writeBitsAt_base_step hwf4 hv3 hv.three_slotBits_le_w
    (transMeta_pos_lt_writeEnd hv3 hrow)
    (val := args.newRankX + (2 * env.mm.nLeaf + 1) * (sx.val + (2 * env.mm.nLeaf + 1) * out.1))
  unfold transEmitRowProg
  framed_walk
  exact ⟨hwf5, hfr3.trans (hfr2.trans hfr1), (htm_p _ _ (Or.inl ((transSub_entry_lt hv hrow).trans
      (hv.transMetaOff_eq ▸ Nat.le_add_right _ _)))).trans
      (hts_v (hns.trans hv.toInitValid.chooseUn_lt_pow)),
    htm_v (metaVal_lt_pow (by omega) ((Fin.isLt sx).trans (by omega))
      (emitRelocPure_len_le (target := target)) hv.two_nLeaf_lt_slotBits),
    fun t ht => (htm_p _ _ (reloc_slot_disj_entry (transMeta_disj_reloc hv) (Nat.le_add_right _ _)
      (transMeta_entry_lt hv hrow))).trans ((hts_p _ _ (reloc_slot_disj_entry
        (transSub_disj_reloc hv) (Nat.le_add_right _ _) (transSub_entry_lt hv hrow))).trans
        (hout3 t ht)),
    fun o w hb hs hm hr => (htm_p o w (by simpa only [Nat.add_mul, Nat.one_mul, ← Nat.add_assoc]
      using hm)).trans ((hts_p o w (by simpa only [Nat.add_mul, Nat.one_mul, ← Nat.add_assoc]
      using hs)).trans (hd3 o w hb hr))⟩

/-- Single-row transition and relocation representation invariant for replacement `(subIdx, rOld,
xNew)` in `transSub`, `transMeta`, and `relocTab`. -/
@[expose] def RowTransRep (env : MinimapBaseSubEnv)
    (scheme : DynamicMatching.Scheme env.mm.uLeaf env.mm.nLeaf)
    (subIdx : Fin (env.mm.uLeaf.choose env.mm.nLeaf)) (rOld : Fin env.mm.nLeaf)
    (xNew : Fin env.mm.uLeaf)
    (hxNew : let S := (Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm subIdx
      xNew ∉ S.val.erase (S.val.orderEmbOfFin S.property rOld))
    (mem : ℕ → ℕ) : Prop :=
  let S := (Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm subIdx
  let xOld := S.val.orderEmbOfFin S.property rOld
  let S' := insert xNew (S.val.erase xOld)
  let hS' := sPrime_card_eq S.property rOld hxNew
  let row := transRow env subIdx.val rOld.val xNew.val
  let M := 2 * env.mm.nLeaf + 1
  let metaVal := readBitsAt env.mm.streamBase
    (env.rep.transMetaOff + row * (3 * env.rep.slotBits)) (3 * env.rep.slotBits) env.mm.w mem
  let numOps := metaVal / (M * M)
  let code := fun t => readBitsAt env.mm.streamBase
    (env.rep.relocOff + (row * (2 * env.mm.nLeaf) + t) * (2 + 2 * env.rep.slotBits))
    (2 + 2 * env.rep.slotBits) env.mm.w mem
  readBitsAt env.mm.streamBase (env.rep.transSubOff + row * env.rep.subBits) env.rep.subBits
    env.mm.w mem = (Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf ⟨S', hS'⟩).val ∧
  metaVal % M = ((S'.orderIsoOfFin hS').symm ⟨xNew, mem_insert_self _ _⟩).val ∧
  (metaVal / M) % M =
    (DynamicMatching.matching scheme S' hS'.le ⟨xNew, mem_insert_self _ _⟩).val ∧
  numOps ≤ 2 * env.mm.nLeaf ∧
  numOps ≤ 8 * DynamicMatching.rounds scheme S.val + 12 ∧
  (∀ t < numOps, (code t / 4) / env.mm.nLeaf < env.mm.nLeaf) ∧
  (∀ (slots₀ : ℕ → ℕ) (reg₀ : ℕ) (a : Fin env.mm.uLeaf) (ha_er : a ∈ S.val.erase xOld),
    (evalRelocOps env.mm.nLeaf code numOps 0 (slots₀, reg₀)).1
      (DynamicMatching.matching scheme S' hS'.le ⟨a, mem_insert_of_mem ha_er⟩).val =
    slots₀ (DynamicMatching.matching scheme S.val S.property.le ⟨a, mem_of_mem_erase ha_er⟩).val)

/-- `RowTransRep` depends only on the `transSub`, `transMeta`, and `relocTab` bits of row
`(subIdx, rOld, xNew)`. -/
theorem RowTransRep.congr {env : MinimapBaseSubEnv}
    {scheme : DynamicMatching.Scheme env.mm.uLeaf env.mm.nLeaf}
    {subIdx : Fin (env.mm.uLeaf.choose env.mm.nLeaf)} {rOld : Fin env.mm.nLeaf}
    {xNew : Fin env.mm.uLeaf}
    {hxNew : let S := (Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm subIdx
      xNew ∉ S.val.erase (S.val.orderEmbOfFin S.property rOld)}
    {mem₁ mem₂ : ℕ → ℕ} (h : RowTransRep env scheme subIdx rOld xNew hxNew mem₁)
    (heq : let row := transRow env subIdx.val rOld.val xNew.val
      readBitsAt env.mm.streamBase (env.rep.transSubOff + row * env.rep.subBits)
        env.rep.subBits env.mm.w mem₂ =
        readBitsAt env.mm.streamBase (env.rep.transSubOff + row * env.rep.subBits)
          env.rep.subBits env.mm.w mem₁ ∧
      readBitsAt env.mm.streamBase (env.rep.transMetaOff + row * (3 * env.rep.slotBits))
        (3 * env.rep.slotBits) env.mm.w mem₂ =
        readBitsAt env.mm.streamBase (env.rep.transMetaOff + row * (3 * env.rep.slotBits))
          (3 * env.rep.slotBits) env.mm.w mem₁ ∧
      ∀ t < 2 * env.mm.nLeaf,
        readBitsAt env.mm.streamBase (env.rep.relocOff + (row * (2 * env.mm.nLeaf) + t) *
          (2 + 2 * env.rep.slotBits)) (2 + 2 * env.rep.slotBits) env.mm.w mem₂ =
        readBitsAt env.mm.streamBase (env.rep.relocOff + (row * (2 * env.mm.nLeaf) + t) *
          (2 + 2 * env.rep.slotBits)) (2 + 2 * env.rep.slotBits) env.mm.w mem₁) :
    RowTransRep env scheme subIdx rOld xNew hxNew mem₂ := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7⟩
  rcases heq with ⟨hs, hm, hr⟩
  dsimp only [RowTransRep] at *
  rw [hm]
  refine ⟨hs.trans h1, h2, h3, h4, h5, fun t ht => hr t (ht.trans_le h4) ▸ h6 t ht,
    fun slots₀ reg₀ a ha => (evalRelocOps_congr_code _ 0 (slots₀, reg₀) fun t ht => by
      simpa only [Nat.zero_add] using hr t (ht.trans_le h4)).symm ▸ h7 slots₀ reg₀ a ha⟩

/-- Derives `RowTransRep` from emitted `transSub`, `transMeta`, and `relocTab` entries matching
the pure `relocTargetPure` / `emitRelocPure` specification. -/
theorem rowTransRep_of_emit {env : MinimapBaseSubEnv}
    {scheme : DynamicMatching.Scheme env.mm.uLeaf env.mm.nLeaf}
    {subIdx : Fin (env.mm.uLeaf.choose env.mm.nLeaf)} {rOld : Fin env.mm.nLeaf}
    {xNew : Fin env.mm.uLeaf} {mem : ℕ → ℕ}
    (hxNew :
      let S := (Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm subIdx
      xNew ∉ S.val.erase (S.val.orderEmbOfFin S.property rOld))
    (htsub :
      let S := (Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm subIdx
      let hS' := sPrime_card_eq S.property rOld hxNew
      let row := transRow env subIdx.val rOld.val xNew.val
      readBitsAt env.mm.streamBase (env.rep.transSubOff + row * env.rep.subBits) env.rep.subBits
        env.mm.w mem = (Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf
          ⟨insert xNew (S.val.erase (S.val.orderEmbOfFin S.property rOld)), hS'⟩).val)
    (htmeta :
      let S := (Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm subIdx
      let S' := insert xNew (S.val.erase (S.val.orderEmbOfFin S.property rOld))
      let hS' := sPrime_card_eq S.property rOld hxNew
      let row := transRow env subIdx.val rOld.val xNew.val
      let out := emitRelocPure env.mm.nLeaf (relocTargetPure scheme S rOld hxNew)
      readBitsAt env.mm.streamBase (env.rep.transMetaOff + row * (3 * env.rep.slotBits))
        (3 * env.rep.slotBits) env.mm.w mem =
        ((S'.orderIsoOfFin hS').symm ⟨xNew, mem_insert_self _ _⟩).val + (2 * env.mm.nLeaf + 1) *
          ((DynamicMatching.matching scheme S' hS'.le ⟨xNew, mem_insert_self _ _⟩).val +
            (2 * env.mm.nLeaf + 1) * out.1))
    (hcode : ∀ t < (emitRelocPure env.mm.nLeaf (relocTargetPure scheme
      ((Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm subIdx) rOld hxNew)).1,
      readBitsAt env.mm.streamBase (env.rep.relocOff +
        (transRow env subIdx.val rOld.val xNew.val * (2 * env.mm.nLeaf) + t) *
          (2 + 2 * env.rep.slotBits)) (2 + 2 * env.rep.slotBits) env.mm.w mem =
        (emitRelocPure env.mm.nLeaf (relocTargetPure scheme
          ((Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm subIdx)
          rOld hxNew)).2 t) :
    RowTransRep env scheme subIdx rOld xNew hxNew mem := by
  have hprop := relocTarget_props scheme _ rOld hxNew
  have hlt (x : Fin env.mm.nLeaf) : x.val < 2 * env.mm.nLeaf + 1 := x.isLt.trans (by omega)
  dsimp only [RowTransRep] at htmeta ⊢
  rw [htmeta, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (Nat.succ_pos _),
    Nat.div_eq_of_lt (hlt _), Nat.zero_add, Nat.add_mul_div_left _ _ (Nat.succ_pos _),
    Nat.div_eq_of_lt (hlt _), Nat.zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hlt _),
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hlt _)]
  refine ⟨htsub, rfl, rfl, emitRelocPure_len_le,
    emitRelocPure_len_le_card.trans ((Nat.mul_le_mul_left 2 hprop.2).trans (by omega)),
    fun t ht => by
      rw [Nat.div_div_eq_div_mul, Nat.div_lt_iff_lt_mul (Nat.mul_pos (by decide) rOld.pos),
        hcode t ht, Nat.mul_comm _ (4 * _)]
      exact emitRelocPure_code_lt hprop.1 ht,
    fun slots₀ reg₀ a ha => ?_⟩
  have htar := relocTargetPure_eq_slot scheme _ rOld hxNew ha
  dsimp only at htar
  rw [evalRelocOps_congr_code _ 0 (slots₀, reg₀) fun t ht => by simpa using hcode t ht]
  split_ifs at htar with hbb
  · rw [emitRelocPure_spec_zero hprop.1 slots₀ reg₀ _ htar, hbb]
  · rw [emitRelocPure_spec hprop.1 slots₀ reg₀ _ (Fin.isLt _) (htar ▸ by omega), htar,
      Nat.add_sub_cancel_left]

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy
