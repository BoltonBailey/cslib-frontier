/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.MinimapInit.BaseSubtables
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.MinimapInit.PowChoose
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.StrideOmega
import CslibFrontier.Tactic.ValidProg

/-!
# Shared `Minimap` Base-Subtables Build Loops on the Word RAM

Intermediate Word-RAM realization step toward `#5349` ([LiLiangYuZhou2024, Section 3.4 and
Lemma 3.7], [arXiv:2310.20536v1](https://arxiv.org/abs/2310.20536v1)), compiling and verifying
Stage 4c over `MinimapBaseSubEnv`: running all `uLeaf` dynamic-matching rounds for one subset row
(`runRoundLoopProg`), looping across all `chooseUn` subsets (`initSubTabLoopProg`), and composing
`initPowKProg`, `initChooseProg`, `initElemProg`, and `initSubTabLoopProg` into
`initBaseSubtablesGenProg` to produce `MinimapTablesRep` and `ChooseTabRep`. Transition/relocation
tables and the full dynamic dictionary tree remain open under `#5349`. The Word-RAM realizations
and loop specifications here are original formalization infrastructure.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.initBaseSubtablesCost`: worst-case
  deterministic memory cost bound for `initBaseSubtablesGenProg`.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.initBaseSubtablesGenProg`: Word-RAM
  program initializing `powK`, persistent `chooseTab`, scratch `elemTab`, and `subTab`.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.InitBaseSubtablesPre`: safety
  precondition for `initBaseSubtablesGenProg` at machine word width `w`.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.realizes_initBaseSubtablesGen`:
  uniform `Realizes .exact` certificate for `initBaseSubtablesGenProg`.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.initBaseSubtablesGenProg_ft`:
  `Memory.FramedTriple` specification establishing `MinimapTablesRep`, `ChooseTabRep`,
  `ElemTabRep`, and `schemeSlice` preservation within `env.writeRegion`.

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
  MinimapBaseSubEnv.bufOff

/-! ### 1. Shared layout, iteration, and preservation helpers -/

private abbrev SchemeRep (env : MinimapBaseSubEnv)
    (scheme : DynamicMatching.Scheme env.mm.uLeaf env.mm.nLeaf) (mem : ℕ → ℕ) : Prop :=
  ∀ i : Fin env.mm.uLeaf, IsPermSlice env.mm.streamBase
    (env.schemeOff + i.val * ((env.mm.uLeaf + env.mm.nLeaf) * (env.idBits + 1)))
    (env.idBits + 1) env.mm.w (env.mm.uLeaf + env.mm.nLeaf) (scheme i) mem

private abbrev RoundSubTabRep (env : MinimapBaseSubEnv) (subIdx : ℕ)
    (hsub : subIdx < env.mm.uLeaf.choose env.mm.nLeaf)
    (scheme : DynamicMatching.Scheme env.mm.uLeaf env.mm.nLeaf) (A : Finset (Fin env.mm.uLeaf))
    (mem : ℕ → ℕ) : Prop :=
  let S := (Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm ⟨subIdx, hsub⟩
  ∀ u : Fin env.mm.uLeaf,
    readBitsAt env.mm.streamBase
      (env.mm.subTabOff + (subIdx * env.mm.uLeaf + u.val) * env.mm.subEntryBits)
      env.mm.subEntryBits env.mm.w mem =
      if hu : u ∈ S.val \ A then
        1 + ((S.val.orderIsoOfFin S.property).symm ⟨u, (mem_sdiff.mp hu).1⟩).val +
          env.mm.nLeaf * (DynamicMatching.matching scheme S.val S.property.le
            ⟨u, (mem_sdiff.mp hu).1⟩).val
      else 0

private abbrev RowDisjFrom (env : MinimapBaseSubEnv) (subIdx : ℕ) (s t : Memory.State) : Prop :=
  ∀ off width,
    (off + width ≤ env.mm.subTabOff + subIdx * env.mm.uLeaf * env.mm.subEntryBits ∨
      env.mm.subTabOff + (subIdx + 1) * env.mm.uLeaf * env.mm.subEntryBits ≤ off) →
    (off + width ≤ env.actOff ∨ env.scan.actEndBit ≤ off) →
    (off + width ≤ env.bufOff ∨ env.bufEndBit ≤ off) →
    readBitsAt env.mm.streamBase off width env.mm.w t.mem =
      readBitsAt env.mm.streamBase off width env.mm.w s.mem

private theorem preserve_ctx_of_disj {X fr : ℕ} {env : MinimapBaseSubEnv}
    {scheme : DynamicMatching.Scheme env.mm.uLeaf env.mm.nLeaf} {s t : Memory.State}
    (hv : env.Valid X fr) (helem : ElemTabRep env.scan.elem s.mem)
    (hsch : SchemeRep env scheme s.mem)
    (hdisj : ∀ off width,
      (off + width ≤ env.mm.mmTabBitOff ∨ mmTablesEndOff env.mm env.rep ≤ off) →
      (off + width ≤ env.actOff ∨ env.scan.actEndBit ≤ off) →
      (off + width ≤ env.bufOff ∨ env.bufEndBit ≤ off) →
      readBitsAt env.mm.streamBase off width env.mm.w t.mem =
        readBitsAt env.mm.streamBase off width env.mm.w s.mem) :
    ElemTabRep env.scan.elem t.mem ∧ SchemeRep env scheme t.mem :=
  ⟨preserve_elem_of_disj hv helem fun o w _ _ => hdisj o w
      (by wram_omega [hv.tables_elem_disjoint]) (by wram_omega [hv.elem_act_disjoint])
      (by wram_omega [hv.elem_buf_disjoint]),
    env.preserve_scheme_of_disj hsch fun o w _ _ => hdisj o w
      (by wram_omega [hv.scheme_tables_disjoint]) (by wram_omega [hv.scheme_act_disjoint])
      (by wram_omega [hv.scheme_buf_disjoint])⟩

private theorem runRound_preserve_ctx {X subIdx : ℕ} {env : MinimapBaseSubEnv}
    {scheme : DynamicMatching.Scheme env.mm.uLeaf env.mm.nLeaf} {s t : Memory.State}
    (hv : env.Valid X s.frontier) (hsub : subIdx < env.chooseUn)
    (helem : ElemTabRep env.scan.elem s.mem) (hsch : SchemeRep env scheme s.mem)
    (hdisj : RowDisjFrom env subIdx s t) :
    ElemTabRep env.scan.elem t.mem ∧ SchemeRep env scheme t.mem := by
  obtain ⟨_, hhi⟩ := hv.toScanValid.subTab_hi_le_tables hsub
  exact preserve_ctx_of_disj hv helem hsch fun o w dt da db =>
    hdisj o w (by
      dsimp only [MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep] at *
      wram_omega [hv.mmTabBitOff_le_subTabOff, hhi]) da db

/-! ### 2. Multi-round dynamic-matching loop (`runRoundLoopProg`) -/

private def runRoundStepProg : (MinimapBaseSubEnv × ℕ) × ℕ → Memory.Prog ℕ
  | ((env, subIdx), roundIdx) =>
    if env.mm.nLeaf = 0 then do
      let _ ← matchRoundLoopProg (((env, subIdx, roundIdx), 0), 1)
      pure (roundIdx + 1)
    else do
      let _ ← matchRoundLoopProg (((env, subIdx, roundIdx), 0), env.mm.nLeaf)
      let _ ← commitRoundLoopProg (((env, subIdx), 0), env.mm.nLeaf)
      pure (roundIdx + 1)

private def RunRoundStepPre (w : ℕ) : (MinimapBaseSubEnv × ℕ) × ℕ → Memory.State → Prop
  | ((env, subIdx), roundIdx), s =>
    ∃ X, env.mm.w = w ∧ env.Valid X s.frontier ∧ subIdx < env.chooseUn ∧ roundIdx < env.mm.uLeaf

private theorem realizes_runRoundStep :
    Realizes .exact runRoundStepProg WordEncoding.encode WordEncoding.encode
      RunRoundStepPre (fun _ _ => 0) := by
  realize [realizes_matchRoundLoop, realizes_commitRoundLoop] cases ⟨⟨env, subIdx⟩, roundIdx⟩
  all_goals
    obtain ⟨X, hew, hv, hsub, hrnd⟩ := h
    subst hew
    dsimp only [MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep] at *
    first
    | exact iterationSafe_of_invariant (fun k a t => a = k ∧ env.Valid X t.frontier) ⟨rfl, hv⟩
        fun _ hk _ t ⟨heq, hvt⟩ => by
          subst heq
          exact ⟨⟨X, rfl, hvt, hsub, hrnd, hk⟩, clientResult_matchRoundStep _ _ _,
            frontier_matchRoundStep.symm ▸ hvt⟩
    | exact iterationSafe_of_invariant (fun k a t => a = k ∧ env.Valid X t.frontier)
        ⟨rfl, (iterate_invariant_of matchRoundStepProg _ (fun _ _ t => t.frontier = s.frontier)
          (fun _ _ _ ht => frontier_matchRoundStep.trans ht) rfl).symm ▸ hv⟩
        fun _ hk _ t ⟨heq, hvt⟩ => by
          subst heq
          exact ⟨⟨X, rfl, hvt, hsub, hk⟩, clientResult_commitRoundStep _ _ _,
            frontier_commitRoundStep.symm ▸ hvt⟩
    | wram_omega [hv.w_pos, hv.nLeaf_pos, hv.uLeaf_add_nLeaf_lt_pow, hv.chooseUn_lt_pow_w]

private def runRoundLoopProg : ((MinimapBaseSubEnv × ℕ) × ℕ) × ℕ → Memory.Prog ℕ
  | ((es, r₀), fuel) => iterate runRoundStepProg es fuel r₀

private theorem memoryCost_runRoundStep_pos (x : (MinimapBaseSubEnv × ℕ) × ℕ) (s : Memory.State) :
    1 ≤ memoryCost (runRoundStepProg x) s := by
  rcases x with ⟨⟨env, subIdx⟩, roundIdx⟩
  dsimp only [runRoundStepProg]
  have := memoryCost_matchRoundStep_pos (env, subIdx, roundIdx) 0 s
  split_ifs with h0
  · prog_cost [matchRoundLoopProg, iterate]
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h0
    prog_cost [matchRoundLoopProg, hk, iterate]

private theorem realizes_runRoundLoop :
    Realizes .exact runRoundLoopProg WordEncoding.encode WordEncoding.encode
      (fun w ((es, r₀), fuel) s =>
        iterationSafe runRoundStepProg RunRoundStepPre w es fuel r₀ s)
      (fun _ _ => 0) :=
  Realizes.iterate₀ WordEncoding.encode WordEncoding.encode realizes_runRoundStep
    memoryCost_runRoundStep_pos

private theorem frontier_runRoundStep {d a t} :
    ((Memory.spec 0).clientState t (runRoundStepProg (d, a))).frontier = t.frontier := by
  rcases d with ⟨env, subIdx⟩
  dsimp only [runRoundStepProg, matchRoundLoopProg, commitRoundLoopProg]
  split_ifs <;> simp only [client_simps]
  · exact iterate_invariant_of matchRoundStepProg _ (fun _ _ u => u.frontier = t.frontier)
      (fun _ _ _ hu => frontier_matchRoundStep.trans hu) rfl
  · exact iterate_invariant_of commitRoundStepProg _ (fun _ _ u => u.frontier = t.frontier)
      (fun _ _ _ hu => frontier_commitRoundStep.trans hu)
      (iterate_invariant_of matchRoundStepProg _ (fun _ _ u => u.frontier = t.frontier)
        (fun _ _ _ hu => frontier_matchRoundStep.trans hu) rfl)

private theorem runRoundStepProg_ft {X subIdx roundIdx : ℕ} {env : MinimapBaseSubEnv}
    {scheme : DynamicMatching.Scheme env.mm.uLeaf env.mm.nLeaf} {s : Memory.State}
    (hv : env.Valid X s.frontier) (hwf : Memory.WellFormed env.mm.w s)
    (hsub : subIdx < env.chooseUn) (hrnd : roundIdx < env.mm.uLeaf)
    (helem : ElemTabRep env.scan.elem s.mem) (hsch : SchemeRep env scheme s.mem)
    (hA_sub : (DynamicMatching.stateAt scheme ((Cslib.BitString.subsetEquiv env.mm.uLeaf
      env.mm.nLeaf).symm ⟨subIdx, hv.chooseUn_eq ▸ hsub⟩).val Finset.univ roundIdx).1 ⊆
      ((Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm
        ⟨subIdx, hv.chooseUn_eq ▸ hsub⟩).val)
    (A_eq : ∀ u : Fin env.mm.uLeaf, readBitsAt env.mm.streamBase (env.actOff + u.val) 1
      env.mm.w s.mem = if u ∈ (DynamicMatching.stateAt scheme ((Cslib.BitString.subsetEquiv
        env.mm.uLeaf env.mm.nLeaf).symm ⟨subIdx, hv.chooseUn_eq ▸ hsub⟩).val
        Finset.univ roundIdx).1 then 1 else 0)
    (B_eq : ∀ b : Fin env.mm.nLeaf, readBitsAt env.mm.streamBase
      (env.actOff + env.mm.uLeaf + b.val) 1 env.mm.w s.mem =
      if b ∈ (DynamicMatching.stateAt scheme ((Cslib.BitString.subsetEquiv env.mm.uLeaf
        env.mm.nLeaf).symm ⟨subIdx, hv.chooseUn_eq ▸ hsub⟩).val Finset.univ roundIdx).2
      then 1 else 0)
    (hsubA : RoundSubTabRep env subIdx (hv.chooseUn_eq ▸ hsub) scheme
      (DynamicMatching.stateAt scheme ((Cslib.BitString.subsetEquiv env.mm.uLeaf
        env.mm.nLeaf).symm ⟨subIdx, hv.chooseUn_eq ▸ hsub⟩).val Finset.univ roundIdx).1 s.mem) :
    let si : Fin (env.mm.uLeaf.choose env.mm.nLeaf) := ⟨subIdx, hv.chooseUn_eq ▸ hsub⟩
    let S := (Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm si
    let st' := DynamicMatching.stateAt scheme S.val Finset.univ (roundIdx + 1)
    Memory.FramedTriple env.mm.w s (runRoundStepProg ((env, subIdx), roundIdx))
      ((4 * (env.mm.uLeaf + env.mm.nLeaf) + 16) * env.mm.nLeaf + 12 * env.mm.nLeaf)
      env.writeRegion fun res s' =>
      res = roundIdx + 1 ∧ Memory.WellFormed env.mm.w s' ∧ s'.frontier = s.frontier ∧
      st'.1 ⊆ S.val ∧
      (∀ u : Fin env.mm.uLeaf,
        readBitsAt env.mm.streamBase (env.actOff + u.val) 1 env.mm.w s'.mem =
          if u ∈ st'.1 then 1 else 0) ∧
      (∀ b : Fin env.mm.nLeaf,
        readBitsAt env.mm.streamBase (env.actOff + env.mm.uLeaf + b.val) 1 env.mm.w s'.mem =
          if b ∈ st'.2 then 1 else 0) ∧
      RoundSubTabRep env subIdx (hv.chooseUn_eq ▸ hsub) scheme st'.1 s'.mem ∧
      RowDisjFrom env subIdx s s' := by
  intro si S st'
  obtain ⟨_, t, _, _, hhm, _, hwft, hfrt, hbuft, hsubt, hdt⟩ :=
    (matchRoundLoopProg_ft hv hwf hsub hrnd helem hsch A_eq B_eq hsubA).2.exists_eq
  have hctx := runRound_preserve_ctx hv hsub helem hsch fun o w ds _ db => hdt o w db ds
  obtain ⟨_, hrow_hi⟩ := hv.toScanValid.subTab_hi_le_tables hsub
  have hact_dt : ∀ o w, env.actOff ≤ o → o + w ≤ env.scan.actEndBit →
      readBitsAt env.mm.streamBase o w env.mm.w t.mem =
        readBitsAt env.mm.streamBase o w env.mm.w s.mem := fun o w hlo hhi => by
    dsimp only [MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep] at *
    exact hdt o w (by wram_omega [hv.act_buf_disjoint])
      (by wram_omega [hv.tables_act_disjoint, hv.mmTabBitOff_le_subTabOff, hrow_hi])
  obtain ⟨_, t', _, _, hcm, _, hwft', hfrt', hAt', hBt', hdt'⟩ :=
    (commitRoundLoopProg_ft (hfrt.symm ▸ hv) hwft hsub hctx.1 (scheme ⟨roundIdx, hrnd⟩)
      (fun u => (hact_dt _ _ (Nat.le_add_right _ _) (by
        dsimp only [MinimapBaseSubEnv.mm] at *
        wram_omega [u.isLt])).trans (A_eq u))
      (fun b => (hact_dt _ _ (by wram_omega) (by
        dsimp only [MinimapBaseSubEnv.mm] at *
        wram_omega [b.isLt])).trans (B_eq b))
      hbuft hA_sub).2.exists_eq
  unfold runRoundStepProg
  simp only [Nat.ne_of_gt hv.nLeaf_pos, ↓reduceIte]
  dsimp only [MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep] at *
  framed_walk
  have hst' : st' = DynamicMatching.roundStep (scheme ⟨roundIdx, hrnd⟩)
      (DynamicMatching.stateAt scheme S.val Finset.univ roundIdx) :=
    DynamicMatching.stateAt_succ_of_lt scheme S.val Finset.univ hrnd
  refine ⟨rfl, hwft', hfrt'.trans hfrt,
    hst'.symm ▸ (DynamicMatching.roundStep_fst _ _ _).symm ▸ (filter_subset _ _).trans hA_sub,
    hst' ▸ hAt', hst' ▸ hBt', fun u => ?_,
    fun off wid ds da db => (hdt' off wid da).trans (hdt off wid db ds)⟩
  have htab := hv.subTab_entry_in_tables hsub u.isLt
  dsimp only [MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep] at *
  rw [hdt' _ _ (by wram_omega [hv.tables_act_disjoint, htab]), hsubt u, hst']

private abbrev RunRoundLoopInv (env : MinimapBaseSubEnv) (subIdx : ℕ)
    (hsub : subIdx < env.mm.uLeaf.choose env.mm.nLeaf)
    (scheme : DynamicMatching.Scheme env.mm.uLeaf env.mm.nLeaf) (s : Memory.State)
    (k r : ℕ) (t : Memory.State) : Prop :=
  let S := (Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm ⟨subIdx, hsub⟩
  let st := DynamicMatching.stateAt scheme S.val Finset.univ k
  r = k ∧ Memory.WellFormed env.mm.w t ∧ t.frontier = s.frontier ∧ st.1 ⊆ S.val ∧
  (∀ u : Fin env.mm.uLeaf,
    readBitsAt env.mm.streamBase (env.actOff + u.val) 1 env.mm.w t.mem =
      if u ∈ st.1 then 1 else 0) ∧
  (∀ b : Fin env.mm.nLeaf,
    readBitsAt env.mm.streamBase (env.actOff + env.mm.uLeaf + b.val) 1 env.mm.w t.mem =
      if b ∈ st.2 then 1 else 0) ∧
  RoundSubTabRep env subIdx hsub scheme st.1 t.mem ∧ RowDisjFrom env subIdx s t

private theorem runRoundLoopProg_ft {X subIdx : ℕ} {env : MinimapBaseSubEnv}
    {scheme : DynamicMatching.Scheme env.mm.uLeaf env.mm.nLeaf} {s : Memory.State}
    (hv : env.Valid X s.frontier) (hwf : Memory.WellFormed env.mm.w s)
    (hsub : subIdx < env.chooseUn) (helem : ElemTabRep env.scan.elem s.mem)
    (hsch : SchemeRep env scheme s.mem)
    (A_eq : ∀ u : Fin env.mm.uLeaf, readBitsAt env.mm.streamBase (env.actOff + u.val) 1
      env.mm.w s.mem =
      if u ∈ ((Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm
        ⟨subIdx, hv.chooseUn_eq ▸ hsub⟩).val then 1 else 0)
    (B_eq : ∀ b : Fin env.mm.nLeaf, readBitsAt env.mm.streamBase
      (env.actOff + env.mm.uLeaf + b.val) 1 env.mm.w s.mem = 1)
    (hsub0 : ∀ u : Fin env.mm.uLeaf, readBitsAt env.mm.streamBase
      (env.mm.subTabOff + (subIdx * env.mm.uLeaf + u.val) * env.mm.subEntryBits)
      env.mm.subEntryBits env.mm.w s.mem = 0) :
    let si : Fin (env.mm.uLeaf.choose env.mm.nLeaf) := ⟨subIdx, hv.chooseUn_eq ▸ hsub⟩
    let S := (Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm si
    iterationSafe runRoundStepProg RunRoundStepPre env.mm.w (env, subIdx) env.mm.uLeaf 0 s ∧
    Memory.FramedTriple env.mm.w s (runRoundLoopProg (((env, subIdx), 0), env.mm.uLeaf))
      (((4 * (env.mm.uLeaf + env.mm.nLeaf) + 16) * env.mm.nLeaf + 12 * env.mm.nLeaf) *
        env.mm.uLeaf) env.writeRegion fun _ s' =>
      Memory.WellFormed env.mm.w s' ∧ s'.frontier = s.frontier ∧
      (∀ u : Fin env.mm.uLeaf,
        readBitsAt env.mm.streamBase (env.mm.subTabOff + (subIdx * env.mm.uLeaf + u.val) *
          env.mm.subEntryBits) env.mm.subEntryBits env.mm.w s'.mem =
          if hu : u ∈ S.val then
            1 + ((S.val.orderIsoOfFin S.property).symm ⟨u, hu⟩).val +
              env.mm.nLeaf * (DynamicMatching.matching scheme S.val S.property.le ⟨u, hu⟩).val
          else 0) ∧
      RowDisjFrom env subIdx s s' := by
  intro si S
  dsimp only [runRoundLoopProg]
  exact Memory.FramedTriple.iterate
    (RunRoundLoopInv env subIdx (hv.chooseUn_eq ▸ hsub) scheme s)
    ⟨rfl, hwf, rfl, by simp [DynamicMatching.stateAt_zero],
      fun u => by simp [DynamicMatching.stateAt_zero, A_eq u],
      fun b => by simp [DynamicMatching.stateAt_zero, B_eq b],
      fun u => by simp [DynamicMatching.stateAt_zero, hsub0 u],
      fun _ _ _ _ _ => rfl⟩
    (fun k hk r t ⟨hr, hwft, hfrt, hsubA, hAt, hBt, hsubt, hdisjt⟩ _ => by
      subst r
      have hv_t : env.Valid X t.frontier := hfrt.symm ▸ hv
      obtain ⟨helem_t, hsch_t⟩ := runRound_preserve_ctx hv hsub helem hsch hdisjt
      exact ⟨⟨X, rfl, hv_t, hsub, hk⟩,
        (runRoundStepProg_ft hv_t hwft hsub hk helem_t hsch_t hsubA hAt hBt hsubt).mono le_rfl
          fun _ t' ⟨hr', hwft', hfrt', hsub', hAt', hBt', hsubt', hdt'⟩ =>
            ⟨hr', hwft', hfrt'.trans hfrt, hsub', hAt', hBt', hsubt',
              fun o w ds da db => (hdt' o w ds da db).trans (hdisjt o w ds da db)⟩⟩)
    (fun _ t ⟨_, hwft, hfrt, _, _, _, hsubt, hdisjt⟩ _ =>
      have hemp : (DynamicMatching.stateAt scheme S.val Finset.univ env.mm.uLeaf).1 = ∅ :=
        DynamicMatching.stateAt_balls_eq_empty scheme (by simp [S.property])
          (by simpa [S.property] using hv.nLeaf_le_uLeaf)
      ⟨hwft, hfrt, fun u => by simpa only [S, si, hemp, Finset.sdiff_empty] using hsubt u, hdisjt⟩)

/-! ### 3. Outer `subTab` initialization loop (`initSubTabLoopProg`) -/

private def initSubRowStepProg : MinimapBaseSubEnv × ℕ → Memory.Prog ℕ
  | (env, subIdx) =>
    if env.mm.uLeaf = 0 then do
      let _ ← matchRoundLoopProg (((env, subIdx, 0), 0), 1)
      pure (subIdx + 1)
    else do
      clearSubActProg (env.scan, subIdx)
      setActBinsProg env.scan
      setActBallsProg (env.scan, subIdx)
      let _ ← runRoundLoopProg (((env, subIdx), 0), env.mm.uLeaf)
      pure (subIdx + 1)

private def InitSubRowStepPre (w : ℕ) : MinimapBaseSubEnv × ℕ → Memory.State → Prop
  | (env, subIdx), s =>
    ∃ X, env.mm.w = w ∧ env.Valid X s.frontier ∧ Memory.WellFormed w s ∧
      ElemTabRep env.scan.elem s.mem ∧ subIdx < env.chooseUn

private theorem scanSetup_ft {X subIdx : ℕ} {env : MinimapBaseSubEnv} {s : Memory.State}
    (hv : env.Valid X s.frontier) (hwf : Memory.WellFormed env.mm.w s)
    (hsub : subIdx < env.chooseUn) (helem : ElemTabRep env.scan.elem s.mem) :
    let t1 := (Memory.spec 0).clientState s (clearSubActProg (env.scan, subIdx))
    let t2 := (Memory.spec 0).clientState t1 (setActBinsProg env.scan)
    Memory.WellFormed env.mm.w t1 ∧ t1.frontier = s.frontier ∧
    Memory.WellFormed env.mm.w t2 ∧ t2.frontier = s.frontier ∧ ElemTabRep env.scan.elem t2.mem ∧
    (∀ u < env.mm.uLeaf, readBitsAt env.mm.streamBase (env.actOff + u) 1 env.mm.w t2.mem = 0) ∧
    Memory.FramedTriple env.mm.w s
      (do clearSubActProg (env.scan, subIdx); setActBinsProg env.scan
          setActBallsProg (env.scan, subIdx))
      (8 * env.mm.uLeaf + 10 * env.mm.nLeaf) env.writeRegion fun _ t3 =>
      Memory.WellFormed env.mm.w t3 ∧ t3.frontier = s.frontier ∧
      ElemTabRep env.scan.elem t3.mem ∧
      (∀ u : Fin env.mm.uLeaf, readBitsAt env.mm.streamBase (env.mm.subTabOff +
        (subIdx * env.mm.uLeaf + u.val) * env.mm.subEntryBits) env.mm.subEntryBits
        env.mm.w t3.mem = 0) ∧
      (∀ u : Fin env.mm.uLeaf, readBitsAt env.mm.streamBase (env.actOff + u.val) 1
        env.mm.w t3.mem = if u ∈ ((Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm
          ⟨subIdx, hv.chooseUn_eq ▸ hsub⟩).val then 1 else 0) ∧
      (∀ b : Fin env.mm.nLeaf, readBitsAt env.mm.streamBase
        (env.actOff + env.mm.uLeaf + b.val) 1 env.mm.w t3.mem = 1) ∧
      RowDisjFrom env subIdx s t3 := by
  have hscan_reg : env.scan.writeRegion ⊆ env.writeRegion := Set.Ico_subset_Ico_right
    (Nat.add_le_add_left (BitPackedArray.packedWords_mono
      (le_max_left env.scan.writeEndBit env.bufEndBit) le_rfl) _)
  obtain ⟨_, t1, _, ht1, hft1, _, hwf1, hfr1, hs1, ha1, hd1⟩ :=
    ((clearSubActProg_ft hv.toScanValid hwf hsub).weaken hscan_reg fun _ _ h _ => h).exists_eq
  obtain ⟨_, t2, _, ht2, hft2, _, hwf2, hfr2, hb2, hd2⟩ :=
    ((setActBinsProg_ft (hfr1.symm ▸ hv.toScanValid) hwf1).weaken hscan_reg
      fun _ _ h _ => h).exists_eq
  obtain ⟨_, hrow_hi⟩ := hv.toScanValid.subTab_hi_le_tables hsub
  have helem2 : ElemTabRep env.scan.elem t2.mem :=
    preserve_elem_of_disj hv helem fun o w hlo hhi => by
    have hte := hv.tables_elem_disjoint
    dsimp only [MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep] at *
    exact (hd2 o w (by wram_omega [hv.elem_act_disjoint])).trans
      (hd1 o w (by wram_omega [hte, hv.mmTabBitOff_le_subTabOff, hrow_hi])
        (by wram_omega [hv.elem_act_disjoint]))
  have ha2_z : ∀ u < env.mm.uLeaf,
      readBitsAt env.mm.streamBase (env.actOff + u) 1 env.mm.w t2.mem = 0 := fun u hu => by
    dsimp only [MinimapBaseSubEnv.mm] at *
    exact (hd2 _ _ (Or.inl (by wram_omega))).trans (ha1 u hu)
  obtain ⟨_, t3, _, _, hft3, _, hwf3, hfr3, ha3, hd3⟩ :=
    ((setActBallsProg_ft (hfr2.symm ▸ hfr1.symm ▸ hv.toScanValid) hwf2 hsub helem2 ha2_z).weaken
      hscan_reg fun _ _ h _ => h).exists_eq
  subst ht1 ht2
  dsimp only [MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep] at *
  refine ⟨hwf1, hfr1, hwf2, hfr2.trans hfr1, helem2, ha2_z, ?_⟩
  framed_walk
  refine ⟨hwf3, hfr3.trans (hfr2.trans hfr1),
    preserve_elem_of_disj hv helem2 fun o w hlo hhi =>
      hd3 o w (by wram_omega [hv.elem_act_disjoint]),
    fun u => ?_, ha3,
    fun b => (hd3 _ _ (Or.inr (by wram_omega))).trans (hb2 b.val b.isLt),
    fun o w ds da _ => (hd3 o w (by wram_omega)).trans
      ((hd2 o w (by wram_omega)).trans (hd1 o w ds (by wram_omega)))⟩
  have htab := hv.subTab_entry_in_tables hsub u.isLt
  dsimp only [MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep] at *
  exact (hd3 _ _ (by wram_omega [hv.tables_act_disjoint, htab])).trans
    ((hd2 _ _ (by wram_omega [hv.tables_act_disjoint, htab])).trans (hs1 u.val u.isLt))

private theorem realizes_initSubRowStep :
    Realizes .exact initSubRowStepProg WordEncoding.encode WordEncoding.encode
      InitSubRowStepPre (fun _ _ => 0) := by
  realize [realizes_matchRoundLoop, realizes_clearSubAct, realizes_setActBins,
    realizes_setActBalls, realizes_runRoundLoop] cases ⟨env, subIdx⟩
  all_goals
    obtain ⟨X, hew, hv, hwf, helem, hsub⟩ := h
    subst hew
    dsimp only [MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep] at *
    obtain ⟨hwf1, hfr1, hwf2, hfr2, helem2, ha2_z, hft3⟩ := scanSetup_ft hv hwf hsub helem
    obtain ⟨_, _, _, _, hfr3, _⟩ := framedTriple_iff_realization.mp hft3
    simp only [client_simps] at hfr3
    first
    | exact ⟨X, rfl, hv.toScanValid, hwf, hsub⟩
    | exact ⟨X, rfl, hfr1.symm ▸ hv.toScanValid, hwf1⟩
    | exact ⟨X, rfl, hfr2.symm ▸ hv.toScanValid, hwf2, hsub, helem2, ha2_z⟩
    | exact iterationSafe_of_invariant (fun k a t => a = k ∧ env.Valid X t.frontier)
        ⟨rfl, hfr3.symm ▸ hv⟩ fun _ hk _ t ⟨heq, hvt⟩ => by
          subst heq
          exact ⟨⟨X, rfl, hvt, hsub, hk⟩,
            by dsimp only [runRoundStepProg]; split_ifs <;> simp only [client_simps],
            frontier_runRoundStep.symm ▸ hvt⟩
    | wram_omega [hv.two_mul_nLeaf_le_uLeaf, hv.nLeaf_pos, hv.uLeaf_add_nLeaf_lt_pow,
        hv.chooseUn_lt_pow_w]

private theorem memoryCost_initSubRowStep_pos (x : MinimapBaseSubEnv × ℕ) (s : Memory.State) :
    1 ≤ memoryCost (initSubRowStepProg x) s := by
  rcases x with ⟨env, subIdx⟩
  dsimp only [initSubRowStepProg]
  split_ifs with h0
  · have := memoryCost_matchRoundStep_pos (env, subIdx, 0) 0 s
    prog_cost [matchRoundLoopProg, iterate]
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h0
    have := memoryCost_runRoundStep_pos ((env, subIdx), 0)
      ((Memory.spec 0).clientState ((Memory.spec 0).clientState
        ((Memory.spec 0).clientState s (clearSubActProg (env.scan, subIdx)))
        (setActBinsProg env.scan)) (setActBallsProg (env.scan, subIdx)))
    prog_cost [runRoundLoopProg, hk, iterate]

private def initSubTabLoopProg : (MinimapBaseSubEnv × ℕ) × ℕ → Memory.Prog ℕ
  | ((env, st₀), fuel) => iterate initSubRowStepProg env fuel st₀

private theorem realizes_initSubTabLoop :
    Realizes .exact initSubTabLoopProg WordEncoding.encode WordEncoding.encode
      (fun w ((env, st₀), fuel) s =>
        iterationSafe initSubRowStepProg InitSubRowStepPre w env fuel st₀ s)
      (fun _ _ => 0) :=
  Realizes.iterate₀ WordEncoding.encode WordEncoding.encode realizes_initSubRowStep
    memoryCost_initSubRowStep_pos

private theorem initSubRowStepProg_ft {X subIdx : ℕ} {env : MinimapBaseSubEnv}
    {scheme : DynamicMatching.Scheme env.mm.uLeaf env.mm.nLeaf} {s : Memory.State}
    (hv : env.Valid X s.frontier) (hwf : Memory.WellFormed env.mm.w s)
    (hsub : subIdx < env.chooseUn) (helem : ElemTabRep env.scan.elem s.mem)
    (hsch : SchemeRep env scheme s.mem) :
    let si : Fin (env.mm.uLeaf.choose env.mm.nLeaf) := ⟨subIdx, hv.chooseUn_eq ▸ hsub⟩
    let S := (Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm si
    Memory.FramedTriple env.mm.w s (initSubRowStepProg (env, subIdx))
      (8 * env.mm.uLeaf + 10 * env.mm.nLeaf +
        ((4 * (env.mm.uLeaf + env.mm.nLeaf) + 16) * env.mm.nLeaf + 12 * env.mm.nLeaf) *
          env.mm.uLeaf)
      env.writeRegion fun res s' =>
      res = subIdx + 1 ∧ Memory.WellFormed env.mm.w s' ∧ s'.frontier = s.frontier ∧
      (∀ u : Fin env.mm.uLeaf,
        readBitsAt env.mm.streamBase (env.mm.subTabOff + (subIdx * env.mm.uLeaf + u.val) *
          env.mm.subEntryBits) env.mm.subEntryBits env.mm.w s'.mem =
          if hu : u ∈ S.val then
            1 + ((S.val.orderIsoOfFin S.property).symm ⟨u, hu⟩).val +
              env.mm.nLeaf * (DynamicMatching.matching scheme S.val S.property.le ⟨u, hu⟩).val
          else 0) ∧
      RowDisjFrom env subIdx s s' := by
  intro si S
  obtain ⟨_, _, _, _, _, _, hft_scan⟩ := scanSetup_ft hv hwf hsub helem
  obtain ⟨_, t3, _, _, hft3, _, hwf3, hfr3, helem3, hsub3, ha3, hb3, hd13⟩ := hft_scan.exists_eq
  obtain ⟨_, t4, _, _, hft4, _, hwf4, hfr4, hsub4, hd4⟩ :=
    (runRoundLoopProg_ft (hfr3.symm ▸ hv) hwf3 hsub helem3
      (runRound_preserve_ctx hv hsub helem hsch hd13).2 ha3 hb3 hsub3).2.exists_eq
  dsimp only [MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep] at *
  have hu0 : env.scan.elem.base.ctx.env.uLeaf ≠ 0 := by
    wram_omega [hv.nLeaf_pos, hv.two_mul_nLeaf_le_uLeaf]
  rw [show initSubRowStepProg (env, subIdx) =
      (do clearSubActProg (env.scan, subIdx); setActBinsProg env.scan
          setActBallsProg (env.scan, subIdx)) >>= fun _ =>
        runRoundLoopProg (((env, subIdx), 0), env.mm.uLeaf) >>= fun _ => pure (subIdx + 1) by
    simp only [initSubRowStepProg, MinimapBaseSubEnv.mm, hu0, ↓reduceIte, bind_assoc]]
  framed_walk
  exact ⟨rfl, hwf4, hfr4.trans hfr3, hsub4, fun o w ds da db =>
    (hd4 o w ds da db).trans (hd13 o w ds da db)⟩

private abbrev AllRowsDisjFrom (env : MinimapBaseSubEnv) (s t : Memory.State) : Prop :=
  ∀ off width,
    (off + width ≤ env.mm.subTabOff ∨ mmLookupEndOff env.mm ≤ off) →
    (off + width ≤ env.actOff ∨ env.scan.actEndBit ≤ off) →
    (off + width ≤ env.bufOff ∨ env.bufEndBit ≤ off) →
    readBitsAt env.mm.streamBase off width env.mm.w t.mem =
      readBitsAt env.mm.streamBase off width env.mm.w s.mem

private theorem initSubTabLoopProg_ft {X : ℕ} {env : MinimapBaseSubEnv}
    {scheme : DynamicMatching.Scheme env.mm.uLeaf env.mm.nLeaf} {s : Memory.State}
    (hv : env.Valid X s.frontier) (hwf : Memory.WellFormed env.mm.w s)
    (helem : ElemTabRep env.scan.elem s.mem) (hsch : SchemeRep env scheme s.mem) :
    Memory.FramedTriple env.mm.w s (initSubTabLoopProg ((env, 0), env.chooseUn))
      ((8 * env.mm.uLeaf + 10 * env.mm.nLeaf +
        ((4 * (env.mm.uLeaf + env.mm.nLeaf) + 16) * env.mm.nLeaf + 12 * env.mm.nLeaf) *
          env.mm.uLeaf) * env.chooseUn)
      env.writeRegion fun _ s' =>
      Memory.WellFormed env.mm.w s' ∧ s'.frontier = s.frontier ∧
      (∀ (si : Fin (env.mm.uLeaf.choose env.mm.nLeaf)) (u : Fin env.mm.uLeaf),
        let S := (Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm si
        readBitsAt env.mm.streamBase (env.mm.subTabOff + (si.val * env.mm.uLeaf + u.val) *
          env.mm.subEntryBits) env.mm.subEntryBits env.mm.w s'.mem =
          if hu : u ∈ S.val then
            1 + ((S.val.orderIsoOfFin S.property).symm ⟨u, hu⟩).val +
              env.mm.nLeaf * (DynamicMatching.matching scheme S.val S.property.le ⟨u, hu⟩).val
          else 0) ∧
      AllRowsDisjFrom env s s' := by
  dsimp only [initSubTabLoopProg]
  exact (Memory.FramedTriple.iterate (safe := InitSubRowStepPre)
    (fun k subIdx t => subIdx = k ∧ Memory.WellFormed env.mm.w t ∧ t.frontier = s.frontier ∧
      (∀ (si : Fin (env.mm.uLeaf.choose env.mm.nLeaf)), si.val < k → ∀ u : Fin env.mm.uLeaf,
        let S := (Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm si
        readBitsAt env.mm.streamBase (env.mm.subTabOff + (si.val * env.mm.uLeaf + u.val) *
          env.mm.subEntryBits) env.mm.subEntryBits env.mm.w t.mem =
          if hu : u ∈ S.val then 1 + ((S.val.orderIsoOfFin S.property).symm ⟨u, hu⟩).val +
            env.mm.nLeaf * (DynamicMatching.matching scheme S.val S.property.le ⟨u, hu⟩).val
          else 0) ∧ AllRowsDisjFrom env s t)
    ⟨rfl, hwf, rfl, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ _ _ => rfl⟩
    (fun k hk subIdx t ⟨hsi, hwft, hfrt, hsubt, hdisjt⟩ _ => by
      subst subIdx
      dsimp only [MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep] at *
      have hv_t : env.Valid X t.frontier := hfrt.symm ▸ hv
      obtain ⟨helem_t, hsch_t⟩ := preserve_ctx_of_disj hv helem hsch fun o w dt da db =>
        hdisjt o w (by wram_omega [hv.mmTabBitOff_le_subTabOff]) da db
      refine ⟨⟨X, rfl, hv_t, hwft, helem_t, hk⟩,
        (initSubRowStepProg_ft hv_t hwft hk helem_t hsch_t).mono le_rfl
          fun _ t' ⟨hr', hwft', hfrt', hrow', hdt'⟩ => ⟨hr', hwft', hfrt'.trans hfrt,
            fun si hsi u => ?_, fun o w ds da db => ?_⟩⟩
      · rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hsi) with heq | hlt
        · exact (Fin.ext heq : si = ⟨k, hv.chooseUn_eq ▸ hk⟩) ▸ hrow' u
        · have ⟨htb, htab⟩ : _ ∧ _ := ⟨hv.tables_buf_disjoint,
            hv.subTab_entry_in_tables (Nat.lt_of_lt_of_eq si.isLt hv.chooseUn_eq.symm) u.isLt⟩
          dsimp only [RowDisjFrom, MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep] at *
          have h1 := StrideOmega.mul_add_le_of_lt (s := env.scan.elem.base.ctx.env.subEntryBits)
            (show si.val * env.scan.elem.base.ctx.env.uLeaf + u.val <
              k * env.scan.elem.base.ctx.env.uLeaf by stride_omega [u.isLt])
          exact (hdt' _ _ (Or.inl (by wram_omega [h1]))
            (by wram_omega [hv.tables_act_disjoint, htab])
            (by wram_omega [htb, htab])).trans (hsubt si hlt u)
      · dsimp only [RowDisjFrom, MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep,
          MinimapBaseSubEnv.chooseUn] at *
        have hkl := Nat.mul_le_mul_right env.scan.elem.base.ctx.env.subEntryBits
          (Nat.mul_le_mul_right env.scan.elem.base.ctx.env.uLeaf
            (Nat.add_one_le_of_lt (Nat.lt_of_lt_of_eq hk hv.chooseUn_eq)))
        exact (hdt' o w (by wram_omega [hv.subTabOff_eq, hkl]) da db).trans
          (hdisjt o w ds da db))
    (fun _ t ⟨_, hwft, hfrt, hsubt, hdisjt⟩ _ =>
      ⟨hwft, hfrt, fun si u => hsubt si (Nat.lt_of_lt_of_eq si.isLt hv.chooseUn_eq.symm) u,
        hdisjt⟩)).2

/-! ### 4. Top-level base subtables initialization (`initBaseSubtablesGenProg`) -/

/-- Worst-case deterministic memory cost upper bound for `initBaseSubtablesGenProg`. -/
@[expose] def initBaseSubtablesCost (uLeaf nLeaf chooseUn : ℕ) : ℕ :=
  initPowKCost nLeaf + initChooseCost uLeaf nLeaf + initElemCost uLeaf chooseUn +
    (8 * uLeaf + 10 * nLeaf +
      ((4 * (uLeaf + nLeaf) + 16) * nLeaf + 12 * nLeaf) * uLeaf) * chooseUn

/-- Word-RAM program initializing `powK`, persistent `chooseTab`, scratch `elemTab`, and lookup
`subTab`. -/
def initBaseSubtablesGenProg (env : MinimapBaseSubEnv) : Memory.Prog Unit := do
  initPowKProg env.scan.elem.base
  initChooseProg env.scan.elem.base
  initElemProg env.scan.elem
  let _ ← initSubTabLoopProg ((env, 0), env.chooseUn)
  pure ()

/-- Safety precondition for `initBaseSubtablesGenProg` at machine word width `w`. -/
@[expose] def InitBaseSubtablesPre (w : ℕ) (env : MinimapBaseSubEnv) (s : Memory.State) : Prop :=
  ∃ X, env.mm.w = w ∧ env.Valid X s.frontier ∧ Memory.WellFormed w s

private theorem clientState_runRoundStep_wf_elem {X subIdx : ℕ} {env : MinimapBaseSubEnv}
    {s : Memory.State} (hv : env.Valid X s.frontier) (hsub : subIdx < env.chooseUn) :
    ∀ roundIdx u,
      (u.frontier = s.frontier ∧ Memory.WellFormed env.mm.w u ∧ ElemTabRep env.scan.elem u.mem) →
      let t := (Memory.spec 0).clientState u (runRoundStepProg ((env, subIdx), roundIdx))
      t.frontier = s.frontier ∧ Memory.WellFormed env.mm.w t ∧ ElemTabRep env.scan.elem t.mem := by
  intro roundIdx u hu
  let Inv : ℕ → Memory.State → Prop := fun _ t =>
    t.frontier = s.frontier ∧ Memory.WellFormed env.mm.w t ∧ ElemTabRep env.scan.elem t.mem
  simp only [runRoundStepProg, Nat.ne_of_gt hv.nLeaf_pos, ↓reduceIte, client_simps,
    matchRoundLoopProg, commitRoundLoopProg]
  exact (iterate_nat_inv commitRoundStepProg (env, subIdx) env.mm.nLeaf Inv
    (fun _ _ t ⟨hft, hwt, het⟩ => ⟨clientResult_commitRoundStep _ _ _,
      frontier_commitRoundStep.trans hft,
      clientState_commitRoundStep_wf_elem (hft.symm ▸ hv) hwt het⟩)
    _ (iterate_nat_inv matchRoundStepProg (env, subIdx, roundIdx) env.mm.nLeaf Inv
      (fun _ hk t ⟨hft, hwt, het⟩ => ⟨clientResult_matchRoundStep _ _ _,
        frontier_matchRoundStep.trans hft,
        clientState_matchRoundStep_wf_elem (hft.symm ▸ hv) hwt hsub hk het⟩)
      u hu).2).2

private theorem clientState_initSubRowStep_wf_elem {X subIdx : ℕ} {env : MinimapBaseSubEnv}
    {s : Memory.State} (hv : env.Valid X s.frontier) (hwf : Memory.WellFormed env.mm.w s)
    (hsub : subIdx < env.chooseUn) (helem : ElemTabRep env.scan.elem s.mem) :
    let t := (Memory.spec 0).clientState s (initSubRowStepProg (env, subIdx))
    t.frontier = s.frontier ∧ Memory.WellFormed env.mm.w t ∧ ElemTabRep env.scan.elem t.mem := by
  dsimp only [MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep] at *
  have hu0 : env.scan.elem.base.ctx.env.uLeaf ≠ 0 := by
    wram_omega [hv.nLeaf_pos, hv.two_mul_nLeaf_le_uLeaf]
  obtain ⟨_, _, _, _, _, _, hft3⟩ := scanSetup_ft hv hwf hsub helem
  obtain ⟨_, _, _, hwf3, hfr3, helem3, _⟩ := framedTriple_iff_realization.mp hft3
  simp only [client_simps] at hwf3 hfr3 helem3
  simp only [initSubRowStepProg, MinimapBaseSubEnv.mm, hu0, ↓reduceIte, client_simps,
    runRoundLoopProg]
  exact (iterate_nat_inv runRoundStepProg (env, subIdx) env.mm.uLeaf
    (fun _ t => t.frontier = s.frontier ∧ Memory.WellFormed env.mm.w t ∧
      ElemTabRep env.scan.elem t.mem)
    (fun _ _ t ht =>
      ⟨by
        dsimp only [runRoundStepProg]
        split_ifs <;> simp only [client_simps],
      clientState_runRoundStep_wf_elem hv hsub _ t ht⟩)
    _ ⟨hfr3, hwf3, helem3⟩).2

/-- Uniform `Realizes .exact` certificate for `initBaseSubtablesGenProg`. -/
theorem realizes_initBaseSubtablesGen :
    Realizes .exact initBaseSubtablesGenProg WordEncoding.encode WordEncoding.encode
      InitBaseSubtablesPre (fun _ _ => 0) := by
  realize [realizes_initPowK, realizes_initChoose, realizes_initElem, realizes_initSubTabLoop]
  all_goals
    obtain ⟨X, hew, hv, hwf⟩ := h
    subst hew
    obtain ⟨_, _, _, hwf1, hfr1, _⟩ :=
      framedTriple_iff_realization.mp (initPowKProg_framedTriple hv.toInitValid hwf)
    obtain ⟨_, _, _, hwf2, hfr2, hch2, _⟩ := framedTriple_iff_realization.mp
      (initChooseProg_framedTriple (hfr1.symm ▸ hv.toInitValid) hwf1)
    obtain ⟨_, _, _, hwf3, hfr3, _, helem3, _⟩ := framedTriple_iff_realization.mp
      (initElemProg_framedTriple (hfr2.symm ▸ hfr1.symm ▸ hv.toElemValid) hwf2 hch2)
    first
    | exact ⟨X, rfl, hv.toInitValid, hwf⟩
    | exact ⟨X, rfl, hfr1.symm ▸ hv.toInitValid, hwf1⟩
    | exact ⟨X, rfl, hfr2.symm ▸ hfr1.symm ▸ hv.toElemValid, hwf2, hch2⟩
    | exact iterationSafe_of_invariant
        (fun k a t => a = k ∧ d.Valid X t.frontier ∧ Memory.WellFormed d.mm.w t ∧
          ElemTabRep d.scan.elem t.mem)
        ⟨rfl, (hfr3.trans (hfr2.trans hfr1)).symm ▸ hv, hwf3, helem3⟩
        fun _ hk _ t ⟨heq, hvt, hwft, helemt⟩ => by
          subst heq
          have hst := clientState_initSubRowStep_wf_elem hvt hwft hk helemt
          exact ⟨⟨X, rfl, hvt, hwft, helemt, hk⟩,
            by
              dsimp only [initSubRowStepProg]
              split_ifs <;> simp only [client_simps],
            hst.1.symm ▸ hvt, hst.2⟩

private theorem preserve_pow_of {X fr : ℕ} {env : MinimapBaseSubEnv} {s t : Memory.State}
    (hv : env.Valid X fr)
    (hd : ∀ off width, env.scan.elem.base.ctx.env.mmTabBitOff ≤ off →
      off + width ≤ env.scan.elem.base.ctx.env.subTabOff →
      readBitsAt env.mm.streamBase off width env.mm.w t.mem =
        readBitsAt env.mm.streamBase off width env.mm.w s.mem)
    (hpow : ∀ r ≤ env.mm.nLeaf, readBitsAt env.mm.streamBase
      (env.mm.mmTabBitOff + r * env.mm.hdrBits) env.mm.hdrBits env.mm.w s.mem =
      env.mm.spillRadix ^ r) :
    ∀ r ≤ env.mm.nLeaf, readBitsAt env.mm.streamBase
      (env.mm.mmTabBitOff + r * env.mm.hdrBits) env.mm.hdrBits env.mm.w t.mem =
      env.mm.spillRadix ^ r := fun r hr => by
  dsimp only [MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep] at *
  have hmul := StrideOmega.mul_add_le_of_lt (s := env.scan.elem.base.ctx.env.hdrBits)
    (Nat.lt_add_one_of_le hr)
  exact (hd _ _ (Nat.le_add_right _ _) (by wram_omega [hv.subTabOff_eq, hmul])).trans (hpow r hr)

/-- `Memory.FramedTriple` specification for `initBaseSubtablesGenProg`, establishing
`MinimapTablesRep`, `ChooseTabRep`, `ElemTabRep`, and `schemeSlice` preservation within
`initBaseSubtablesCost` and `env.writeRegion`. -/
theorem initBaseSubtablesGenProg_ft {X : ℕ} {env : MinimapBaseSubEnv}
    {scheme : DynamicMatching.Scheme env.mm.uLeaf env.mm.nLeaf} {s : Memory.State}
    (hv : env.Valid X s.frontier) (hwf : Memory.WellFormed env.mm.w s)
    (hsch : ∀ i : Fin env.mm.uLeaf, IsPermSlice env.mm.streamBase
      (env.schemeOff + i.val * ((env.mm.uLeaf + env.mm.nLeaf) * (env.idBits + 1)))
      (env.idBits + 1) env.mm.w (env.mm.uLeaf + env.mm.nLeaf) (scheme i) s.mem) :
    Memory.FramedTriple env.mm.w s (initBaseSubtablesGenProg env)
      (initBaseSubtablesCost env.mm.uLeaf env.mm.nLeaf env.chooseUn) env.writeRegion fun _ s' =>
      Memory.WellFormed env.mm.w s' ∧ s'.frontier = s.frontier ∧
      MinimapTablesRep env.mm X scheme s'.mem ∧
      ChooseTabRep env.mm env.rep env.scan.elem.base.chooseOff s'.mem ∧
      ElemTabRep env.scan.elem s'.mem ∧
      (∀ i : Fin env.mm.uLeaf, IsPermSlice env.mm.streamBase
        (env.schemeOff + i.val * ((env.mm.uLeaf + env.mm.nLeaf) * (env.idBits + 1)))
        (env.idBits + 1) env.mm.w (env.mm.uLeaf + env.mm.nLeaf) (scheme i) s'.mem) := by
  dsimp only [MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep] at *
  have hreg1 : env.scan.elem.base.writeRegion ⊆ env.writeRegion := Set.Ico_subset_Ico_right <|
    Nat.add_le_add_left (BitPackedArray.packedWords_mono (by wram_omega) le_rfl) _
  have hreg2 : env.scan.elem.writeRegion ⊆ env.writeRegion := Set.Ico_subset_Ico_right <|
    Nat.add_le_add_left (BitPackedArray.packedWords_mono (by wram_omega) le_rfl) _
  obtain ⟨_, t1, _, _, hft1, _, hwf1, hfr1, hpow1, hd1⟩ :=
    ((initPowKProg_framedTriple hv.toInitValid hwf).weaken hreg1 fun _ _ h _ => h).exists_eq
  obtain ⟨_, t2, _, _, hft2, _, hwf2, hfr2, hch2, hd2⟩ :=
    ((initChooseProg_framedTriple (hfr1.symm ▸ hv.toInitValid) hwf1).weaken hreg1
      fun _ _ h _ => h).exists_eq
  have hpow2 := preserve_pow_of hv
    (fun o w _ _ => hd2 o w (by wram_omega [hv.tables_choose_disjoint, hv.subTabOff_eq])) hpow1
  obtain ⟨_, t3, _, _, hft3, _, hwf3, hfr3, hch3, helem3, hd3⟩ :=
    ((initElemProg_framedTriple (hfr2.symm ▸ hfr1.symm ▸ hv.toElemValid) hwf2 hch2).weaken hreg2
      fun _ _ h _ => h).exists_eq
  have hpow3 := preserve_pow_of hv
    (fun o w _ _ => hd3 o w (by wram_omega [hv.pow_elem_disjoint, hv.subTabOff_eq])) hpow2
  have hsch3 : SchemeRep env scheme t3.mem := env.preserve_scheme_of_disj hsch fun o w _ _ => by
    have hst := hv.scheme_tables_disjoint
    dsimp only [MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep] at *
    exact (hd3 o w (by wram_omega [hv.scheme_elem_disjoint])).trans
      ((hd2 o w (by wram_omega [hv.scheme_choose_disjoint])).trans (hd1 o w (by wram_omega [hst])))
  obtain ⟨_, t4, _, _, hft4, _, hwf4, hfr4, hsub4, hd4⟩ :=
    (initSubTabLoopProg_ft (hfr3.symm ▸ hfr2.symm ▸ hfr1.symm ▸ hv) hwf3 helem3 hsch3).exists_eq
  unfold initBaseSubtablesGenProg initBaseSubtablesCost
  have htb := hv.tables_buf_disjoint
  dsimp only [MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep, MinimapBaseSubEnv.chooseUn] at *
  framed_walk
  obtain ⟨helem4, hsch4⟩ := preserve_ctx_of_disj hv helem3 hsch3 fun o w dt da db =>
    hd4 o w (by wram_omega [hv.mmTabBitOff_le_subTabOff]) da db
  dsimp only [AllRowsDisjFrom, MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep] at hd4 ⊢
  refine ⟨hwf4, hfr4.trans (hfr3.trans (hfr2.trans hfr1)),
    ⟨⟨hv.nLeaf_pos, hv.nLeaf_le_uLeaf, hv.spillRadix_eq, hv.spillRadix_pos, hv.hdrUniv_le_pow,
      hv.hdrBits_le_w, hv.subEntryBits_le_w, hv.subTabOff_eq⟩,
      preserve_pow_of hv (fun o w _ h2 => hd4 o w (Or.inl h2)
        (by wram_omega [hv.tables_act_disjoint, hv.subTabOff_eq])
        (by wram_omega [htb, hv.subTabOff_eq])) hpow3, hsub4⟩,
    ⟨fun m hm j hj => ?_⟩, helem4, hsch4⟩
  have hmul3 := StrideOmega.mul_add_le_of_lt (s := env.scan.elem.base.ctx.layout.subBits)
    (show m * (env.scan.elem.base.ctx.env.nLeaf + 1) + j <
      (env.scan.elem.base.ctx.env.uLeaf + 1) * (env.scan.elem.base.ctx.env.nLeaf + 1) by
      stride_omega)
  exact (hd4 _ _ (by wram_omega [hv.tables_choose_disjoint, hv.subTabOff_eq, hmul3])
    (by wram_omega [hv.choose_act_disjoint, hmul3])
    (by wram_omega [hv.choose_buf_disjoint, hmul3])).trans (hch3.choose_eq m hm j hj)

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy

end
