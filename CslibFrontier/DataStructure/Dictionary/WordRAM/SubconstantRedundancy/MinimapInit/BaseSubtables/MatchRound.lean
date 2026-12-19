/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.MinimapInit.BaseSubtables.Env
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.StrideOmega
import CslibFrontier.Tactic.ValidProg
import CslibFrontier.Tactic.WramOmega

/-!
# Shared `Minimap` Per-Subset Single-Round Ball-Matching Loop on the Word RAM

Stage 4b matching loop (`matchRoundStepProg`, `matchRoundLoopProg`) over `MinimapBaseSubEnv`:
matching active balls in round `roundIdx` into `subTab[subIdx]` and scratch buffer `bufTab`
toward `#5349` ([LiLiangYuZhou2024, Section 3.4 and Lemma 3.7],
[arXiv:2310.20536v1](https://arxiv.org/abs/2310.20536v1)).

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.matchRoundStepProg`,
  `MatchRoundStepPre`, `matchRoundLoopProg`: single-round ball-matching step and bounded loop.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.realizes_matchRoundLoop`,
  `matchRoundLoopProg_ft`, `frontier_matchRoundStep`, `memoryCost_matchRoundStep_pos`,
  `clientResult_matchRoundStep`, `clientState_matchRoundStep_wf_elem`.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure Cslib.DataStructure.Memory
open BitPackedArray Bitstream LeafMinimap LeafMinimapReplace SchemeSampler Cslib.Tactic Finset

attribute [local wram_arith] MinimapBaseSubEnv.bufEndBit MinimapScanEnv.actEndBit
  DisjointIntervals MinimapBaseSubEnv.actOff MinimapBaseSubEnv.bufOff

private abbrev SchemeRep (env : MinimapBaseSubEnv)
    (scheme : DynamicMatching.Scheme env.mm.uLeaf env.mm.nLeaf) (mem : ℕ → ℕ) : Prop :=
  ∀ i : Fin env.mm.uLeaf, IsPermSlice env.mm.streamBase (env.schemeOff +
    i.val * ((env.mm.uLeaf + env.mm.nLeaf) * (env.idBits + 1))) (env.idBits + 1) env.mm.w
    (env.mm.uLeaf + env.mm.nLeaf) (scheme i) mem

private abbrev ActARep (env : MinimapBaseSubEnv) (A : Finset (Fin env.mm.uLeaf))
    (mem : ℕ → ℕ) : Prop :=
  ∀ u : Fin env.mm.uLeaf, readBitsAt env.mm.streamBase (env.actOff + u.val) 1 env.mm.w mem =
    if u ∈ A then 1 else 0

private abbrev ActBRep (env : MinimapBaseSubEnv) (B : Finset (Fin env.mm.nLeaf))
    (mem : ℕ → ℕ) : Prop :=
  ∀ b : Fin env.mm.nLeaf, readBitsAt env.mm.streamBase (env.actOff + env.mm.uLeaf + b.val) 1
    env.mm.w mem = if b ∈ B then 1 else 0

private theorem buf_entry_hi {env : MinimapBaseSubEnv} {r : ℕ} (hr : r < env.mm.nLeaf) :
    env.bufOff + r * env.rep.slotBits + env.rep.slotBits ≤ env.bufEndBit := by
  dsimp only [MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep] at *
  stride_omega

private def matchRoundWriteProg : ((MinimapBaseSubEnv × ℕ) × (ℕ × ℕ)) × ℕ → Memory.Prog ℕ
  | (((env, subIdx), (r, a)), nextZ) =>
    if env.mm.uLeaf ≤ nextZ ∧ nextZ < env.mm.uLeaf + env.mm.nLeaf then do
      writeBitsAtGenProg (⟨env.mm.streamBase, env.mm.subTabOff +
        (subIdx * env.mm.uLeaf + a) * env.mm.subEntryBits, env.mm.subEntryBits, env.mm.w⟩,
        1 + r + env.mm.nLeaf * (nextZ - env.mm.uLeaf))
      writeBitsAtGenProg (⟨env.mm.streamBase, env.bufOff + r * env.rep.slotBits,
        env.rep.slotBits, env.mm.w⟩, 1 + (nextZ - env.mm.uLeaf))
      pure (r + 1)
    else do
      writeBitsAtGenProg (⟨env.mm.streamBase, env.bufOff + r * env.rep.slotBits,
        env.rep.slotBits, env.mm.w⟩, 0)
      pure (r + 1)

private def MatchRoundWritePre (w : ℕ) :
    ((MinimapBaseSubEnv × ℕ) × (ℕ × ℕ)) × ℕ → Memory.State → Prop
  | (((env, subIdx), (r, a)), _), s =>
    ∃ X, env.mm.w = w ∧ env.Valid X s.frontier ∧ subIdx < env.chooseUn ∧
      r < env.mm.nLeaf ∧ a < env.mm.uLeaf

private theorem matchRoundStep_val_lt {X : ℕ} {env : MinimapBaseSubEnv} {fr r b : ℕ}
    (hv : env.Valid X fr) (hr : r < env.mm.nLeaf) (hb : b < env.mm.nLeaf) :
    1 + r + env.mm.nLeaf * b < 2 ^ env.mm.w :=
  (by nlinarith : 1 + r + env.mm.nLeaf * b ≤ env.mm.nLeaf * env.mm.nLeaf).trans_lt
    (hv.subEntry_lt_pow.trans_le (Nat.pow_le_pow_right two_pos hv.subEntryBits_le_w))

private theorem realizes_matchRoundWrite :
    Realizes .exact matchRoundWriteProg WordEncoding.encode WordEncoding.encode
      MatchRoundWritePre (fun _ _ => 0) := by
  realize [realizes_writeBitsAtGen]
  all_goals
    clear hwords
    rcases d with ⟨⟨⟨env, subIdx⟩, r, a⟩, nextZ⟩
    obtain ⟨X, hew, hv, hsub, hr, ha⟩ := h
    subst hew
    obtain ⟨_, h0w, _, _, _, _, _, _, h2sb, hsb_w, _, _, _, _, _, _⟩ := hv.roundFacts
    have hst_bd := (hv.subTab_entry_lt hsub ha).trans_le env.writeEndBit_le_endBit
    have hbuf_bd := (hv.buf_entry_lt hr).trans_le env.writeEndBit_le_endBit
    have := Nat.le_mul_of_pos_right (subIdx * env.mm.uLeaf + a) hv.toScanValid.subEntryBits_pos
    have := Nat.le_mul_of_pos_right r (Nat.lt_of_lt_of_le Nat.zero_lt_two h2sb)
    have hlt_pow := hv.two_nLeaf_lt_slotBits.trans_le (Nat.pow_le_pow_right two_pos hsb_w)
    try rw [clientState_writeBitsAtGenProg] at *
    first
      | exact hv.bitAccessPre hv.subEntryBits_le_w hst_bd
      | exact hv.bitAccessPre hsb_w hbuf_bd
      | (dsimp only [Fits, MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep,
          MinimapBaseSubEnv.bufOff] at *
         omega)
      | (have hval := matchRoundStep_val_lt (b := nextZ - env.mm.uLeaf) hv hr (by
           dsimp only [MinimapBaseSubEnv.mm] at *
           omega)
         dsimp only [Fits, MinimapBaseSubEnv.mm] at hval ⊢
         omega)

/-- Word-RAM step matching active ball `r` of subset `subIdx` in round `roundIdx`, writing
`1 + r + n' * b` into `subTab[subIdx * U' + a]` and `1 + b` (or `0` if unmatched) into `buf[r]`. -/
def matchRoundStepProg : (MinimapBaseSubEnv × (ℕ × ℕ)) × ℕ → Memory.Prog ℕ
  | ((env, subIdx, roundIdx), r) => do
    let a ← readBitsAtGenProg ⟨env.mm.streamBase,
      env.elemOff + (subIdx * env.mm.nLeaf + r) * env.idBits, env.idBits, env.mm.w⟩
    let actA ← readBitsAtGenProg ⟨env.mm.streamBase, env.actOff + a, 1, env.mm.w⟩
    if actA = 1 then do
      let pa ← readBitsAtGenProg ⟨env.mm.streamBase,
        env.schemeOff + (roundIdx * (env.mm.uLeaf + env.mm.nLeaf) + a) * (env.idBits + 1),
        env.idBits + 1, env.mm.w⟩
      if pa < env.mm.uLeaf + env.mm.nLeaf then do
        let nextZ ← scanCircleNextProg (env.scan, roundIdx, pa)
        matchRoundWriteProg (((env, subIdx), (r, a)), nextZ)
      else matchRoundWriteProg (((env, subIdx), (r, a)), 0)
    else matchRoundWriteProg (((env, subIdx), (r, a)), 0)

/-- Safety precondition for `matchRoundStepProg` at machine word width `w`. -/
@[expose] def MatchRoundStepPre (w : ℕ) : (MinimapBaseSubEnv × (ℕ × ℕ)) × ℕ → Memory.State → Prop
  | ((env, subIdx, roundIdx), r), s => ∃ X, env.mm.w = w ∧ env.Valid X s.frontier ∧
      subIdx < env.chooseUn ∧ roundIdx < env.mm.uLeaf ∧ r < env.mm.nLeaf

private theorem realizes_matchRoundStep :
    Realizes .exact matchRoundStepProg WordEncoding.encode WordEncoding.encode
      MatchRoundStepPre (fun _ _ => 0) := by
  realize [realizes_readBitsAtGen, realizes_scanCircleNext, realizes_matchRoundWrite]
  all_goals
    clear hwords
    rcases d with ⟨⟨env, subIdx, roundIdx⟩, r⟩
    obtain ⟨X, hew, hv, hsub, hrnd, hr⟩ := h
    subst hew
    have ha_lt : readBitsAt env.mm.streamBase (env.elemOff + (subIdx * env.mm.nLeaf + r) *
        env.idBits) env.idBits env.mm.w s.mem < env.mm.uLeaf :=
      hv.uLeaf_eq ▸ readBitsAt_lt _ _ _ _ _
    have hel_bd := hv.elem_entry_lt hsub hr
    have ha_bd := env.act_entry_lt (ha_lt.trans_le (Nat.le_add_right _ _))
    have hsc_bd := env.scheme_entry_lt hrnd (ha_lt.trans_le (Nat.le_add_right _ _))
    have := Nat.le_mul_of_pos_right (subIdx * env.mm.nLeaf + r) hv.idBits_pos
    have := Nat.le_mul_of_pos_right (roundIdx * (env.mm.uLeaf + env.mm.nLeaf) +
      readBitsAt env.mm.streamBase (env.elemOff + (subIdx * env.mm.nLeaf + r) * env.idBits)
        env.idBits env.mm.w s.mem) (Nat.succ_pos env.idBits)
    obtain ⟨hw1, h0w, _, _, _, _, _, _, _, _, _, hw_pow, _, _, _, _⟩ := hv.roundFacts
    repeat
      (first | rw [clientState_readBitsAtGenProg] at * | rw [clientState_scanCircleNextProg] at *)
    simp only [clientResult_readBitsAtGenProg, Nat.succ_eq_add_one] at *
    first
      | exact hv.bitAccessPre (Nat.le_of_succ_le hv.idBits_succ_le_w) hel_bd
      | exact hv.bitAccessPre hv.w_pos ha_bd
      | exact hv.bitAccessPre hv.idBits_succ_le_w hsc_bd
      | exact ⟨X, rfl, hv.toScanValid, hrnd, by assumption⟩
      | exact ⟨X, rfl, hv, hsub, hr, ha_lt⟩
      | (dsimp only [Fits, MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep,
          MinimapBaseSubEnv.chooseUn, MinimapBaseSubEnv.idBits, MinimapBaseSubEnv.elemOff,
          MinimapBaseSubEnv.actOff, MinimapBaseSubEnv.schemeOff, MinimapBaseSubEnv.bufOff] at *
         omega)

/-- Bounded loop running `fuel` steps of `matchRoundStepProg` from index `r₀`. -/
@[expose] def matchRoundLoopProg : ((MinimapBaseSubEnv × (ℕ × ℕ)) × ℕ) × ℕ → Memory.Prog ℕ
  | ((esr, r₀), fuel) => iterate matchRoundStepProg esr fuel r₀

/-- `matchRoundStepProg` executes at least one memory step. -/
theorem memoryCost_matchRoundStep_pos (d : MinimapBaseSubEnv × (ℕ × ℕ)) (r : ℕ)
    (s : Memory.State) : 1 ≤ memoryCost (matchRoundStepProg (d, r)) s := by
  prog_cost [matchRoundStepProg, memoryCost_readBitsAtGenProg]

/-- Uniform `Realizes .exact` certificate for `matchRoundLoopProg`. -/
theorem realizes_matchRoundLoop :
    Realizes .exact matchRoundLoopProg WordEncoding.encode WordEncoding.encode
      (fun w ((esr, r₀), fuel) s =>
        iterationSafe matchRoundStepProg MatchRoundStepPre w esr fuel r₀ s) (fun _ _ => 0) :=
  Realizes.iterate₀ WordEncoding.encode WordEncoding.encode realizes_matchRoundStep
    fun _ _ => memoryCost_matchRoundStep_pos _ _ _

/-- `matchRoundStepProg` preserves the memory frontier. -/
theorem frontier_matchRoundStep {d a t} :
    ((Memory.spec 0).clientState t (matchRoundStepProg (d, a))).frontier = t.frontier := by
  rcases d with ⟨env, subIdx, roundIdx⟩
  dsimp only [matchRoundStepProg, matchRoundWriteProg]
  repeat
    (first | rw [StateTransitionSpec.clientState_bind] | rw [clientState_readBitsAtGenProg] |
      rw [clientState_scanCircleNextProg] | rw [clientState_writeBitsAtGenProg] |
      rw [StateTransitionSpec.clientState_pure] | split_ifs)

/-- `matchRoundStepProg` always returns `k + 1`. -/
theorem clientResult_matchRoundStep (d : MinimapBaseSubEnv × (ℕ × ℕ)) (k : ℕ)
    (t : Memory.State) :
    (Memory.spec 0).clientResult t (matchRoundStepProg (d, k)) = k + 1 := by
  rcases d with ⟨env, subIdx, roundIdx⟩
  dsimp only [matchRoundStepProg, matchRoundWriteProg]
  repeat
    (first | rw [StateTransitionSpec.clientResult_bind] |
      rw [StateTransitionSpec.clientResult_pure] | split_ifs)

/-- One step of `matchRoundStepProg` preserves `Memory.WellFormed` and `ElemTabRep`. -/
theorem clientState_matchRoundStep_wf_elem {X subIdx roundIdx r : ℕ}
    {env : MinimapBaseSubEnv} {s : Memory.State} (hv : env.Valid X s.frontier)
    (hwf : Memory.WellFormed env.mm.w s) (hsub : subIdx < env.chooseUn)
    (hr : r < env.mm.nLeaf) (helem : ElemTabRep env.scan.elem s.mem) :
    let t := (Memory.spec 0).clientState s (matchRoundStepProg ((env, subIdx, roundIdx), r))
    Memory.WellFormed env.mm.w t ∧ ElemTabRep env.scan.elem t.mem := by
  have ha_lt : readBitsAt env.mm.streamBase (env.elemOff + (subIdx * env.mm.nLeaf + r) *
      env.idBits) env.idBits env.mm.w s.mem < env.mm.uLeaf :=
    hv.uLeaf_eq ▸ readBitsAt_lt _ _ _ _ _
  have hw_step : ∀ {m0 lo hi off width val},
      Memory.WellFormed env.mm.w ⟨m0, s.frontier⟩ ∧ ElemTabRep env.scan.elem m0 →
      width ≤ env.mm.w → DisjointIntervals lo hi env.elemOff env.scan.elem.elemEndBit →
      lo ≤ off → off + width ≤ hi →
      let t : Memory.State := ⟨writeBitsAt env.mm.streamBase off width env.mm.w m0 val, s.frontier⟩
      Memory.WellFormed env.mm.w t ∧ ElemTabRep env.scan.elem t.mem :=
    fun ⟨hm, he⟩ hkw hd _ _ => ⟨hm.writeBitsAt hkw _, preserve_elem_of_disj (s := ⟨_, 0⟩)
      (t := ⟨_, 0⟩) hv he fun _ _ _ _ => readBitsAt_writeBitsAt_of_disjoint hv.w_pos
      (by wram_omega) _ _⟩
  dsimp only [matchRoundStepProg, matchRoundWriteProg]
  repeat any_goals
    (first | rw [StateTransitionSpec.clientState_bind] | rw [clientState_readBitsAtGenProg] |
      rw [clientResult_readBitsAtGenProg] | rw [clientState_scanCircleNextProg] |
      rw [clientState_writeBitsAtGenProg] | rw [StateTransitionSpec.clientState_pure] | split_ifs)
  all_goals first
    | exact hw_step ⟨hwf, helem⟩ hv.slotBits_le_w hv.elem_buf_disjoint.symm
        (Nat.le_add_right _ _) (buf_entry_hi hr)
    | (have htab := hv.subTab_entry_in_tables hsub ha_lt
       exact hw_step (hw_step ⟨hwf, helem⟩ hv.subEntryBits_le_w hv.tables_elem_disjoint
         htab.1 htab.2) hv.slotBits_le_w hv.elem_buf_disjoint.symm
         (Nat.le_add_right _ _) (buf_entry_hi hr))

private abbrev MatchStepPost (env : MinimapBaseSubEnv) (subIdx r : ℕ) (a : Fin env.mm.uLeaf)
    (rm : Option (Fin env.mm.nLeaf)) (s : Memory.State) (res : ℕ) (s' : Memory.State) : Prop :=
  res = r + 1 ∧ Memory.WellFormed env.mm.w s' ∧ s'.frontier = s.frontier ∧
  readBitsAt env.mm.streamBase (env.bufOff + r * env.rep.slotBits)
    env.rep.slotBits env.mm.w s'.mem = (match rm with | none => 0 | some b => 1 + b.val) ∧
  (∀ b : Fin env.mm.nLeaf, rm = some b → readBitsAt env.mm.streamBase
    (env.mm.subTabOff + (subIdx * env.mm.uLeaf + a.val) * env.mm.subEntryBits)
    env.mm.subEntryBits env.mm.w s'.mem = 1 + r + env.mm.nLeaf * b.val) ∧
  (∀ off width, (off + width ≤ env.bufOff + r * env.rep.slotBits ∨
    env.bufOff + (r + 1) * env.rep.slotBits ≤ off) → (rm.isSome →
    off + width ≤ env.mm.subTabOff + (subIdx * env.mm.uLeaf + a.val) * env.mm.subEntryBits ∨
    env.mm.subTabOff + (subIdx * env.mm.uLeaf + a.val + 1) * env.mm.subEntryBits ≤ off) →
    readBitsAt env.mm.streamBase off width env.mm.w s'.mem =
      readBitsAt env.mm.streamBase off width env.mm.w s.mem)

private theorem matchRoundLoop_subTab_disj_buf {X fr subIdx : ℕ} {env : MinimapBaseSubEnv}
    (hv : env.Valid X fr) (hsub : subIdx < env.chooseUn) (u : Fin env.mm.uLeaf) :
    env.mm.subTabOff + (subIdx * env.mm.uLeaf + u.val) * env.mm.subEntryBits +
        env.mm.subEntryBits ≤ env.bufOff ∨
    env.bufEndBit ≤ env.mm.subTabOff + (subIdx * env.mm.uLeaf + u.val) * env.mm.subEntryBits := by
  have := hv.subTab_entry_in_tables hsub u.isLt
  have := hv.tables_buf_disjoint
  dsimp only [MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep] at *
  wram_omega

private theorem matchRoundWrite_ft_both {X subIdx r : ℕ} {env : MinimapBaseSubEnv}
    {s : Memory.State} (hv : env.Valid X s.frontier) (hwf : Memory.WellFormed env.mm.w s)
    (hsub : subIdx < env.chooseUn) (hr : r < env.mm.nLeaf) (a : Fin env.mm.uLeaf)
    (b : Fin env.mm.nLeaf) :
    Memory.FramedTriple env.mm.w s (do
        writeBitsAtGenProg (⟨env.mm.streamBase, env.mm.subTabOff +
          (subIdx * env.mm.uLeaf + a.val) * env.mm.subEntryBits, env.mm.subEntryBits, env.mm.w⟩,
          1 + r + env.mm.nLeaf * b.val)
        writeBitsAtGenProg (⟨env.mm.streamBase, env.bufOff + r * env.rep.slotBits,
          env.rep.slotBits, env.mm.w⟩, 1 + b.val)
        pure (r + 1)) 8 env.writeRegion (MatchStepPost env subIdx r a (some b) s) := by
  set subPos := env.mm.subTabOff + (subIdx * env.mm.uLeaf + a.val) * env.mm.subEntryBits
  set bufPos := env.bufOff + r * env.rep.slotBits
  set subVal := 1 + r + env.mm.nLeaf * b.val
  have hbuf_hi := buf_entry_hi hr
  obtain ⟨hwf1, _, hread1, hdisj1, _⟩ := writeBitsAt_region_step env.mm.streamBase env.mm.w
    hv.w_pos hwf hv.subEntryBits_le_w
    (lo := env.mm.subTabOff + subIdx * env.mm.uLeaf * env.mm.subEntryBits)
    (hi := env.mm.subTabOff + (subIdx + 1) * env.mm.uLeaf * env.mm.subEntryBits)
    (bitPos := subPos) (width := env.mm.subEntryBits) (val := subVal)
    (by stride_omega) (by stride_omega [a.isLt])
  obtain ⟨hwf2, _, hread2, hdisj2, _⟩ := writeBitsAt_region_step env.mm.streamBase env.mm.w
    (s := ⟨_, s.frontier⟩) hv.w_pos hwf1 hv.slotBits_le_w (lo := env.bufOff) (hi := env.bufEndBit)
    (bitPos := bufPos) (width := env.rep.slotBits) (val := 1 + b.val) (Nat.le_add_right _ _) hbuf_hi
  have hw1 := writeBitsAt_base_ft hv hwf hv.subEntryBits_le_w (hv.subTab_entry_lt hsub a.isLt)
    (bitPos := subPos) (width := env.mm.subEntryBits) (val := subVal)
  have hw2 := writeBitsAt_base_ft (s := ⟨writeBitsAt env.mm.streamBase subPos env.mm.subEntryBits
      env.mm.w s.mem subVal, s.frontier⟩) hv hwf1 hv.slotBits_le_w (hv.buf_entry_lt hr)
    (bitPos := bufPos) (width := env.rep.slotBits) (val := 1 + b.val)
  have hdisj := matchRoundLoop_subTab_disj_buf hv hsub a
  have hb_lt : 1 + b.val < 2 ^ env.rep.slotBits :=
    (Nat.lt_succ_of_le (by omega : 1 + b.val ≤ 2 * env.mm.nLeaf)).trans hv.two_nLeaf_lt_slotBits
  framed_triple [hw1, hw2]
  refine ⟨rfl, hwf2, rfl, hread2 hb_lt, fun b' hb' => ?_, fun off wid db ds =>
    (hdisj2 off wid (by stride_omega)).trans (hdisj1 off wid (by stride_omega [ds rfl]))⟩
  rw [← Option.some.inj hb', hdisj2 _ _ (by
    dsimp only [subPos, bufPos, MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep] at hdisj hbuf_hi ⊢
    wram_omega)]
  have hsubVal : subVal ≤ env.mm.nLeaf * env.mm.nLeaf := by
    dsimp only [subVal]
    nlinarith [hr, b.isLt]
  exact hread1 (hsubVal.trans_lt hv.subEntry_lt_pow)

private theorem matchRoundWrite_ft_zero {X subIdx r : ℕ} {env : MinimapBaseSubEnv}
    {s : Memory.State} (hv : env.Valid X s.frontier) (hwf : Memory.WellFormed env.mm.w s)
    (hr : r < env.mm.nLeaf) (a : Fin env.mm.uLeaf)
    {rm : Option (Fin env.mm.nLeaf)} (hrm : rm = none) :
    Memory.FramedTriple env.mm.w s (do
        writeBitsAtGenProg (⟨env.mm.streamBase, env.bufOff + r * env.rep.slotBits,
          env.rep.slotBits, env.mm.w⟩, 0)
        pure (r + 1)) 4 env.writeRegion (MatchStepPost env subIdx r a rm s) := by
  obtain ⟨hwf1, _, hread1, hdisj1, _⟩ := writeBitsAt_region_step env.mm.streamBase env.mm.w
    hv.w_pos hwf hv.slotBits_le_w (lo := env.bufOff) (hi := env.bufEndBit)
    (bitPos := env.bufOff + r * env.rep.slotBits) (width := env.rep.slotBits) (val := 0)
    (Nat.le_add_right _ _) (buf_entry_hi hr)
  have hw0 := writeBitsAt_base_ft hv hwf hv.slotBits_le_w (hv.buf_entry_lt hr)
    (bitPos := env.bufOff + r * env.rep.slotBits) (width := env.rep.slotBits) (val := 0)
  framed_triple [hw0]
  exact ⟨rfl, hwf1, rfl, hrm ▸ hread1 (Nat.pow_pos two_pos),
    fun _ hb => absurd hb (by simp [hrm]), fun off wid db _ => hdisj1 off wid (by stride_omega)⟩

private theorem matchRoundStepProg_ft {X subIdx roundIdx r : ℕ} {env : MinimapBaseSubEnv}
    {scheme : DynamicMatching.Scheme env.mm.uLeaf env.mm.nLeaf}
    {s : Memory.State} (hv : env.Valid X s.frontier) (hwf : Memory.WellFormed env.mm.w s)
    (hsub : subIdx < env.chooseUn) (hrnd : roundIdx < env.mm.uLeaf)
    (hr : r < env.mm.nLeaf) (helem : ElemTabRep env.scan.elem s.mem)
    (hsch : SchemeRep env scheme s.mem) {A : Finset (Fin env.mm.uLeaf)}
    {B : Finset (Fin env.mm.nLeaf)} (hA : ActARep env A s.mem) (hB : ActBRep env B s.mem) :
    let a := (hv.subsetOf hsub).val.orderEmbOfFin (hv.subsetOf hsub).property ⟨r, hr⟩
    Memory.FramedTriple env.mm.w s (matchRoundStepProg ((env, subIdx, roundIdx), r))
      (4 * (env.mm.uLeaf + env.mm.nLeaf) + 16) env.writeRegion (MatchStepPost env subIdx r a
        (DynamicMatching.roundMatchOpt (scheme ⟨roundIdx, hrnd⟩) A B a) s) := by
  intro a
  have hr_el := readBitsAt_base_ft_val hv (hv.elem_entry_lt hsub hr)
    (helem ⟨subIdx, hv.chooseUn_eq ▸ hsub⟩ ⟨r, hr⟩)
  have ha_bd := env.act_entry_lt (a.isLt.trans_le (Nat.le_add_right _ _))
  by_cases haA : a ∈ A
  · set rm := DynamicMatching.roundMatchOpt (scheme ⟨roundIdx, hrnd⟩) A B a
    obtain ⟨hpa_eq, hpa_lt, hnz_lt, hspec⟩ := scanCircle_at_round hrnd hsch hA hB (a := a) haA
    have hr_act := readBitsAt_base_ft_val hv ha_bd ((hA a).trans (ite_eq_left haA))
    have hr_pa := readBitsAt_base_ft_val hv
      (env.scheme_entry_lt hrnd (a.isLt.trans_le (Nat.le_add_right _ _))) hpa_eq
    have hsc := scanCircleNextProg_ft hv.toScanValid hrnd hpa_lt
    change (if h : _ then _ else _) = rm at hspec
    unfold matchRoundStepProg matchRoundWriteProg
    dsimp only [MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep, MinimapBaseSubEnv.actOff,
      MinimapBaseSubEnv.schemeOff, MinimapBaseSubEnv.idBits, MinimapBaseSubEnv.bufOff]
      at hnz_lt hspec ⊢
    framed_triple [hr_el, hr_act, hr_pa, hpa_lt, hsc]
    · rename_i hge
      set b : Fin env.mm.nLeaf := ⟨_ - env.mm.uLeaf, Nat.sub_lt_left_of_lt_add hge.1 hnz_lt⟩
      have hwb := matchRoundWrite_ft_both hv hwf hsub hr a b
      dsimp only [MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep, MinimapBaseSubEnv.bufOff] at hwb
      exact (((dite_eq_left hge).symm.trans hspec).symm ▸ hwb).mono le_rfl fun _ _ => id
    · rename_i hneg
      have hzb := matchRoundWrite_ft_zero (subIdx := subIdx) hv hwf hr a
        ((dite_eq_right hneg).symm.trans hspec).symm
      dsimp only [MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep, MinimapBaseSubEnv.bufOff] at hzb
      exact hzb.mono le_rfl fun _ _ => id
    · omega
  · have hr_act := readBitsAt_base_ft_val hv ha_bd ((hA a).trans (ite_eq_right haA))
    have h0 : ¬(env.mm.uLeaf ≤ 0 ∧ 0 < env.mm.uLeaf + env.mm.nLeaf) := by
      have := hv.nLeaf_pos
      have := hv.two_mul_nLeaf_le_uLeaf
      omega
    have hzb := matchRoundWrite_ft_zero (subIdx := subIdx) hv hwf hr a
      (DynamicMatching.roundMatchOpt_eq_none_of_not_mem (scheme ⟨roundIdx, hrnd⟩) A B haA)
    unfold matchRoundStepProg matchRoundWriteProg
    framed_triple [hr_el, hr_act, (by decide : (0 : ℕ) ≠ 1), h0, hzb]

private theorem matchRound_preserve_ctx {X subIdx : ℕ} {env : MinimapBaseSubEnv}
    {scheme : DynamicMatching.Scheme env.mm.uLeaf env.mm.nLeaf} {s t : Memory.State}
    (hv : env.Valid X s.frontier) (hsub : subIdx < env.chooseUn)
    {A : Finset (Fin env.mm.uLeaf)} {B : Finset (Fin env.mm.nLeaf)}
    (helem : ElemTabRep env.scan.elem s.mem) (hsch : SchemeRep env scheme s.mem)
    (hA : ActARep env A s.mem) (hB : ActBRep env B s.mem)
    (hdisj : ∀ off width, (off + width ≤ env.bufOff ∨ env.bufEndBit ≤ off) →
      (off + width ≤ env.mm.subTabOff + subIdx * env.mm.uLeaf * env.mm.subEntryBits ∨
        env.mm.subTabOff + (subIdx + 1) * env.mm.uLeaf * env.mm.subEntryBits ≤ off) →
      readBitsAt env.mm.streamBase off width env.mm.w t.mem =
        readBitsAt env.mm.streamBase off width env.mm.w s.mem) :
    ElemTabRep env.scan.elem t.mem ∧ SchemeRep env scheme t.mem ∧
      ActARep env A t.mem ∧ ActBRep env B t.mem := by
  have htab : ∀ {lo hi off width},
      DisjointIntervals lo hi env.mm.mmTabBitOff (mmTablesEndOff env.mm env.rep) →
      DisjointIntervals lo hi env.bufOff env.bufEndBit → lo ≤ off → off + width ≤ hi →
      readBitsAt env.mm.streamBase off width env.mm.w t.mem =
        readBitsAt env.mm.streamBase off width env.mm.w s.mem := by
    intro lo hi off width ht hb _ _
    have hsub_hi := hv.toScanValid.subTab_hi_le_tables hsub
    dsimp only [MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep, DisjointIntervals] at *
    exact hdisj off width (by omega) (by omega)
  refine ⟨preserve_elem_of_disj hv helem fun _ _ =>
      htab hv.tables_elem_disjoint.symm hv.elem_buf_disjoint,
    env.preserve_scheme_of_disj hsch fun _ _ =>
      htab hv.scheme_tables_disjoint hv.scheme_buf_disjoint,
    fun u => (htab hv.tables_act_disjoint.symm hv.act_buf_disjoint (Nat.le_add_right _ _) (by
      dsimp only [MinimapBaseSubEnv.mm]
      wram_omega [u.isLt])).trans (hA u),
    fun b => (htab hv.tables_act_disjoint.symm hv.act_buf_disjoint (by wram_omega) (by
      dsimp only [MinimapBaseSubEnv.mm]
      wram_omega [b.isLt])).trans (hB b)⟩

private abbrev SubTabLoopCell {uLeaf nLeaf : ℕ} (scheme : DynamicMatching.Scheme uLeaf nLeaf)
    (S : { S : Finset (Fin uLeaf) // S.card = nLeaf })
    (st : Finset (Fin uLeaf) × Finset (Fin nLeaf))
    (π : DynamicMatching.RoundPerm uLeaf nLeaf) (k : ℕ) (u : Fin uLeaf) : ℕ :=
  if hu : u ∈ S.val then
    if u ∈ st.1 ∧ (¬((S.val.orderIsoOfFin S.property).symm ⟨u, hu⟩).val < k ∨
        (DynamicMatching.roundMatchOpt π st.1 st.2 u).isNone) then 0
    else 1 + ((S.val.orderIsoOfFin S.property).symm ⟨u, hu⟩).val +
      nLeaf * (DynamicMatching.matching scheme S.val S.property.le ⟨u, hu⟩).val
  else 0

private def MatchRoundLoopInv (env : MinimapBaseSubEnv)
    (scheme : DynamicMatching.Scheme env.mm.uLeaf env.mm.nLeaf)
    (s : Memory.State) (subIdx roundIdx : ℕ) (hsub : subIdx < env.mm.uLeaf.choose env.mm.nLeaf)
    (hrnd : roundIdx < env.mm.uLeaf) (k r : ℕ) (t : Memory.State) : Prop :=
  let S := (Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm ⟨subIdx, hsub⟩
  let st := DynamicMatching.stateAt scheme S.val Finset.univ roundIdx
  let π := scheme ⟨roundIdx, hrnd⟩
  r = k ∧ Memory.WellFormed env.mm.w t ∧ t.frontier = s.frontier ∧
  (∀ j : Fin env.mm.nLeaf, j.val < k → readBitsAt env.mm.streamBase
      (env.bufOff + j.val * env.rep.slotBits) env.rep.slotBits env.mm.w t.mem =
      match DynamicMatching.roundMatchOpt π st.1 st.2 (S.val.orderEmbOfFin S.property j) with
      | none => 0 | some b => 1 + b.val) ∧
  (∀ u : Fin env.mm.uLeaf, readBitsAt env.mm.streamBase (env.mm.subTabOff +
        (subIdx * env.mm.uLeaf + u.val) * env.mm.subEntryBits) env.mm.subEntryBits env.mm.w t.mem =
      SubTabLoopCell scheme S st π k u) ∧
  (∀ off width, (off + width ≤ env.bufOff ∨ env.bufEndBit ≤ off) →
    (off + width ≤ env.mm.subTabOff + subIdx * env.mm.uLeaf * env.mm.subEntryBits ∨
      env.mm.subTabOff + (subIdx + 1) * env.mm.uLeaf * env.mm.subEntryBits ≤ off) →
    readBitsAt env.mm.streamBase off width env.mm.w t.mem =
      readBitsAt env.mm.streamBase off width env.mm.w s.mem)

private theorem matchRoundLoop_step_sub {X subIdx roundIdx k : ℕ} {env : MinimapBaseSubEnv}
    {scheme : DynamicMatching.Scheme env.mm.uLeaf env.mm.nLeaf}
    {s t t' : Memory.State} (hv : env.Valid X s.frontier) (hsub : subIdx < env.chooseUn)
    (hrnd : roundIdx < env.mm.uLeaf) (hk : k < env.mm.nLeaf)
    (hinv : MatchRoundLoopInv env scheme s subIdx roundIdx (hv.chooseUn_eq ▸ hsub) hrnd k k t)
    (hpost : let S := hv.subsetOf hsub
      let st := DynamicMatching.stateAt scheme S.val Finset.univ roundIdx
      let ak := S.val.orderEmbOfFin S.property ⟨k, hk⟩
      MatchStepPost env subIdx k ak
        (DynamicMatching.roundMatchOpt (scheme ⟨roundIdx, hrnd⟩) st.1 st.2 ak) t (k + 1) t')
    (u : Fin env.mm.uLeaf) :
    readBitsAt env.mm.streamBase (env.mm.subTabOff + (subIdx * env.mm.uLeaf + u.val) *
          env.mm.subEntryBits) env.mm.subEntryBits env.mm.w t'.mem =
      SubTabLoopCell scheme (hv.subsetOf hsub)
        (DynamicMatching.stateAt scheme (hv.subsetOf hsub).val Finset.univ roundIdx)
        (scheme ⟨roundIdx, hrnd⟩) (k + 1) u := by
  obtain ⟨_, _, _, _, hsub_t, _⟩ := hinv
  obtain ⟨_, _, _, _, hsub', hbp⟩ := hpost
  set S := hv.subsetOf hsub
  have huS := S.val.orderEmbOfFin_mem S.property ⟨k, hk⟩
  have hak_rank : ((S.val.orderIsoOfFin S.property).symm ⟨_, huS⟩).val = k :=
    congrArg Fin.val ((S.val.orderIsoOfFin S.property).symm_apply_apply ⟨k, hk⟩)
  have hdb : env.mm.subTabOff + (subIdx * env.mm.uLeaf + u.val) * env.mm.subEntryBits +
        env.mm.subEntryBits ≤ env.bufOff + k * env.rep.slotBits ∨
      env.bufOff + (k + 1) * env.rep.slotBits ≤ env.mm.subTabOff +
        (subIdx * env.mm.uLeaf + u.val) * env.mm.subEntryBits := by
    have := matchRoundLoop_subTab_disj_buf hv hsub u
    dsimp only [MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep] at *
    stride_omega
  by_cases hu : u = S.val.orderEmbOfFin S.property ⟨k, hk⟩
  · subst hu
    cases hrm : DynamicMatching.roundMatchOpt (scheme ⟨roundIdx, hrnd⟩)
        (DynamicMatching.stateAt scheme S.val Finset.univ roundIdx).1
        (DynamicMatching.stateAt scheme S.val Finset.univ roundIdx).2
        (S.val.orderEmbOfFin S.property ⟨k, hk⟩) with
    | none =>
      rw [hbp _ _ hdb (by simp [hrm]), hsub_t _]
      dsimp only [SubTabLoopCell, S, MinimapBaseSubEnv.Valid.subsetOf] at huS hrm ⊢
      simp only [huS, ↓reduceDIte, hrm, Option.isNone_none, or_true, and_true]
    | some b =>
      have hmb := DynamicMatching.matching_apply scheme S.val S.property.le ⟨_, huS⟩
      rw [DynamicMatching.matchOpt_eq_matchOptOn,
        DynamicMatching.matchOptOn_eq_some_of_roundMatchOpt scheme S.val Finset.univ hrnd hrm]
        at hmb
      dsimp only [SubTabLoopCell, S, MinimapBaseSubEnv.Valid.subsetOf] at huS hrm hmb hak_rank ⊢
      simp only [huS, ↓reduceDIte, hrm, Option.isNone_some, Bool.false_eq_true,
        false_or, Nat.lt_succ_self k, not_true_eq_false, and_false, ↓reduceIte, hak_rank]
      exact (congrArg Fin.val (Option.some.inj hmb)).symm ▸ hsub' b hrm
  · rw [hbp _ _ hdb (fun _ => (Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hu)).elim
        (fun _ => .inl (by stride_omega)) (fun _ => .inr (by stride_omega))), hsub_t u]
    by_cases huS' : u ∈ S.val
    · have hne_rk : ((S.val.orderIsoOfFin S.property).symm ⟨u, huS'⟩).val ≠ k := fun heq => hu
        (congrArg Subtype.val ((S.val.orderIsoOfFin S.property).symm.injective
          (Fin.ext (heq.trans hak_rank.symm))))
      dsimp only [SubTabLoopCell, S, MinimapBaseSubEnv.Valid.subsetOf] at huS' hne_rk ⊢
      simp only [huS', ↓reduceDIte, Nat.lt_succ_iff_lt_or_eq, hne_rk, or_false]
    · dsimp only [SubTabLoopCell, S, MinimapBaseSubEnv.Valid.subsetOf] at huS' ⊢
      simp only [huS', ↓reduceDIte]

private theorem matchRoundLoop_step {X subIdx roundIdx k r : ℕ} {env : MinimapBaseSubEnv}
    {scheme : DynamicMatching.Scheme env.mm.uLeaf env.mm.nLeaf} {s t : Memory.State}
    (hv : env.Valid X s.frontier) (hsub : subIdx < env.chooseUn) (hrnd : roundIdx < env.mm.uLeaf)
    (hk : k < env.mm.nLeaf) (helem : ElemTabRep env.scan.elem s.mem)
    (hsch : SchemeRep env scheme s.mem)
    (A_eq : ActARep env (DynamicMatching.stateAt scheme (hv.subsetOf hsub).val
      Finset.univ roundIdx).1 s.mem)
    (B_eq : ActBRep env (DynamicMatching.stateAt scheme (hv.subsetOf hsub).val
      Finset.univ roundIdx).2 s.mem)
    (hinv : MatchRoundLoopInv env scheme s subIdx roundIdx (hv.chooseUn_eq ▸ hsub) hrnd k r t) :
    MatchRoundStepPre env.mm.w ((env, subIdx, roundIdx), r) t ∧ Memory.FramedTriple env.mm.w t
      (matchRoundStepProg ((env, subIdx, roundIdx), r)) (4 * (env.mm.uLeaf + env.mm.nLeaf) + 16)
      env.writeRegion (MatchRoundLoopInv env scheme s subIdx roundIdx (hv.chooseUn_eq ▸ hsub)
        hrnd (k + 1)) := by
  have hinv' := hinv
  obtain ⟨hr_eq, hwft, hfrt, hbuft, _, hdisjt⟩ := hinv
  subst r
  have hv_t : env.Valid X t.frontier := hfrt.symm ▸ hv
  obtain ⟨helem_t, hsch_t, hA_t, hB_t⟩ :=
    matchRound_preserve_ctx hv hsub helem hsch A_eq B_eq hdisjt
  have hst := matchRoundStepProg_ft hv_t hwft hsub hrnd hk helem_t hsch_t hA_t hB_t
  set S := hv.subsetOf hsub
  have hlt := (S.val.orderEmbOfFin S.property ⟨k, hk⟩).isLt
  have hdb := matchRoundLoop_subTab_disj_buf hv hsub (S.val.orderEmbOfFin S.property ⟨k, hk⟩)
  refine ⟨⟨X, rfl, hv_t, hsub, hrnd, hk⟩, hst.mono le_rfl fun _ t' hpost => ?_⟩
  have hpost' := hpost
  obtain ⟨hr', hwft', hfrt', hbuf', _, hbp⟩ := hpost
  refine ⟨hr', hwft', hfrt'.trans hfrt, fun j hj => ?_,
    matchRoundLoop_step_sub hv hsub hrnd hk hinv' (hr' ▸ hpost'), fun off wid db ds => ?_⟩
  · rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hj) with heq | hjlt
    · exact (Fin.ext heq : j = ⟨k, hk⟩) ▸ hbuf'
    · have h2 := buf_entry_hi (hjlt.trans hk)
      rw [hbp _ _ (.inl (by stride_omega)) (fun _ => by
        dsimp only [MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep, S] at hdb h2 ⊢
        simp only [Nat.add_mul, Nat.one_mul] at hdb ⊢
        wram_omega)]
      exact hbuft j hjlt
  · refine (hbp off wid ?_ fun _ => ?_).trans (hdisjt off wid db ds)
    · dsimp only [MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep] at db hk ⊢
      stride_omega
    · have hm := StrideOmega.mul_add_le_of_lt (s := env.mm.subEntryBits) hlt
      dsimp only [MinimapBaseSubEnv.mm, S] at ds hm ⊢
      simp only [Nat.add_mul, Nat.one_mul] at ds ⊢
      omega

/-- `Memory.FramedTriple` specification for `matchRoundLoopProg` in round `roundIdx`, populating
`buf[0..nLeaf)` and `subTab[subIdx]` for newly matched active balls. -/
theorem matchRoundLoopProg_ft {X subIdx roundIdx : ℕ} {env : MinimapBaseSubEnv}
    {scheme : DynamicMatching.Scheme env.mm.uLeaf env.mm.nLeaf} {s : Memory.State}
    (hv : env.Valid X s.frontier) (hwf : Memory.WellFormed env.mm.w s)
    (hsub : subIdx < env.chooseUn) (hrnd : roundIdx < env.mm.uLeaf)
    (helem : ElemTabRep env.scan.elem s.mem) (hsch : ∀ i : Fin env.mm.uLeaf, IsPermSlice
      env.mm.streamBase (env.schemeOff + i.val * ((env.mm.uLeaf + env.mm.nLeaf) *
        (env.idBits + 1))) (env.idBits + 1) env.mm.w (env.mm.uLeaf + env.mm.nLeaf) (scheme i) s.mem)
    (A_eq : ∀ u : Fin env.mm.uLeaf, readBitsAt env.mm.streamBase (env.actOff + u.val) 1
        env.mm.w s.mem = if u ∈ (DynamicMatching.stateAt scheme ((Cslib.BitString.subsetEquiv
          env.mm.uLeaf env.mm.nLeaf).symm ⟨subIdx, hv.chooseUn_eq ▸ hsub⟩).val
          Finset.univ roundIdx).1 then 1 else 0)
    (B_eq : ∀ b : Fin env.mm.nLeaf, readBitsAt env.mm.streamBase (env.actOff + env.mm.uLeaf + b.val)
        1 env.mm.w s.mem = if b ∈ (DynamicMatching.stateAt scheme ((Cslib.BitString.subsetEquiv
          env.mm.uLeaf env.mm.nLeaf).symm ⟨subIdx, hv.chooseUn_eq ▸ hsub⟩).val
          Finset.univ roundIdx).2 then 1 else 0)
    (hsubA : ∀ u : Fin env.mm.uLeaf,
      let S := (Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm
        ⟨subIdx, hv.chooseUn_eq ▸ hsub⟩
      let A := (DynamicMatching.stateAt scheme S.val Finset.univ roundIdx).1
      readBitsAt env.mm.streamBase (env.mm.subTabOff + (subIdx * env.mm.uLeaf + u.val) *
          env.mm.subEntryBits) env.mm.subEntryBits env.mm.w s.mem = if hu : u ∈ S.val \ A then
        1 + ((S.val.orderIsoOfFin S.property).symm ⟨u, (mem_sdiff.mp hu).1⟩).val + env.mm.nLeaf *
          (DynamicMatching.matching scheme S.val S.property.le ⟨u, (mem_sdiff.mp hu).1⟩).val
        else 0) :
    let S := (Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm
      ⟨subIdx, hv.chooseUn_eq ▸ hsub⟩
    let st := DynamicMatching.stateAt scheme S.val Finset.univ roundIdx
    let π := scheme ⟨roundIdx, hrnd⟩
    let A' := (DynamicMatching.roundStep π st).1
    iterationSafe matchRoundStepProg MatchRoundStepPre env.mm.w (env, subIdx, roundIdx)
      env.mm.nLeaf 0 s ∧ Memory.FramedTriple env.mm.w s (matchRoundLoopProg
        (((env, subIdx, roundIdx), 0), env.mm.nLeaf)) ((4 * (env.mm.uLeaf + env.mm.nLeaf) + 16) *
        env.mm.nLeaf) env.writeRegion fun _ s' =>
      Memory.WellFormed env.mm.w s' ∧ s'.frontier = s.frontier ∧ (∀ r : Fin env.mm.nLeaf,
        readBitsAt env.mm.streamBase (env.bufOff + r.val * env.rep.slotBits) env.rep.slotBits
          env.mm.w s'.mem = match DynamicMatching.roundMatchOpt π st.1 st.2
            (S.val.orderEmbOfFin S.property r) with | none => 0 | some b => 1 + b.val) ∧
      (∀ u : Fin env.mm.uLeaf, readBitsAt env.mm.streamBase (env.mm.subTabOff + (subIdx *
          env.mm.uLeaf + u.val) * env.mm.subEntryBits) env.mm.subEntryBits env.mm.w s'.mem =
        if hu : u ∈ S.val \ A' then 1 + ((S.val.orderIsoOfFin S.property).symm ⟨u,
          (mem_sdiff.mp hu).1⟩).val + env.mm.nLeaf * (DynamicMatching.matching scheme S.val
          S.property.le ⟨u, (mem_sdiff.mp hu).1⟩).val else 0) ∧
      (∀ off width, (off + width ≤ env.bufOff ∨ env.bufEndBit ≤ off) →
        (off + width ≤ env.mm.subTabOff + subIdx * env.mm.uLeaf * env.mm.subEntryBits ∨
          env.mm.subTabOff + (subIdx + 1) * env.mm.uLeaf * env.mm.subEntryBits ≤ off) →
        readBitsAt env.mm.streamBase off width env.mm.w s'.mem =
          readBitsAt env.mm.streamBase off width env.mm.w s.mem) :=
  Memory.FramedTriple.iterate (w := env.mm.w) (s := s) (body := matchRoundStepProg)
    (safe := MatchRoundStepPre) (d := (env, subIdx, roundIdx)) (n := env.mm.nLeaf) (a₀ := 0)
    (c := 4 * (env.mm.uLeaf + env.mm.nLeaf) + 16) (S := env.writeRegion)
    (MatchRoundLoopInv env scheme s subIdx roundIdx (hv.chooseUn_eq ▸ hsub) hrnd)
    ⟨rfl, hwf, rfl, fun _ hj => absurd hj (Nat.not_lt_zero _), fun u => by
      rw [hsubA u]
      dsimp only [SubTabLoopCell]
      simp only [mem_sdiff, Nat.not_lt_zero, not_false_eq_true, true_or, and_true]
      split_ifs <;> grind, fun _ _ _ _ => rfl⟩
    (fun _ hk _ _ hinv _ => matchRoundLoop_step hv hsub hrnd hk helem hsch A_eq B_eq hinv)
    (fun _ _ ⟨_, hwft, hfrt, hbuft, hsubt, hdisjt⟩ _ => ⟨hwft, hfrt, fun r => hbuft r r.isLt,
      fun u => by
        rw [hsubt u]
        dsimp only [SubTabLoopCell]
        set st := DynamicMatching.stateAt scheme (hv.subsetOf hsub).val Finset.univ roundIdx
        have hrf : (DynamicMatching.roundStep (scheme ⟨roundIdx, hrnd⟩) st).1 =
            st.1.filter fun a => (DynamicMatching.roundMatchOpt (scheme ⟨roundIdx, hrnd⟩)
              st.1 st.2 a).isNone := DynamicMatching.roundStep_fst _ st.1 st.2
        simp only [hrf, mem_sdiff, mem_filter, Fin.isLt, not_true_eq_false, false_or]
        split_ifs <;> grind, hdisjt⟩)

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy

end
