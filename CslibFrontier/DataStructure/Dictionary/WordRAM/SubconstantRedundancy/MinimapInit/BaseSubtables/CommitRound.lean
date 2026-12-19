/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.MinimapInit.BaseSubtables.Env
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Foundations.Data.Fin.Prefix
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.StrideOmega
import CslibFrontier.Tactic.ValidProg
import CslibFrontier.Tactic.WramOmega

/-!
# Shared `Minimap` Per-Subset Active-Bitmask Commit Loop on the Word RAM

Stage 4b commit loop (`commitRoundStepProg`, `commitRoundLoopProg`) over `MinimapBaseSubEnv`:
clearing newly matched balls and bins out of the active-item bitmask `act` toward `#5349`
([LiLiangYuZhou2024, Section 3.4 and Lemma 3.7],
[arXiv:2310.20536v1](https://arxiv.org/abs/2310.20536v1)).

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.commitRoundStepProg`,
  `CommitRoundStepPre`, `commitRoundLoopProg`: active-bitmask commit step and bounded loop.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.realizes_commitRoundLoop`,
  `commitRoundLoopProg_ft`, `frontier_commitRoundStep`, `clientResult_commitRoundStep`,
  `clientState_commitRoundStep_wf_elem`.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure Cslib.DataStructure.Memory
open BitPackedArray Bitstream LeafMinimap Finset

attribute [local wram_arith] MinimapBaseSubEnv.bufEndBit MinimapScanEnv.actEndBit
  MinimapElemEnv.elemEndBit DisjointIntervals MinimapBaseSubEnv.elemOff
  MinimapBaseSubEnv.actOff MinimapBaseSubEnv.bufOff

/-- Word-RAM step committing round match `buf[r]` out of the active ball/bin bitmasks `act`. -/
def commitRoundStepProg : (MinimapBaseSubEnv × ℕ) × ℕ → Memory.Prog ℕ
  | ((env, subIdx), r) => do
    let a ← readBitsAtGenProg ⟨env.mm.streamBase,
      env.elemOff + (subIdx * env.mm.nLeaf + r) * env.idBits, env.idBits, env.mm.w⟩
    let m ← readBitsAtGenProg ⟨env.mm.streamBase,
      env.bufOff + r * env.rep.slotBits, env.rep.slotBits, env.mm.w⟩
    if 0 < m ∧ m ≤ env.mm.nLeaf then do
      writeBitsAtGenProg (⟨env.mm.streamBase, env.actOff + a, 1, env.mm.w⟩, 0)
      writeBitsAtGenProg (⟨env.mm.streamBase, env.actOff + env.mm.uLeaf + (m - 1), 1, env.mm.w⟩, 0)
      pure (r + 1)
    else pure (r + 1)

/-- Safety precondition for `commitRoundStepProg` at machine word width `w`. -/
@[expose] def CommitRoundStepPre (w : ℕ) : (MinimapBaseSubEnv × ℕ) × ℕ → Memory.State → Prop
  | ((env, subIdx), r), s =>
    ∃ X, env.mm.w = w ∧ env.Valid X s.frontier ∧ subIdx < env.chooseUn ∧ r < env.mm.nLeaf

private theorem realizes_commitRoundStep :
    Realizes .exact commitRoundStepProg WordEncoding.encode WordEncoding.encode
      CommitRoundStepPre (fun _ _ => 0) := by
  realize [realizes_readBitsAtGen, realizes_writeBitsAtGen]
  all_goals
    clear hwords
    rcases d with ⟨⟨env, subIdx⟩, r⟩
    obtain ⟨X, hew, hv, hsub, hr⟩ := h
    subst hew
    obtain ⟨hw1, h0w, _, _, _, _, _, _, h2sb, hsb_w, _, hw_pow, _, _, _, _⟩ := hv.roundFacts
    have hu2 : 2 * env.mm.uLeaf ≤ 2 ^ env.mm.w := by
      rw [hv.uLeaf_eq, ← Nat.pow_succ']
      exact Nat.pow_le_pow_right two_pos hv.idBits_succ_le_w
    have := Nat.le_mul_of_pos_right (subIdx * env.mm.nLeaf + r) hv.idBits_pos
    have := Nat.le_mul_of_pos_right r (Nat.lt_of_lt_of_le Nat.zero_lt_two h2sb)
    have ha_lt : readBitsAt env.mm.streamBase (env.elemOff + (subIdx * env.mm.nLeaf + r) *
        env.idBits) env.idBits env.mm.w s.mem < env.mm.uLeaf :=
      hv.uLeaf_eq ▸ readBitsAt_lt _ _ _ _ _
    have ha_end : env.actOff + (env.mm.uLeaf + env.mm.nLeaf) ≤ env.endBit :=
      env.actEndBit_le_writeEnd.trans env.writeEndBit_le_endBit
    have hbuf_bd := (hv.buf_entry_lt hr).trans_le env.writeEndBit_le_endBit
    have hel_bd := hv.elem_entry_lt hsub hr
    have ha_bd := env.act_entry_lt (ha_lt.trans_le (Nat.le_add_right _ _))
    repeat rw [clientState_readBitsAtGenProg] at *
    simp only [clientResult_readBitsAtGenProg] at *
    first
      | exact hv.bitAccessPre (Nat.le_of_succ_le hv.idBits_succ_le_w) hel_bd
      | exact hv.bitAccessPre hsb_w hbuf_bd
      | exact hv.bitAccessPre hv.w_pos ha_bd
      | (rw [clientState_writeBitsAtGenProg] at *
         exact hv.bitAccessPre hv.w_pos (by
           dsimp only [MinimapBaseSubEnv.mm, MinimapBaseSubEnv.actOff] at *
           omega))
      | (dsimp only [Fits, MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep,
          MinimapBaseSubEnv.idBits, MinimapBaseSubEnv.elemOff, MinimapBaseSubEnv.actOff,
          MinimapBaseSubEnv.bufOff] at *
         omega)

/-- Bounded loop running `fuel` steps of `commitRoundStepProg` from index `r₀`. -/
@[expose] def commitRoundLoopProg : ((MinimapBaseSubEnv × ℕ) × ℕ) × ℕ → Memory.Prog ℕ
  | ((es, r₀), fuel) => iterate commitRoundStepProg es fuel r₀

/-- Uniform `Realizes .exact` certificate for `commitRoundLoopProg`. -/
theorem realizes_commitRoundLoop :
    Realizes .exact commitRoundLoopProg WordEncoding.encode WordEncoding.encode
      (fun w ((es, r₀), fuel) s =>
        iterationSafe commitRoundStepProg CommitRoundStepPre w es fuel r₀ s) (fun _ _ => 0) :=
  Realizes.iterate₀ WordEncoding.encode WordEncoding.encode realizes_commitRoundStep
    fun ⟨⟨_, _⟩, _⟩ _ => by
      prog_cost [commitRoundStepProg, memoryCost_readBitsAtGenProg]

/-- `commitRoundStepProg` preserves the memory frontier. -/
theorem frontier_commitRoundStep {d a t} :
    ((Memory.spec 0).clientState t (commitRoundStepProg (d, a))).frontier = t.frontier := by
  rcases d with ⟨env, subIdx⟩
  dsimp only [commitRoundStepProg]
  repeat
    (first | rw [StateTransitionSpec.clientState_bind] | rw [clientState_readBitsAtGenProg] |
      rw [clientResult_readBitsAtGenProg] | rw [clientState_writeBitsAtGenProg] |
      rw [StateTransitionSpec.clientState_pure] | split_ifs)

/-- `commitRoundStepProg` always returns `k + 1`. -/
theorem clientResult_commitRoundStep (d : MinimapBaseSubEnv × ℕ) (k : ℕ)
    (t : Memory.State) :
    (Memory.spec 0).clientResult t (commitRoundStepProg (d, k)) = k + 1 := by
  rcases d with ⟨env, subIdx⟩
  dsimp only [commitRoundStepProg]
  repeat
    (first | rw [StateTransitionSpec.clientResult_bind] |
      rw [StateTransitionSpec.clientResult_pure] | split_ifs)

/-- One step of `commitRoundStepProg` preserves `Memory.WellFormed` and `ElemTabRep`. -/
theorem clientState_commitRoundStep_wf_elem {X subIdx r : ℕ}
    {env : MinimapBaseSubEnv} {s : Memory.State} (hv : env.Valid X s.frontier)
    (hwf : Memory.WellFormed env.mm.w s) (helem : ElemTabRep env.scan.elem s.mem) :
    let t := (Memory.spec 0).clientState s (commitRoundStepProg ((env, subIdx), r))
    Memory.WellFormed env.mm.w t ∧ ElemTabRep env.scan.elem t.mem := by
  dsimp only [commitRoundStepProg]
  repeat
    (first | rw [StateTransitionSpec.clientState_bind] | rw [clientState_readBitsAtGenProg] |
      rw [clientResult_readBitsAtGenProg] | rw [clientState_writeBitsAtGenProg] |
      rw [StateTransitionSpec.clientState_pure] | split_ifs)
  · have ha_lt : readBitsAt env.mm.streamBase (env.elemOff + (subIdx * env.mm.nLeaf + r) *
        env.idBits) env.idBits env.mm.w s.mem < env.mm.uLeaf :=
      hv.uLeaf_eq ▸ readBitsAt_lt _ _ _ _ _
    refine ⟨(hwf.writeBitsAt hv.w_pos _).writeBitsAt hv.w_pos _,
      preserve_elem_of_disj hv helem fun o w _ _ => ?_⟩
    have := hv.elem_act_disjoint
    dsimp only [MinimapBaseSubEnv.mm] at *
    rw [readBitsAt_writeBitsAt_of_disjoint hv.w_pos (by wram_omega),
      readBitsAt_writeBitsAt_of_disjoint hv.w_pos (by wram_omega)]
  · exact ⟨hwf, helem⟩

private abbrev CommitStepPost (env : MinimapBaseSubEnv) (r : ℕ) (a : Fin env.mm.uLeaf)
    (rm : Option (Fin env.mm.nLeaf)) (s : Memory.State) (res : ℕ) (s' : Memory.State) : Prop :=
  res = r + 1 ∧ Memory.WellFormed env.mm.w s' ∧ s'.frontier = s.frontier ∧
  (∀ u : Fin env.mm.uLeaf, readBitsAt env.mm.streamBase (env.actOff + u.val) 1 env.mm.w s'.mem =
    if u = a ∧ rm.isSome then 0
    else readBitsAt env.mm.streamBase (env.actOff + u.val) 1 env.mm.w s.mem) ∧
  (∀ b' : Fin env.mm.nLeaf, readBitsAt env.mm.streamBase (env.actOff + env.mm.uLeaf + b'.val) 1
      env.mm.w s'.mem =
    if rm = some b' then 0
    else readBitsAt env.mm.streamBase (env.actOff + env.mm.uLeaf + b'.val) 1 env.mm.w s.mem) ∧
  (∀ off width, (off + width ≤ env.actOff ∨ env.scan.actEndBit ≤ off) →
    readBitsAt env.mm.streamBase off width env.mm.w s'.mem =
      readBitsAt env.mm.streamBase off width env.mm.w s.mem)

private theorem commitRoundStepProg_ft {X subIdx r : ℕ} {env : MinimapBaseSubEnv}
    {s : Memory.State} (hv : env.Valid X s.frontier) (hwf : Memory.WellFormed env.mm.w s)
    (hsub : subIdx < env.chooseUn) (hr : r < env.mm.nLeaf) (helem : ElemTabRep env.scan.elem s.mem)
    (rm : Option (Fin env.mm.nLeaf))
    (hbuf : readBitsAt env.mm.streamBase (env.bufOff + r * env.rep.slotBits)
      env.rep.slotBits env.mm.w s.mem = match rm with | none => 0 | some b => 1 + b.val) :
    let a := (hv.subsetOf hsub).val.orderEmbOfFin (hv.subsetOf hsub).property ⟨r, hr⟩
    Memory.FramedTriple env.mm.w s (commitRoundStepProg ((env, subIdx), r))
      12 env.writeRegion (CommitStepPost env r a rm s) := by
  intro a
  have hr_el := readBitsAt_base_ft_val hv (hv.elem_entry_lt hsub hr)
    (helem ⟨subIdx, hv.chooseUn_eq ▸ hsub⟩ ⟨r, hr⟩)
  have hr_buf := readBitsAt_base_ft_val hv
    ((hv.buf_entry_lt hr).trans_le env.writeEndBit_le_endBit) hbuf
  cases rm with
  | none =>
    dsimp only at hr_buf
    have hneg : ¬(0 < 0 ∧ 0 ≤ env.mm.nLeaf) := by omega
    unfold commitRoundStepProg
    framed_triple [hr_el, hr_buf, hneg]
    exact ⟨rfl, hwf, rfl, fun _ => by simp, fun _ => by simp, fun _ _ _ => rfl⟩
  | some b =>
    dsimp only at hr_buf
    have ha := a.isLt
    have hb := b.isLt
    set aPos := env.actOff + a.val
    set bPos := env.actOff + env.mm.uLeaf + b.val
    have hact_we := env.actEndBit_le_writeEnd
    have h_ends : aPos + 1 ≤ env.scan.actEndBit ∧ bPos + 1 ≤ env.scan.actEndBit := by
      dsimp only [aPos, bPos, MinimapBaseSubEnv.mm] at ha hb ⊢
      exact ⟨by wram_omega, by wram_omega⟩
    obtain ⟨hwf1, _, hread1, hdisj1, hreg1⟩ := writeBitsAt_region_step env.mm.streamBase env.mm.w
      hv.w_pos hwf hv.w_pos (lo := env.actOff) (hi := env.scan.actEndBit) (Nat.le_add_right _ _)
      h_ends.1 (bitPos := aPos) (width := 1) (val := 0)
    let s1 : Memory.State :=
      ⟨writeBitsAt env.mm.streamBase aPos 1 env.mm.w s.mem 0, s.frontier⟩
    obtain ⟨hwf2, _, hread2, hdisj2, hreg2⟩ := writeBitsAt_region_step env.mm.streamBase env.mm.w
      (s := s1) hv.w_pos hwf1 hv.w_pos (lo := env.actOff + env.mm.uLeaf) (hi := env.scan.actEndBit)
      (Nat.le_add_right _ _) h_ends.2 (bitPos := bPos) (width := 1) (val := 0)
    have hw1 := writeBitsAt_base_ft hv hwf hv.w_pos (by omega) (bitPos := aPos) (width := 1)
      (val := 0)
    have hw2 := writeBitsAt_base_ft (s := s1) hv hwf1 hv.w_pos (by omega) (bitPos := bPos)
      (width := 1) (val := 0)
    unfold commitRoundStepProg
    framed_triple [hr_el, hr_buf, (⟨by omega, by omega⟩ : 0 < 1 + b.val ∧ 1 + b.val ≤ env.mm.nLeaf),
      Nat.add_sub_cancel_left 1 b.val, hw1, hw2]
    refine ⟨rfl, hwf2, rfl, fun u => ?_, fun b' => ?_, fun off wid hd =>
      (hreg2 off wid (by wram_omega)).trans (hreg1 off wid (by wram_omega))⟩
    · rw [hdisj2 (env.actOff + u.val) 1 (.inl (by grind))]
      by_cases hu : u = a
      · subst hu
        rw [ite_eq_left ⟨rfl, Option.isSome_some⟩]
        exact hread1 (Nat.pow_pos two_pos)
      · rw [ite_eq_right (by simp [hu]), hdisj1 _ _ (by grind)]
    · by_cases hb' : b = b'
      · exact hb' ▸ (ite_eq_left rfl).symm ▸ hread2 (Nat.pow_pos two_pos)
      · rw [ite_eq_right (fun h => hb' (Option.some.inj h)), hdisj2 _ _ (by grind),
          hdisj1 _ _ (.inr (by omega))]

private abbrev CommitLoopInv (env : MinimapBaseSubEnv) (s : Memory.State)
    (A : Finset (Fin env.mm.uLeaf)) (B : Finset (Fin env.mm.nLeaf))
    (S : { S : Finset (Fin env.mm.uLeaf) // S.card = env.mm.nLeaf })
    (rm : Fin env.mm.nLeaf → Option (Fin env.mm.nLeaf))
    (k r : ℕ) (t : Memory.State) : Prop :=
  r = k ∧ Memory.WellFormed env.mm.w t ∧ t.frontier = s.frontier ∧
  (∀ u : Fin env.mm.uLeaf, readBitsAt env.mm.streamBase (env.actOff + u.val) 1 env.mm.w t.mem =
    if u ∈ A ∧ ∀ j : Fin env.mm.nLeaf, j.val < k →
      S.val.orderEmbOfFin S.property j = u → (rm j).isNone then 1 else 0) ∧
  (∀ b : Fin env.mm.nLeaf, readBitsAt env.mm.streamBase (env.actOff + env.mm.uLeaf + b.val) 1
      env.mm.w t.mem =
    if b ∈ B ∧ ∀ j : Fin env.mm.nLeaf, j.val < k → rm j ≠ some b then 1 else 0) ∧
  (∀ off width, (off + width ≤ env.actOff ∨ env.scan.actEndBit ≤ off) →
    readBitsAt env.mm.streamBase off width env.mm.w t.mem =
      readBitsAt env.mm.streamBase off width env.mm.w s.mem)

private theorem ite_zero_ite_one {P Q R : Prop} [Decidable P] [Decidable Q] [Decidable R]
    (h : (¬P ∧ Q) ↔ R) : (if P then 0 else if Q then 1 else 0) = if R then 1 else 0 := by
  split_ifs <;> grind

private theorem commitRoundLoop_step {X subIdx k : ℕ} {env : MinimapBaseSubEnv}
    {s t : Memory.State} (hv : env.Valid X s.frontier) (hsub : subIdx < env.chooseUn)
    (hk : k < env.mm.nLeaf) (helem : ElemTabRep env.scan.elem s.mem)
    {A : Finset (Fin env.mm.uLeaf)} {B : Finset (Fin env.mm.nLeaf)}
    {rm : Fin env.mm.nLeaf → Option (Fin env.mm.nLeaf)}
    (hbuf : ∀ r : Fin env.mm.nLeaf, readBitsAt env.mm.streamBase (env.bufOff + r.val *
      env.rep.slotBits) env.rep.slotBits env.mm.w s.mem =
      match rm r with | none => 0 | some b => 1 + b.val)
    (hinv : CommitLoopInv env s A B (hv.subsetOf hsub) rm k k t) :
    CommitRoundStepPre env.mm.w ((env, subIdx), k) t ∧
    Memory.FramedTriple env.mm.w t (commitRoundStepProg ((env, subIdx), k)) 12 env.writeRegion
      (CommitLoopInv env s A B (hv.subsetOf hsub) rm (k + 1)) := by
  obtain ⟨_, hwft, hfrt, hAt, hBt, hdisjt⟩ := hinv
  have hv_t : env.Valid X t.frontier := hfrt.symm ▸ hv
  have helem_t := preserve_elem_of_disj hv helem fun o w _ _ =>
    hdisjt o w (by wram_omega [hv.elem_act_disjoint])
  have hbuf_t : readBitsAt env.mm.streamBase (env.bufOff + k * env.rep.slotBits)
      env.rep.slotBits env.mm.w t.mem = match rm ⟨k, hk⟩ with | none => 0 | some b => 1 + b.val :=
    (hdisjt _ _ (by
      dsimp only [MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep] at *
      stride_omega [hv.act_buf_disjoint])).trans (hbuf ⟨k, hk⟩)
  have hst := commitRoundStepProg_ft hv_t hwft hsub hk helem_t (rm ⟨k, hk⟩) hbuf_t
  refine ⟨⟨X, rfl, hv_t, hsub, hk⟩, hst.mono le_rfl fun _ t' ⟨hr', hwft', hfrt', hAu, hBb, hoff⟩ =>
    ⟨hr', hwft', hfrt'.trans hfrt, fun u => ?_, fun b => ?_, fun o w h =>
      (hoff o w h).trans (hdisjt o w h)⟩⟩
  · rw [hAu u, hAt u]
    refine ite_zero_ite_one ?_
    simp only [Fin.forall_val_lt_succ hk]
    cases rm ⟨k, hk⟩ <;> grind
  · rw [hBb b, hBt b]
    refine ite_zero_ite_one ?_
    simp only [Fin.forall_val_lt_succ hk]
    grind

/-- `Memory.FramedTriple` specification for `commitRoundLoopProg`, updating active-item bitmask
`act` to `(DynamicMatching.roundStep π (A, B))` within `12 * nLeaf` cost and `env.writeRegion`. -/
theorem commitRoundLoopProg_ft {X subIdx : ℕ} {env : MinimapBaseSubEnv} {s : Memory.State}
    (hv : env.Valid X s.frontier) (hwf : Memory.WellFormed env.mm.w s)
    (hsub : subIdx < env.chooseUn) (helem : ElemTabRep env.scan.elem s.mem)
    {A : Finset (Fin env.mm.uLeaf)} {B : Finset (Fin env.mm.nLeaf)}
    (π : DynamicMatching.RoundPerm env.mm.uLeaf env.mm.nLeaf)
    (hA : ∀ u : Fin env.mm.uLeaf, readBitsAt env.mm.streamBase (env.actOff + u.val) 1
        env.mm.w s.mem = if u ∈ A then 1 else 0)
    (hB : ∀ b : Fin env.mm.nLeaf, readBitsAt env.mm.streamBase (env.actOff + env.mm.uLeaf + b.val) 1
        env.mm.w s.mem = if b ∈ B then 1 else 0)
    (hbuf : ∀ r : Fin env.mm.nLeaf,
      let S := (Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm
        ⟨subIdx, hv.chooseUn_eq ▸ hsub⟩
      readBitsAt env.mm.streamBase (env.bufOff + r.val * env.rep.slotBits) env.rep.slotBits
        env.mm.w s.mem = match DynamicMatching.roundMatchOpt π A B
          (S.val.orderEmbOfFin S.property r) with | none => 0 | some b => 1 + b.val)
    (hA_sub : A ⊆ ((Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm
      ⟨subIdx, hv.chooseUn_eq ▸ hsub⟩).val) :
    let st' := DynamicMatching.roundStep π (A, B)
    iterationSafe commitRoundStepProg CommitRoundStepPre env.mm.w (env, subIdx) env.mm.nLeaf 0 s ∧
    Memory.FramedTriple env.mm.w s (commitRoundLoopProg (((env, subIdx), 0), env.mm.nLeaf))
      (12 * env.mm.nLeaf) env.writeRegion fun _ s' =>
      Memory.WellFormed env.mm.w s' ∧ s'.frontier = s.frontier ∧ (∀ u : Fin env.mm.uLeaf,
        readBitsAt env.mm.streamBase (env.actOff + u.val) 1 env.mm.w s'.mem =
          if u ∈ st'.1 then 1 else 0) ∧ (∀ b : Fin env.mm.nLeaf,
        readBitsAt env.mm.streamBase (env.actOff + env.mm.uLeaf + b.val) 1 env.mm.w s'.mem =
          if b ∈ st'.2 then 1 else 0) ∧
      (∀ off width, (off + width ≤ env.actOff ∨ env.scan.actEndBit ≤ off) →
        readBitsAt env.mm.streamBase off width env.mm.w s'.mem =
          readBitsAt env.mm.streamBase off width env.mm.w s.mem) :=
  let S := (Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm
    ⟨subIdx, hv.chooseUn_eq ▸ hsub⟩
  let rm (j : Fin env.mm.nLeaf) :=
    DynamicMatching.roundMatchOpt π A B (S.val.orderEmbOfFin S.property j)
  have hbij : ∀ x (hx : x ∈ A), ∃ j : Fin env.mm.nLeaf, S.val.orderEmbOfFin S.property j = x :=
    fun x hx => ⟨(S.val.orderIsoOfFin S.property).symm ⟨x, hA_sub hx⟩,
      congrArg Subtype.val ((S.val.orderIsoOfFin S.property).apply_symm_apply ⟨x, hA_sub hx⟩)⟩
  Memory.FramedTriple.iterate (w := env.mm.w) (s := s) (body := commitRoundStepProg)
    (safe := CommitRoundStepPre) (d := (env, subIdx)) (n := env.mm.nLeaf) (a₀ := 0) (c := 12)
    (S := env.writeRegion) (CommitLoopInv env s A B S rm)
    ⟨rfl, hwf, rfl, fun u => by simp [hA u], fun b => by simp [hB b], fun _ _ _ => rfl⟩
    (fun _ hk _ _ hinv _ => by
      rcases hinv.1 with rfl
      exact commitRoundLoop_step hv hsub hk helem hbuf hinv)
    (fun _ t ⟨_, hwft, hfrt, hAt, hBt, hdisjt⟩ _ => ⟨hwft, hfrt, fun u => by
      rw [hAt u, DynamicMatching.roundStep_fst]
      simp only [mem_filter]
      exact if_congr ⟨fun ⟨ha, h⟩ => ⟨ha, (hbij u ha).elim fun j hj => by
          simpa only [rm, hj] using h j j.isLt hj⟩,
        fun ⟨ha, h⟩ => ⟨ha, fun j _ hj => by simpa only [rm, hj] using h⟩⟩ rfl rfl, fun b => by
      rw [hBt b, DynamicMatching.roundStep_snd]
      simp only [mem_filter]
      exact if_congr ⟨fun ⟨hb, h⟩ => ⟨hb, fun a ha => (hbij a ha).elim fun j hj => hj ▸ h j j.isLt⟩,
        fun ⟨hb, h⟩ => ⟨hb, fun j _ => by
          by_cases ha : S.val.orderEmbOfFin S.property j ∈ A
          · exact h _ ha
          · simp [rm, DynamicMatching.roundMatchOpt_eq_none_of_not_mem _ A B ha]⟩⟩ rfl rfl, hdisjt⟩)

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy

end
