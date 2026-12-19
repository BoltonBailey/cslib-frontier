/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinct.Dispatch.TailSlabOps.Frame
import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinct.Dispatch.TailSlabOps.PromoteStepEffect
import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinct.Dispatch.TailSlabOps.PromoteStepRealize

/-!
# Compacted `K`-Step Slab Promotion (`compPromoteSlabGenProg`)

Assembles the `K`-iteration loop (`RealizesBounded.iterate₀`) and `gmPushSlabProg` into
`compPromoteSlabGenProg` coupled to `promoteSlabProg`.
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinct

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.FeistelQuotient
open Cslib.DataStructure.Dictionary.SuccinctBucket
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.Succinct
open Cslib.DataStructure.HashFamily.WordRAM

attribute [local simp] Realization.memoryCost_bind'
attribute [local simp] prog_clientResult_bind StateTransitionSpec.clientState_bind
  prog_clientResult_pure
attribute [local simp] StateTransitionSpec.clientState_pure StateTransitionSpec.clientResult_map
  StateTransitionSpec.clientState_map
attribute [local simp] Realization.memoryCost_map prog_clientResult_read prog_clientState_read
attribute [local simp] prog_memoryCost_read prog_clientResult_write prog_clientState_write
attribute [local simp] prog_memoryCost_write

/-- Promote `K = slabSize N` tail items of bucket `b` into a newly allocated full slab. -/
def compPromoteSlabGenProg : (CompParams × (ℕ × ℕ)) × ℕ → Memory.Prog Unit
  | ((cp, (metaBase, itemBase)), b) => do
    let _ ← iterate compPromoteStepGenProg ((cp, (metaBase, itemBase)), b) (cpSlabSize cp) 0
    gmPushSlabProg ((cpToGmParams cp, metaBase), b)

/-- Precondition for `compPromoteSlabGenProg`. -/
@[expose] def CompPromoteSlabPre (w : ℕ) : (CompParams × (ℕ × ℕ)) × ℕ → Memory.State → Prop
  | ((cp, (metaBase, itemBase)), b), s =>
    ∃ U V N m_cap s_fix,
      cp = mkCompParams U V w N ∧
      CompEpochEnv U V w N metaBase itemBase m_cap s ∧
      0 < bucketBits N ∧
      PromoteSlabInv U V (ghostW w) N (epochHashSpace U (ghostW w) N) 0 b s_fix ∧
      FixedCoupled metaBase itemBase U V w N s_fix s ∧
      totalSlots N (compGmAt metaBase U w N s.mem) ≤ m_cap

private theorem compPromoteSlabLoop_spec {metaBase itemBase U V w N m_cap b : ℕ}
    {s_fix s : Memory.State}
    (henv : CompEpochEnv U V w N metaBase itemBase m_cap s)
    (hb_pos : 0 < bucketBits N)
    (hpre : PromoteSlabInv U V (ghostW w) N (epochHashSpace U (ghostW w) N) 0 b s_fix)
    (hcpl : FixedCoupled metaBase itemBase U V w N s_fix s)
    (hm_cap : totalSlots N (compGmAt metaBase U w N s.mem) ≤ m_cap) :
    let hspace := epochHashSpace U (ghostW w) N
    let d := ((mkCompParams U V w N, (metaBase, itemBase)), b)
    let loop := iterate compPromoteStepGenProg d (slabSize N) 0
    let s' := (Memory.spec 0).clientState s loop
    let s_fix' := (Memory.spec 0).clientState s_fix
      (iterate (promoteStepProg U V (ghostW w) N hspace) (0, b) (slabSize N) 0)
    let gm := compGmAt metaBase U w N s'.mem
    let promoted := gm 0 * slabSize N + slabSize N
    CompOpFrame metaBase itemBase U V w N m_cap s s' ∧
    WindowCoupled metaBase itemBase U V w N promoted (gm 1) (promoted + gm 1) s_fix' s' ∧
    PromoteLoopInv U V (ghostW w) N hspace 0 b s_fix (slabSize N) s_fix' ∧
    gm 0 < maxFullSlabs N ∧
    memoryCost loop s = 98 * slabSize N ∧
    iterationSafe compPromoteStepGenProg CompPromoteStepPre w d (slabSize N) 0 s := by
  have hb0 := hb_pos.ne'
  have hwg : 0 < ghostW w := by unfold ghostW; lia
  have hloop0 := promoteLoopInv_zero hpre
  have hcpl0 : WindowCoupled metaBase itemBase U V w N
      (compGmAt metaBase U w N s.mem 0 * slabSize N + 0) (compGmAt metaBase U w N s.mem 1)
      ((compGmAt metaBase U w N s.mem 0 * slabSize N + 0) + compGmAt metaBase U w N s.mem 1)
      s_fix s := by
    simpa only [FixedCoupled, epochTotalSlots, hb0, ↓reduceIte, Nat.add_zero] using hcpl
  have hm_cap0 : (compGmAt metaBase U w N s.mem 0 * slabSize N + 0) +
      compGmAt metaBase U w N s.mem 1 ≤ m_cap := by
    simpa only [totalSlots, hb0, ↓reduceIte, Nat.add_zero] using hm_cap
  obtain ⟨hframe, hcoupled, hloop, hcost, hsafe⟩ :=
    iterate_compSlabStep_spec CompPromoteStepPre
      (fun g0 k => g0 * slabSize N + k)
      (fun _ _ h hk => promoteStepInv_of_loopInv h hk)
      (fun _ _ h hk => promoteLoopInv_step hwg hb_pos h hk)
      (fun _ _ _ henv' hst hcpl' hcap => compPromoteStep_effect henv' hb_pos hst hcpl' hcap)
      (fun _ _ _ => memoryCost_compPromoteStepGenProg _ _)
      (fun _ s_fix' _ henv' hst hcpl' hcap =>
        ⟨U, V, N, m_cap, s_fix', rfl, henv', hb_pos, hst, hcpl', hcap⟩)
      (slabSize N) 0 s_fix s (Nat.zero_add _).le henv hloop0 hcpl0 hm_cap0
  rw [Nat.zero_add] at hcoupled hloop
  refine ⟨hframe, hcoupled, hloop, ?_, hcost, hsafe⟩
  rw [hcoupled.gm_eq]
  exact nslabs_lt_maxFullSlabs_of_mul_le hb_pos
    (by simpa only [Nat.add_one_mul] using Nat.le_of_add_right_le hloop.tot_le)

theorem compPromoteSlab_effect {metaBase itemBase U V w N m_cap b : ℕ}
    {s_fix s : Memory.State}
    (henv : CompEpochEnv U V w N metaBase itemBase m_cap s)
    (hb_pos : 0 < bucketBits N)
    (hpre : PromoteSlabInv U V (ghostW w) N (epochHashSpace U (ghostW w) N) 0 b s_fix)
    (hcpl : FixedCoupled metaBase itemBase U V w N s_fix s)
    (hm_cap : totalSlots N (compGmAt metaBase U w N s.mem) ≤ m_cap) :
    let d := ((mkCompParams U V w N, (metaBase, itemBase)), b)
    let s' := (Memory.spec 0).clientState s (compPromoteSlabGenProg d)
    let s_fix' := (Memory.spec 0).clientState s_fix
      (promoteSlabProg U V (ghostW w) N (epochHashSpace U (ghostW w) N) (0, b))
    CompOpFrame metaBase itemBase U V w N m_cap s s' ∧
    FixedCoupled metaBase itemBase U V w N s_fix' s' ∧
    memoryCost (compPromoteSlabGenProg d) s ≤ 98 * slabSize N + 38 := by
  intro d s' s_fix'
  have hwg : 0 < ghostW w := by unfold ghostW; lia
  obtain ⟨hfr_loop, hcpl_loop, hloopK, hp_lt1, hcost_loop, _⟩ :=
    compPromoteSlabLoop_spec henv hb_pos hpre hcpl hm_cap
  set s₁ := (Memory.spec 0).clientState s (iterate compPromoteStepGenProg d (slabSize N) 0)
  set s_fix₁ := (Memory.spec 0).clientState s_fix
    (iterate (promoteStepProg U V (ghostW w) N (epochHashSpace U (ghostW w) N))
      (0, b) (slabSize N) 0)
  have hslab1 : SlabBijection N (compGmAt metaBase U w N s₁.mem)
      (fun b' => compGmAt metaBase U w N s₁.mem (gmQIdx b'))
      (compGmAt metaBase U w N s₁.mem 0) :=
    slabBijection_of_gm_eq hcpl_loop.gm_eq hloopK.slab_bij
  obtain ⟨hfr_push_gm, hgm_push⟩ := gmPushSlabProg_effect (off := offCompGM U w N)
    (base := metaBase) henv.pos_w hb_pos hloopK.b_lt s₁ hslab1 hp_lt1
  have hfr_push := compGmFrame_of_gmSliceFrame (itemBase := itemBase) (V := V)
    (m_items := (compGmAt metaBase U w N s₁.mem 0 * slabSize N + slabSize N) +
      compGmAt metaBase U w N s₁.mem 1)
    hfr_push_gm henv.pos_w henv.meta_le_item
  rw [gmSliceAt_comp_eq, gmSliceAt_comp_eq] at hgm_push
  obtain ⟨hfr_fpush, hgm_fpush⟩ :=
    gmPushSlabProg_effect (off := offGM U V (ghostW w) N (epochHashSpace U (ghostW w) N))
      (base := 0) hwg hb_pos hloopK.b_lt s_fix₁ hloopK.slab_bij
      (show gmAt 0 U V (ghostW w) N (epochHashSpace U (ghostW w) N) s_fix₁.mem 0 <
        maxFullSlabs N from hcpl_loop.gm_eq ▸ hp_lt1)
  obtain ⟨_, _, hq_fpush, hv_fpush, hl_fpush, hgm_fpush⟩ := hfr_fpush.toGmFrame.effect hwg hgm_fpush
  rw [gmSliceAt_dict_eq] at hgm_fpush
  have hs'_eq : s' = (Memory.spec 0).clientState s₁
      (gmPushSlabProg ((mkGmParams w N (offCompGM U w N), metaBase), b)) := by
    simp [s', d, compPromoteSlabGenProg, cpSlabSize_mk, cpToGmParams_mk, s₁]
  have hs_fix'_eq : s_fix' = (Memory.spec 0).clientState s_fix₁
      (gmPushSlabProg
        ((mkGmParams (ghostW w) N (offGM U V (ghostW w) N (epochHashSpace U (ghostW w) N)), 0),
          b)) := by
    simp only [s_fix', promoteSlabProg, promoteSlabGenProg, promoteLoopGenProg_mk,
      succinct_param_simps, promoteLoopProg]
    rw [StateTransitionSpec.clientState_bind]
  have hf_fields := gmPushSlab_fields (compGmAt metaBase U w N s₁.mem) hloopK.b_lt
  refine ⟨hs'_eq ▸ hfr_loop.trans (CompOpFrame.of_gmFrame hfr_push), ?_, ?_⟩
  · rw [hs'_eq, hs_fix'_eq]
    exact fixedCoupled_of_gm_update hb_pos hcpl_loop hfr_push
      (by rw [hgm_push, hgm_fpush, hcpl_loop.gm_eq])
      (by rw [hgm_push, hf_fields.1, Nat.add_one_mul])
      (by rw [hgm_push, hf_fields.2.1])
      hl_fpush hq_fpush hv_fpush
  · simp only [d, compPromoteSlabGenProg, cpSlabSize_mk, Realization.memoryCost_bind', hcost_loop]
    exact Nat.add_le_add_left (memoryCost_gmPushSlabProg_le _ _) _

private theorem compPromoteSlab_subgoals {metaBase itemBase U V w N m_cap b : ℕ}
    {s_fix s : Memory.State}
    (henv : CompEpochEnv U V w N metaBase itemBase m_cap s)
    (hb_pos : 0 < bucketBits N)
    (hpre : PromoteSlabInv U V (ghostW w) N (epochHashSpace U (ghostW w) N) 0 b s_fix)
    (hcpl : FixedCoupled metaBase itemBase U V w N s_fix s)
    (hm_cap : totalSlots N (compGmAt metaBase U w N s.mem) ≤ m_cap) :
    let d := ((mkCompParams U V w N, (metaBase, itemBase)), b)
    let s₁ := (Memory.spec 0).clientState s (iterate compPromoteStepGenProg d (slabSize N) 0)
    iterationSafe compPromoteStepGenProg CompPromoteStepPre w d (slabSize N) 0 s ∧
    s₁.frontier = s.frontier ∧
    b < numBuckets N ∧
    SlabBijection N (compGmAt metaBase U w N s₁.mem)
      (fun b' => compGmAt metaBase U w N s₁.mem (gmQIdx b'))
      (compGmAt metaBase U w N s₁.mem 0) ∧
    compGmAt metaBase U w N s₁.mem 0 < maxFullSlabs N := by
  obtain ⟨hfr_loop, hcpl_loop, hloopK, hp_lt1, _, hsafe_loop⟩ :=
    compPromoteSlabLoop_spec henv hb_pos hpre hcpl hm_cap
  exact ⟨hsafe_loop, hfr_loop.frontier_eq, hloopK.b_lt,
    slabBijection_of_gm_eq hcpl_loop.gm_eq hloopK.slab_bij, hp_lt1⟩

theorem realizesBounded_compPromoteSlabGen :
    RealizesBounded .exact compPromoteSlabGenProg
      (WordEncoding.encode (α := (CompParams × (ℕ × ℕ)) × ℕ))
      (WordEncoding.encode (α := Unit))
      CompPromoteSlabPre (fun _ _ => 0) := by
  have hstep := realizesBounded_compPromoteStep
  have hcost := one_le_memoryCost_compPromoteStepGenProg
  have hpush := realizesBounded_gmPushSlab
  realize
  all_goals
    rcases d with ⟨⟨cp, ⟨metaBase, itemBase⟩⟩, b⟩
    obtain ⟨U, V, N, m_cap, s_fix, rfl, henv, hb_pos, hpre, hcpl, hm_cap⟩ := h
    obtain ⟨hsafe, _, hb, hslab, hp_lt1⟩ :=
      compPromoteSlab_subgoals henv hb_pos hpre hcpl hm_cap
    simp only [cpSlabSize_mk] at *
  · exact hsafe
  · exact ⟨henv.toGmEnv hmem, hslab, hb, hp_lt1, hb_pos⟩

theorem validProg_compPromoteSlabGen {w : ℕ} {d : (CompParams × (ℕ × ℕ)) × ℕ}
    {s : Memory.State} (h : CompPromoteSlabPre w d s) :
    ValidProg w 0 s (compPromoteSlabGenProg d) := by
  rcases d with ⟨⟨cp, ⟨metaBase, itemBase⟩⟩, b⟩
  obtain ⟨U, V, N, m_cap, s_fix, rfl, henv, hb_pos, hpre, hcpl, hm_cap⟩ := h
  obtain ⟨hsafe, hfr, hb, hslab, hp_lt1⟩ :=
    compPromoteSlab_subgoals henv hb_pos hpre hcpl hm_cap
  dsimp only [compPromoteSlabGenProg]
  simp only [cpSlabSize_mk, cpToGmParams_mk]
  exact validProg_bind
    (validProg_iterate (slabSize N) 0 s (fun _ _ hs => validProg_compPromoteStep hs) hsafe)
    ((validProg_gmPushSlab henv.pos_w (lt_of_le_of_lt henv.le_U henv.lt_pow_U)
      hb_pos hb hslab hp_lt1).of_frontier_le
      (hfr ▸ (gmFrontier_comp_le U w N metaBase).trans henv.meta_le_frontier))

end Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinct
